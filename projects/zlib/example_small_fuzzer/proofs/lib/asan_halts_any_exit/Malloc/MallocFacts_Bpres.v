(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Malloc/MallocFacts_Bpres.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 1374 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocRep MallocTree MallocBlocks MallocKit_B MallocFacts_B MallocModel_B.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MallocFacts_Bpres () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc7CeilWin;ceil_windowI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6mstate00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<MallocBlocks5blockI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres4KINV00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres5ki_cxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres4kctxI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5c_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc3ctxC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7bouncesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9unmap_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8c_secretC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:record_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8step_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres>KINV_xfer_recsC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I35stdpp4gmap4gmap00I47Corelib7Numbers7BinNums1N00C45stdpp7numbers1N6eq_decC35stdpp9countable;N_countableI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6region00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9s_regionsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc?sc_in_seq_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7upd_ctxI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4mctx00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MallocAset_unmap_seq_mapC35stdpp4base6insertC45stdpp7numbers1Z6eq_decC35stdpp9countable;Z_countableC35stdpp8fin_maps:map_insertC35stdpp4gmapBgmap_partial_alterC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;c_unmap_seqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7set_seqC35stdpp4base5emptyC35stdpp4gmap:gmap_emptyC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6shadow00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_shadowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrC35stdpp9decidable;prod_eq_decC35stdpp9countable>prod_countableI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4area00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_areasI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4ghdr00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_groupsI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_slotsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6s_tickC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:s_reservedI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8brkstate00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5c_brkI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<get_meta_recC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6activeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc@c_free_meta_headC56Stdlib6ZArith6BinInt1Z8eqb_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5s_ctxI47Corelib4Init9Datatypes7reflect00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc6mstate01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:s_next_ridC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_metasC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8s_secretC35stdpp6option;from_optionC47Corelib4Init9Datatypes2idC35stdpp4base6lookupC35stdpp4gmap;gmap_lookupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc9c_bouncesK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic3notC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01C35stdpp8fin_maps@lookup_insert_eqC35stdpp4gmap9gmap_fmapC35stdpp4gmap9gmap_omapC35stdpp4gmap:gmap_mergeC35stdpp4gmap9gmap_foldC35stdpp4gmap;gmap_finmapK47Corelib4Init9Datatypes6option02C35stdpp8fin_maps<lookup_emptyC35stdpp8fin_maps@lookup_insert_neC47Corelib4Init5Logic6eq_symC57Corelib7BinNums6IntDef1Z3subC47Corelib4Init5Logic9False_indI47Corelib4Init5Logic5False00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7c_usageC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres8ki_usageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc5usageC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6MallocAMallocFacts_Bpres8usage_ok".
Open Scope Z_scope.




From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition data_of (r : meta) : meta := m_set_prev None (m_set_next None r).

End WithCeiling0.
Ltac msimp := cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen
                   m_set_prev m_set_next m_set_mem m_set_avail m_set_freed m_set_last_idx m_set_freeable m_set_sizeclass m_set_maplen
                   data_of meta0] in *.

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma aptr_eqb_spec' (a b : aptr) : reflect (a = b) (aptr_eqb a b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct (aptr_eqb a b) eqn:E; constructor.
  - apply aptr_eqb_eq. exact E.
  - intros ->. rewrite aptr_eqb_refl in E. discriminate.
Qed.

End WithCeiling1.
Ltac case_ptr x y := destruct (aptr_eqb_spec' x y) as [?EQ|?NE]; [subst x|].

Section WithCeiling2. Context {CE__ : Ceiling}.
Lemma rec_upd st g f x :
  get_meta_rec (upd_meta g f st) x = if aptr_eqb x g then f (get_meta_rec st g) else get_meta_rec st x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply get_meta_rec_upd. Qed.

Lemma rec_put st g mr x :
  get_meta_rec (put_meta g mr st) x = if aptr_eqb x g then mr else get_meta_rec st x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply get_meta_rec_put. Qed.


Lemma data_of_eq r r' :
  data_of r = data_of r' <->
  (m_mem r = m_mem r' /\ m_avail r = m_avail r' /\ m_freed r = m_freed r' /\ m_last_idx r = m_last_idx r'
   /\ m_freeable r = m_freeable r' /\ m_sizeclass r = m_sizeclass r' /\ m_maplen r = m_maplen r').
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct r, r'; unfold data_of; msimp; split.
  - intros H. inversion H. repeat split; reflexivity.
  - intros (-> & -> & -> & -> & -> & -> & ->). reflexivity.
Qed.

Lemma get_stride_data r r' : data_of r = data_of r' -> get_stride r = get_stride r'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. apply data_of_eq in H. unfold get_stride. destruct H as (_ & _ & _ & -> & _ & -> & ->). reflexivity. Qed.
Lemma slot_start'_data r r' i : data_of r = data_of r' -> slot_start' r i = slot_start' r' i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold slot_start'. rewrite (get_stride_data r r' H). apply data_of_eq in H. destruct H as (-> & _). reflexivity. Qed.
Lemma slot_free_data r r' i : data_of r = data_of r' -> slot_free r i <-> slot_free r' i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. apply data_of_eq in H. unfold slot_free. destruct H as (_ & -> & -> & _). tauto. Qed.





Definition kctx (st : mstate) : Prop :=
  0 <= c_seq (ctx st) < 256
  /\ (forall i, 0 <= bounces st i < 256) /\ (forall i, 0 <= unmap_seq st i < 256)
  /\ 0 <= c_secret (ctx st) < 2^64.

Definition usage_ok (st : mstate) (c : Z) : Prop := forall sc, c <= sc -> 0 <= usage st sc < 2^64.

Record KINV (st : mstate) (LB : list block) (c : Z) : Prop := mkKI {
  ki_links : ci_links_t st;
  ki_heads : ci_heads_t st;
  ki_hom : ci_homog st;
  ki_gmetas : ci_gmeta st;
  ki_grps : ci_groups st;
  ki_ginj : ci_group_inj st;
  ki_slts : ci_slots st;
  ki_sltt : ci_slots_total st;
  ki_unk : ci_ghdr_unk st;
  ki_h0 : ci_hdr0 st;
  ki_blks : Forall (blk_ok st) LB;
  ki_nodup : List.NoDup (map blk_slot LB);
  ki_cx : kctx st;
  ki_usage : usage_ok st c;
  ki_bk : ci_brk st;
  ki_ticks : ticks_ok st
  
}.

Lemma KINV_of_CINV st LB : CINV st LB -> KINV st LB 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C. pose proof (ci_cx _ _ C) as (S1 & S2 & S3 & S4 & S5).
  constructor; try (destruct C; assumption).
  - unfold kctx. repeat split; try apply S1; try apply S2; try apply S3; try apply S5.
  - intros sc _. apply S4.
Qed.

Lemma KINV_mono st LB c c' : KINV st LB c -> c <= c' -> KINV st LB c'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros K Hc. pose proof (ki_usage _ _ _ K) as U. destruct K; constructor; auto. intros sc Hsc. apply U. lia. Qed.




Section EXT.
Variables st st' : mstate.
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis ES : s_shadow st' = s_shadow st.

Lemma meta_slot_ext g : meta_slot st g <-> meta_slot st' g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold meta_slot. rewrite EA. tauto. Qed.


Hypothesis EL : forall x, m_next (get_meta_rec st' x) = m_next (get_meta_rec st x) /\ m_prev (get_meta_rec st' x) = m_prev (get_meta_rec st x).

Lemma links_ext : ci_links_t st -> ci_links_t st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [N P NN SF]. constructor.
  - intros m nx H. destruct (EL m) as [E1 _]. rewrite E1 in H. destruct (N m nx H) as [H1 H2].
    destruct (EL nx) as [_ E2]. rewrite E2. split; [exact H1| apply meta_slot_ext; exact H2].
  - intros m pv H. destruct (EL m) as [_ E1]. rewrite E1 in H. destruct (P m pv H) as [H1 H2].
    destruct (EL pv) as [E2 _]. rewrite E2. split; [exact H1| apply meta_slot_ext; exact H2].
  - intros m. destruct (EL m) as [E1 E2]. rewrite E1, E2. apply NN.
  - intros m H. destruct (EL m) as [E1 _]. rewrite E1 in H. apply meta_slot_ext. apply SF. exact H.
Qed.
End EXT.


Lemma hosts_ext st st' b g : s_groups st' = s_groups st -> hosts st' b g <-> hosts st b g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold hosts. rewrite E. tauto. Qed.
Lemma is_gm_ext st st' g : s_groups st' = s_groups st -> is_gm st' g <-> is_gm st g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold is_gm. split; intros [b H]; exists b; [rewrite <- (hosts_ext st st')|rewrite (hosts_ext st st')]; auto. Qed.





Record LPRE (st : mstate) (LB : list block) (c : Z) (g p : aptr) (i : Z) : Prop := mkLP {
  lp_hosts : hosts st p g;
  lp_i : 0 <= i <= m_last_idx (get_meta_rec st g);
  lp_nonfree : ~ slot_free (get_meta_rec st g) i;
  lp_nogroup : (s_groups st) !! (slot_start' (get_meta_rec st g) i) = None;
  lp_noblock : Forall (fun blk => blk_slot blk <> slot_start' (get_meta_rec st g) i) LB;
  lp_class : c <= m_sizeclass (get_meta_rec st g)
}.







Lemma lpre_gmeta st LB c g p i : KINV st LB c -> LPRE st LB c g p i -> gmeta_ok st g p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros K L. apply (ki_gmetas _ _ _ K). apply (lp_hosts _ _ _ _ _ _ L). Qed.

Lemma kinv_next st LB c g nx : KINV st LB c -> m_next (get_meta_rec st g) = Some nx ->
  meta_slot st nx /\ m_prev (get_meta_rec st nx) = Some g /\ m_next (get_meta_rec st nx) <> None
  /\ exists pv, m_prev (get_meta_rec st g) = Some pv /\ meta_slot st pv /\ m_next (get_meta_rec st pv) = Some g /\ (nx <> g -> pv <> g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K NX. pose proof (ki_links _ _ _ K) as [N P NN SF].
  destruct (N g nx NX) as [P1 S1]. split; [exact S1|]. split; [exact P1|]. split.
  { intros E. apply (proj1 (NN nx)) in E. rewrite E in P1. discriminate. }
  destruct (m_prev (get_meta_rec st g)) as [pv|] eqn:PV.
  2:{ apply (proj2 (NN g)) in PV. rewrite PV in NX. discriminate. }
  destruct (P g pv PV) as [N2 S2]. exists pv. repeat split; auto.
  intros NE ->. rewrite N2 in NX. inversion NX. subst. apply NE. reflexivity.
Qed.

Lemma kinv_active st LB c sc a : KINV st LB c -> active st sc = Some a ->
  0 <= sc < 48 /\ meta_slot st a /\ m_next (get_meta_rec st a) <> None /\ is_gm st a /\ m_sizeclass (get_meta_rec st a) = sc
  /\ exists pv, m_prev (get_meta_rec st a) = Some pv /\ meta_slot st pv /\ m_next (get_meta_rec st pv) = Some a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K HA. pose proof (ki_heads _ _ _ K) as [_ CA]. destruct (CA sc a HA) as (SC & NX & GM & SCa).
  pose proof (ki_links _ _ _ K) as [N P NN SF].
  split; [exact SC|]. split; [apply SF; exact NX|]. split; [exact NX|]. split; [exact GM|]. split; [exact SCa|].
  destruct (m_prev (get_meta_rec st a)) as [pv|] eqn:PV.
  2:{ apply (proj2 (NN a)) in PV. exfalso. exact (NX PV). }
  exists pv. destruct (P a pv PV) as [N2 S2]. auto.
Qed.

Lemma kinv_free_head st LB c h : KINV st LB c -> c_free_meta_head (ctx st) = Some h ->
  meta_slot st h /\ m_next (get_meta_rec st h) <> None /\ ~ is_gm st h
  /\ exists pv, m_prev (get_meta_rec st h) = Some pv /\ meta_slot st pv /\ m_next (get_meta_rec st pv) = Some h.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K HF. pose proof (ki_heads _ _ _ K) as [CF _]. destruct (CF h HF) as (NX & MM).
  pose proof (ki_links _ _ _ K) as [N P NN SF].
  split; [apply SF; exact NX|]. split; [exact NX|]. split.
  { intros [b [ai Hb]]. pose proof (go_mem _ _ _ (ki_gmetas _ _ _ K b h (ex_intro _ ai Hb))) as MEM. congruence. }
  destruct (m_prev (get_meta_rec st h)) as [pv|] eqn:PV.
  2:{ apply (proj2 (NN h)) in PV. exfalso. exact (NX PV). }
  exists pv. destruct (P h pv PV) as [N2 S2]. auto.
Qed.


Lemma kinv_fm_facts_raw st LB c g : KINV st LB c -> m_next (get_meta_rec st g) = None ->
  forall h, c_free_meta_head (ctx st) = Some h ->
    h <> g /\ meta_slot st h /\ exists pv, m_prev (get_meta_rec st h) = Some pv /\ pv <> g /\ meta_slot st pv.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K GN h HF. destruct (kinv_free_head st LB c h K HF) as (S1 & N1 & _ & pv & P1 & S2 & N2).
  split; [congruence|]. split; [exact S1|]. exists pv. repeat split; auto. congruence.
Qed.


Lemma hosts_is_gm st b g : hosts st b g -> is_gm st g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exists b. exact H. Qed.





Definition LG (st : mstate) (q : aptr) : Prop := m_next (get_meta_rec st q) <> None \/ is_gm st q.


Definition amc (c : mctx) :=
  (c_avail_meta c, c_meta_area_head c, c_meta_area_tail c, c_avail_meta_areas c, c_init_done c,
   c_mmap_counter c, c_avail_meta_count c, c_avail_meta_area_count c, c_meta_alloc_shift c).

Record ntf_frame (st st' : mstate) : Prop := mkNF {
  nf_amc : amc (ctx st') = amc (ctx st);
  nf_regions : s_regions st' = s_regions st;
  nf_shadow : s_shadow st' = s_shadow st;
  nf_areas : s_areas st' = s_areas st;
  nf_reserved : s_reserved st' = s_reserved st;
  nf_tick : s_tick st' = s_tick st;
  nf_brk : c_brk (ctx st') = c_brk (ctx st);
  nf_secret : c_secret (ctx st') = c_secret (ctx st);
  nf_groups : forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh;
  nf_slots : forall s x, (s_slots st') !! s = Some x -> (s_slots st) !! s = Some x;
  nf_linked : forall q, m_next (get_meta_rec st' q) <> None -> LG st q;
  nf_metas : forall q, ~ LG st q -> get_meta_rec st' q = get_meta_rec st q
}.

Lemma frame_refl st : ntf_frame st st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). constructor; auto. intros q H. left. exact H. Qed.

Lemma LG_frame st stA q : ntf_frame st stA -> LG stA q -> LG st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR [H|[b [ai Hb]]]. { apply (nf_linked _ _ FR). exact H. }
  right. exists b, ai. apply (nf_groups _ _ FR). exact Hb.
Qed.

Lemma frame_upd_meta st stA q f : ntf_frame st stA -> LG st q -> ntf_frame st (upd_meta q f stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR Hq. destruct FR. constructor; auto.
  - intros q' H. rewrite rec_upd in H. destruct (aptr_eqb_spec' q' q); [subst; exact Hq| auto].
  - intros q' H. rewrite rec_upd. destruct (aptr_eqb_spec' q' q); [subst; tauto| auto].
Qed.

Lemma frame_put_meta st stA q r : ntf_frame st stA -> LG st q -> ntf_frame st (put_meta q r stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite <- (upd_meta_put stA q (fun _ => r)). apply frame_upd_meta; auto. Qed.

Lemma frame_ctx st stA f : ntf_frame st stA ->
  c_brk (f (s_ctx stA)) = c_brk (s_ctx stA) -> c_secret (f (s_ctx stA)) = c_secret (s_ctx stA) ->
  amc (f (s_ctx stA)) = amc (s_ctx stA) ->
  ntf_frame st (upd_ctx f stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR E1 E2 E3. destruct FR. constructor; auto.
  - unfold ctx in *. cbn. congruence.
  - unfold ctx in *. cbn. congruence.
  - unfold ctx in *. cbn. congruence.
Qed.

Lemma frame_set_active st stA sc v : ntf_frame st stA -> ntf_frame st (set_active sc v stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros FR. unfold set_active. apply frame_ctx; auto; reflexivity. Qed.

Lemma frame_set_head st stA h v : ntf_frame st stA -> ntf_frame st (set_head h v stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros FR. destruct h; cbn; [apply frame_set_active| apply frame_ctx]; auto; reflexivity. Qed.

Lemma frame_grp_del st stA g p : ntf_frame st stA -> ntf_frame st (grp_del stA g p).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR. destruct FR. unfold grp_del, del_slots, del_group. constructor; cbn; auto.
  - intros b gh Hb. apply nf_groups0. apply lookup_delete_Some in Hb. tauto.
  - intros s x Hs. apply nf_slots0.
    revert Hs. generalize (s_slots stA). intros tb.
    match goal with |- context [Z.iter ?n ?F (0, tb)] => set (f := F) end.
    assert (GEN : forall acc, (snd (Z.iter (m_last_idx (get_meta_rec stA g) + 1) f acc)) !! s = Some x -> (snd acc) !! s = Some x).
    { intros acc. unfold Z.iter. destruct (m_last_idx (get_meta_rec stA g) + 1); cbn; auto.
      revert acc. induction p0 using Pos.peano_ind; intros acc.
      - cbn. unfold f at 1. destruct acc as [j t]. cbn. rewrite lookup_delete_Some. tauto.
      - rewrite Pos.iter_succ. unfold f at 1. destruct (Pos.iter f acc p0) as [j t] eqn:E. cbn.
        rewrite lookup_delete_Some. intros [_ H]. apply IHp0. rewrite E. exact H. }
    apply (GEN (0, tb)).
Qed.

Lemma frame_aor st stA g i : ntf_frame st stA -> LG st g -> ntf_frame st (aor_st stA g i).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold aor_st. apply frame_upd_meta; auto. Qed.

Lemma frame_act st stA a act : ntf_frame st stA -> LG st a -> ntf_frame st (act_st stA a act).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold act_st. apply frame_upd_meta; auto. Qed.

Lemma frame_dequeue st stA h g : ntf_frame st stA -> ci_links_t stA -> LG st g ->
  ntf_frame st (dequeue h g stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR CL Hg. unfold dequeue.
  apply frame_upd_meta; [|exact Hg].
  destruct (negb (optr_eqb (m_next (get_meta_rec stA g)) (Some g))); [|apply frame_set_head; exact FR].
  set (st1 := match m_prev (get_meta_rec stA g) with Some pv => _ | None => stA end).
  assert (F1 : ntf_frame st st1).
  { subst st1. destruct (m_prev (get_meta_rec stA g)) as [pv|] eqn:PV; [|exact FR].
    apply frame_upd_meta; [exact FR|]. apply (LG_frame st stA pv FR). left.
    destruct (cl_prev _ CL g pv PV) as [N _]. rewrite N. discriminate. }
  set (st2 := match m_next (get_meta_rec stA g) with Some nx => _ | None => st1 end).
  assert (F2 : ntf_frame st st2).
  { subst st2. destruct (m_next (get_meta_rec stA g)) as [nx|] eqn:NX; [|exact F1].
    apply frame_upd_meta; [exact F1|]. apply (LG_frame st stA nx FR). left.
    destruct (cl_next _ CL g nx NX) as [P _]. intros E. apply (proj1 (cl_none _ CL nx)) in E. rewrite E in P. discriminate. }
  destruct (optr_eqb (get_head st2 h) (Some g)); [apply frame_set_head|]; exact F2.
Qed.

Lemma frame_queue st stA h g : ntf_frame st stA -> ci_links_t stA ->
  (forall hd, get_head stA h = Some hd -> m_next (get_meta_rec stA hd) <> None) -> LG st g ->
  ntf_frame st (queue_st h g stA).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR CL HH Hg. unfold queue_st, fm_link, fm_single.
  destruct (get_head stA h) as [hd|] eqn:HD.
  - specialize (HH hd eq_refl).
    apply frame_upd_meta.
    + destruct (m_prev (get_meta_rec stA hd)) as [pv|] eqn:PV.
      * apply frame_upd_meta; [apply frame_upd_meta; [exact FR| exact Hg]|].
        apply (LG_frame st stA pv FR). left. destruct (cl_prev _ CL hd pv PV) as [N _]. rewrite N. discriminate.
      * apply frame_upd_meta; [exact FR| exact Hg].
    + apply (LG_frame st stA hd FR). left. exact HH.
  - apply frame_set_head. apply frame_upd_meta; [exact FR| exact Hg].
Qed.

Lemma frame_seq st stA sc : ntf_frame st stA -> ntf_frame st (record_seq sc (step_seq stA)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros FR.
  assert (F1 : ntf_frame st (step_seq stA)).
  { unfold step_seq. destruct (c_seq (ctx stA) =? 255); apply frame_ctx; auto; reflexivity. }
  unfold record_seq. destruct (sc_in_seq_range sc); [apply frame_ctx; auto; reflexivity| exact F1].
Qed.

Lemma frame_fg_usage st stA g : ntf_frame st stA -> ntf_frame st (fg_usage_st stA g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros FR. unfold fg_usage_st. destruct (m_sizeclass _ <? 48); [unfold set_usage; apply frame_ctx|]; auto; reflexivity. Qed.




Record same_but_links (st st' : mstate) : Prop := mkSBL {
  sbl_data : forall q, data_of (get_meta_rec st' q) = data_of (get_meta_rec st q);
  sbl_regions : s_regions st' = s_regions st;
  sbl_shadow : s_shadow st' = s_shadow st;
  sbl_areas : s_areas st' = s_areas st;
  sbl_groups : s_groups st' = s_groups st;
  sbl_slots : s_slots st' = s_slots st;
  sbl_tick : s_tick st' = s_tick st;
  sbl_reserved : s_reserved st' = s_reserved st;
  sbl_brk : c_brk (ctx st') = c_brk (ctx st);
  sbl_secret : c_secret (ctx st') = c_secret (ctx st);
  sbl_seq : c_seq (ctx st') = c_seq (ctx st);
  sbl_usage : forall sc, usage st' sc = usage st sc;
  sbl_bounces : forall j, bounces st' j = bounces st j;
  sbl_unmap : forall j, unmap_seq st' j = unmap_seq st j;
  sbl_fmh_or : True
}.

Lemma sbl_refl st : same_but_links st st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). constructor; auto. Qed.

Lemma sbl_trans a b c : same_but_links a b -> same_but_links b c -> same_but_links a c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [] []; constructor; intros; try congruence. Qed.

Lemma sbl_upd_links st q f : (forall r, data_of (f r) = data_of r) -> same_but_links st (upd_meta q f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf. constructor; try reflexivity.
  intros q'. rewrite rec_upd. destruct (aptr_eqb_spec' q' q); [subst; apply Hf| reflexivity].
Qed.

Lemma sbl_set_head st h v : same_but_links st (set_head h v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct h; cbn; constructor; try reflexivity. Qed.

Lemma data_set_prev v r : data_of (m_set_prev v r) = data_of r. Proof. reflexivity. Qed.
Lemma data_set_next v r : data_of (m_set_next v r) = data_of r. Proof. reflexivity. Qed.

Lemma sbl_upd_links'' st st0 q f : same_but_links st0 st -> (forall r, data_of (f r) = data_of r) -> same_but_links st0 (upd_meta q f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros S Hf. eapply sbl_trans; [exact S| apply sbl_upd_links; exact Hf]. Qed.

Lemma sbl_set_head'' st st0 h v : same_but_links st0 st -> same_but_links st0 (set_head h v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros S. eapply sbl_trans; [exact S| apply sbl_set_head]. Qed.

Lemma sbl_queue st h g : same_but_links st (queue_st h g st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold queue_st, fm_link, fm_single.
  destruct (get_head st h) as [hd|]; [destruct (m_prev (get_meta_rec st hd)) as [pv|]|];
    repeat first [ apply sbl_set_head'' | apply sbl_upd_links''; [| intros; rewrite ?data_set_prev, ?data_set_next; reflexivity] | apply sbl_refl ].
Qed.

Lemma sbl_deq_mid st h g : same_but_links st (deq_mid h g st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold deq_mid.
  destruct (negb (optr_eqb (m_next (get_meta_rec st g)) (Some g))); [| apply sbl_set_head].
  destruct (m_prev (get_meta_rec st g)) as [pv|]; destruct (m_next (get_meta_rec st g)) as [nx|];
    match goal with |- same_but_links st (if ?c then _ else _) => destruct c end;
    repeat first [ apply sbl_set_head'' | apply sbl_upd_links''; [| intros; rewrite ?data_set_prev, ?data_set_next; reflexivity] | apply sbl_refl ].
Qed.

Lemma sbl_dequeue st h g : same_but_links st (dequeue h g st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite dequeue_mid. apply sbl_upd_links''; [apply sbl_deq_mid|]. intros; reflexivity.
Qed.

Lemma data_of_fields st st' q : data_of (get_meta_rec st' q) = data_of (get_meta_rec st q) ->
  m_mem (get_meta_rec st' q) = m_mem (get_meta_rec st q) /\ m_avail (get_meta_rec st' q) = m_avail (get_meta_rec st q)
  /\ m_freed (get_meta_rec st' q) = m_freed (get_meta_rec st q) /\ m_last_idx (get_meta_rec st' q) = m_last_idx (get_meta_rec st q)
  /\ m_freeable (get_meta_rec st' q) = m_freeable (get_meta_rec st q) /\ m_sizeclass (get_meta_rec st' q) = m_sizeclass (get_meta_rec st q)
  /\ m_maplen (get_meta_rec st' q) = m_maplen (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. apply data_of_eq. exact H. Qed.

Lemma LPRE_sbl st st' LB c g p i : same_but_links st st' -> LPRE st LB c g p i -> LPRE st' LB c g p i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros S L. pose proof (sbl_data _ _ S g) as D. destruct L. constructor.
  - unfold hosts in *. rewrite (sbl_groups _ _ S). exact lp_hosts0.
  - rewrite (proj1 (proj2 (proj2 (proj2 (data_of_fields st st' g D))))). exact lp_i0.
  - rewrite (slot_free_data _ _ i D). exact lp_nonfree0.
  - rewrite (sbl_groups _ _ S), (slot_start'_data _ _ i D). exact lp_nogroup0.
  - rewrite (slot_start'_data _ _ i D). exact lp_noblock0.
  - destruct (data_of_fields st st' g D) as (_ & _ & _ & _ & _ & -> & _). exact lp_class0.
Qed.

Lemma meta_slot_sbl st st' q : same_but_links st st' -> meta_slot st q -> meta_slot st' q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros S H. eapply meta_slot_same_areas; [apply (sbl_areas _ _ S)| exact H]. Qed.




Lemma frame_trans st stA stB : ntf_frame st stA -> ntf_frame stA stB -> ntf_frame st stB.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros F1 F2. pose proof (LG_frame st stA) as LGF.
  destruct F1, F2; constructor; try congruence; auto.
  - intros q H. apply LGF; [constructor; auto|]. apply nf_linked1. exact H.
  - intros q H. rewrite nf_metas1; [apply nf_metas0; exact H|]. intros H'. apply H. apply LGF; [constructor; auto| exact H'].
Qed.

Lemma LPRE_ctx st f LB c g p i : LPRE st LB c g p i -> LPRE (upd_ctx f st) LB c g p i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros L. destruct L; constructor; auto. Qed.

Lemma LPRE_fg_usage st LB c g p i : LPRE st LB c g p i -> LPRE (fg_usage_st st g) LB c g p i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros L. unfold fg_usage_st. destruct (_ <? 48); [apply LPRE_ctx|]; exact L. Qed.

Lemma LPRE_upd_other st q f LB c g p i : q <> g -> LPRE st LB c g p i -> LPRE (upd_meta q f st) LB c g p i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE L. destruct L; constructor; auto; rewrite ?rec_upd, ?(aptr_eqb_neq g q) by congruence; auto.
Qed.


Lemma grp_del_groups st g p : s_groups (grp_del st g p) = delete p (s_groups st). Proof. reflexivity. Qed.
Lemma grp_del_regions st g p : s_regions (grp_del st g p) = s_regions st. Proof. reflexivity. Qed.
Lemma grp_del_shadow st g p : s_shadow (grp_del st g p) = s_shadow st. Proof. reflexivity. Qed.
Lemma grp_del_areas st g p : s_areas (grp_del st g p) = s_areas st. Proof. reflexivity. Qed.
Lemma conc_grp_del st g p q : conc (grp_del st g p) q = conc st q. Proof. reflexivity. Qed.

Lemma fg_usage_rec st g q : get_meta_rec (fg_usage_st st g) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.
Lemma fg_usage_groups st g : s_groups (fg_usage_st st g) = s_groups st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.
Lemma fg_usage_regions st g : s_regions (fg_usage_st st g) = s_regions st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.
Lemma fg_usage_shadow st g : s_shadow (fg_usage_st st g) = s_shadow st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.
Lemma fg_usage_areas st g : s_areas (fg_usage_st st g) = s_areas st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.
Lemma conc_fg_usage st g q : conc (fg_usage_st st g) q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fg_usage_st. destruct (_ <? 48); reflexivity. Qed.


Lemma hosts_grp_del st g p b q : hosts (grp_del st g p) b q <-> b <> p /\ hosts st b q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold hosts. rewrite grp_del_groups. split.
  - intros [ai H]. apply lookup_delete_Some in H. destruct H as [NE H]. split; [congruence| exists ai; exact H].
  - intros [NE [ai H]]. exists ai. apply lookup_delete_Some. split; [congruence| exact H].
Qed.


Lemma links_put_meta0 st g : ci_links_t st -> m_next (get_meta_rec st g) = None -> ci_links_t (put_meta g meta0 st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [N P NN SF] GN. pose proof (proj1 (NN g) GN) as GP.
  constructor.
  - intros m nx H. rewrite rec_put in H. rewrite rec_put.
    destruct (aptr_eqb_spec' m g); [subst; cbn in H; discriminate|].
    destruct (N m nx H) as [H1 H2]. destruct (aptr_eqb_spec' nx g); [subst; rewrite GP in H1; discriminate|].
    split; [exact H1|]. unfold meta_slot in *. exact H2.
  - intros m pv H. rewrite rec_put in H. rewrite rec_put.
    destruct (aptr_eqb_spec' m g); [subst; cbn in H; discriminate|].
    destruct (P m pv H) as [H1 H2]. destruct (aptr_eqb_spec' pv g); [subst; rewrite GN in H1; discriminate|].
    split; [exact H1|]. exact H2.
  - intros m. rewrite rec_put. destruct (aptr_eqb_spec' m g); [subst; cbn; tauto| apply NN].
  - intros m H. rewrite rec_put in H. destruct (aptr_eqb_spec' m g); [subst; cbn in H; congruence|]. apply SF. exact H.
Qed.


Lemma seq_shape X sc : let st' := record_seq sc (step_seq X) in
  s_regions st' = s_regions X /\ s_shadow st' = s_shadow X /\ s_groups st' = s_groups X /\ s_slots st' = s_slots X
  /\ s_areas st' = s_areas X /\ s_metas st' = s_metas X /\ c_brk (ctx st') = c_brk (ctx X) /\ c_free_meta_head (ctx st') = c_free_meta_head (ctx X).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold record_seq, step_seq. destruct (c_seq (ctx X) =? 255); destruct (sc_in_seq_range sc); cbn; repeat split; reflexivity.
Qed.

Lemma fm_shape X g : let st' := fm_st X g in
  s_regions st' = s_regions X /\ s_shadow st' = s_shadow X /\ s_groups st' = s_groups X /\ s_slots st' = s_slots X
  /\ s_areas st' = s_areas X /\ c_brk (ctx st') = c_brk (ctx X).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (sbl_queue (put_meta g meta0 X) LFree g) as S. unfold fm_st. cbn zeta.
  rewrite (sbl_regions _ _ S), (sbl_shadow _ _ S), (sbl_groups _ _ S), (sbl_slots _ _ S), (sbl_areas _ _ S), (sbl_brk _ _ S).
  repeat split; reflexivity.
Qed.


Lemma deq_mid_shape st h g : same_but_links st (deq_mid h g st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply sbl_deq_mid. Qed.

Lemma conc_sbl st st' q : same_but_links st st' -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros S. unfold conc, get_region. rewrite (sbl_regions _ _ S). reflexivity. Qed.

Lemma act_st_rec_other st a act q : q <> a -> get_meta_rec (act_st st a act) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. unfold act_st. rewrite rec_upd, (aptr_eqb_neq q a NE). reflexivity. Qed.
Lemma act_st_groups st a act : s_groups (act_st st a act) = s_groups st. Proof. reflexivity. Qed.
Lemma act_st_regions st a act : s_regions (act_st st a act) = s_regions st. Proof. reflexivity. Qed.
Lemma act_st_shadow st a act : s_shadow (act_st st a act) = s_shadow st. Proof. reflexivity. Qed.

Lemma act_of_nonneg st a : 0 <= act_of st a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold act_of. destruct (m_mem (get_meta_rec st a)) as [b|]; [|lia]. cbn [default id].
  unfold mask_upto.
  assert (H : 0 <= group_active_idx st b).
  { unfold group_active_idx. destruct (get_group st b); [apply Z.land_nonneg; right; lia| lia]. }
  assert (0 < 2 ^ (group_active_idx st b + 1)) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.


Lemma slot_start'_eq r i : slot_start' r i = (fst (default (0%N, 0) (m_mem r)), sstart_of r i).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold slot_start', sstart_of, aadd. destruct (m_mem r) as [[? ?]|]; cbn; f_equal; lia. Qed.






Lemma bits_lt_pow2 n a m : 0 <= a < 2^n -> n <= m -> Z.testbit a m = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hm. assert (Hn : 0 <= n) by (destruct (Z_lt_le_dec n 0); [rewrite Z.pow_neg_r in Ha by lia; lia| lia]).
  apply (proj1 (Z.bounded_iff_bits_nonneg n a Hn ltac:(lia))); lia.
Qed.
Lemma lt_pow2_bits n a : 0 <= n -> 0 <= a -> (forall m, n <= m -> Z.testbit a m = false) -> a < 2^n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Hn Ha H. apply (proj2 (Z.bounded_iff_bits_nonneg n a Hn Ha)). exact H. Qed.
Lemma lor_range n a b : 0 <= a < 2^n -> 0 <= b < 2^n -> 0 <= Z.lor a b < 2^n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hb. assert (Hn : 0 <= n) by (destruct (Z_lt_le_dec n 0); [rewrite Z.pow_neg_r in Ha by lia; lia| lia]).
  split; [apply Z.lor_nonneg; lia|].
  apply lt_pow2_bits; [lia| apply Z.lor_nonneg; lia|]. intros m Hm. rewrite Z.lor_spec, (bits_lt_pow2 n a m), (bits_lt_pow2 n b m) by lia. reflexivity.
Qed.
Lemma land_range n a b : 0 <= a < 2^n -> 0 <= b -> 0 <= Z.land a b < 2^n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hb. assert (Hn : 0 <= n) by (destruct (Z_lt_le_dec n 0); [rewrite Z.pow_neg_r in Ha by lia; lia| lia]).
  split; [apply Z.land_nonneg; lia|].
  apply lt_pow2_bits; [lia| apply Z.land_nonneg; lia|]. intros m Hm. rewrite Z.land_spec, (bits_lt_pow2 n a m) by lia. reflexivity.
Qed.
Lemma ldiff_range n a b : 0 <= a < 2^n -> 0 <= Z.ldiff a b < 2^n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha. assert (Hn : 0 <= n) by (destruct (Z_lt_le_dec n 0); [rewrite Z.pow_neg_r in Ha by lia; lia| lia]).
  assert (H0 : 0 <= Z.ldiff a b) by (apply (proj2 (Z.ldiff_nonneg a b)); lia).
  split; [exact H0|].
  apply lt_pow2_bits; [lia| exact H0|]. intros m Hm. rewrite Z.ldiff_spec, (bits_lt_pow2 n a m) by lia. reflexivity.
Qed.
Lemma bit_range i : 0 <= i <= 31 -> 0 <= bit i < 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Hi. unfold bit. split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]. Qed.
Lemma testbit_bit i j : 0 <= i -> Z.testbit (bit i) j = (i =? j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold bit. apply Z.pow2_bits_eqb. lia. Qed.
Lemma testbit_mask_upto li j : 0 <= li -> 0 <= j -> Z.testbit (mask_upto li) j = (j <=? li).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold mask_upto. replace (2 ^ (li + 1) - 1) with (Z.ones (li + 1)).
  2:{ unfold Z.ones. rewrite Z.shiftl_1_l. lia. }
  rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec j (li + 1)); destruct (Z.leb_spec j li); try reflexivity; lia.
Qed.

Lemma all_free_of_mask : forall freed avail i li,
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= i <= li -> li <= 31 ->
  Z.testbit freed i = false -> Z.testbit avail i = false ->
  Z.lor freed avail + bit i = mask_upto li ->
  forall j, 0 <= j <= li -> j <> i -> Z.testbit freed j = true \/ Z.testbit avail j = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros freed avail i li HF HA Hi Hli Fi Ai HM j Hj NE.
  assert (L0 : Z.land (Z.lor freed avail) (bit i) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lor_spec, testbit_bit, Z.testbit_0_l by lia.
    destruct (Z.eqb_spec i n); [subst; rewrite Fi, Ai; reflexivity| apply andb_false_r]. }
  rewrite (Z.add_nocarry_lxor _ _ L0), (Z.lxor_lor _ _ L0) in HM.
  assert (T : Z.testbit (Z.lor (Z.lor freed avail) (bit i)) j = true).
  { rewrite HM, testbit_mask_upto by lia. apply Z.leb_le. lia. }
  rewrite !Z.lor_spec, testbit_bit in T by lia.
  destruct (Z.eqb_spec i j); [lia|]. rewrite orb_false_r in T.
  destruct (Z.testbit freed j); [left; reflexivity|]. destruct (Z.testbit avail j); [right; reflexivity|]. discriminate.
Qed.


Lemma Z_iter_ind {A} (f : A -> A) (P : Z -> A -> Prop) x :
  P 0 x -> (forall n y, 0 <= n -> P n y -> P (n + 1) (f y)) ->
  forall n, 0 <= n -> P n (Z.iter n f x).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H0 HS n Hn. rewrite iter_nat_of_Z by exact Hn.
  rewrite <- (Z2Nat.id n) at 1 by exact Hn. rewrite <- Zabs2Nat.abs_nat_nonneg by exact Hn.
  induction (Z.abs_nat n) as [|k IH]; [exact H0|].
  cbn [nat_rect]. rewrite Nat2Z.inj_succ, <- Z.add_1_r. apply HS; [lia| exact IH].
Qed.


Lemma del_slots_lookup p stride cnt st s x : 0 <= cnt ->
  (s_slots (del_slots p stride cnt st)) !! s = Some x <->
  (s_slots st) !! s = Some x /\ forall i, 0 <= i < cnt -> s <> aadd p (UNIT + stride * i).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hc. unfold del_slots. cbn [s_slots].
  match goal with |- context [Z.iter cnt ?f ?x0] =>
    enough (IND : fst (Z.iter cnt f x0) = cnt /\ forall s' x', snd (Z.iter cnt f x0) !! s' = Some x' <->
             ((s_slots st) !! s' = Some x' /\ forall i, 0 <= i < cnt -> s' <> aadd p (UNIT + stride * i)))
      by (apply (proj2 IND));
    apply (Z_iter_ind f (fun n acc => fst acc = n /\ forall s' x', snd acc !! s' = Some x' <->
             ((s_slots st) !! s' = Some x' /\ forall i, 0 <= i < n -> s' <> aadd p (UNIT + stride * i)))); [| | exact Hc]
  end.
  - split; [reflexivity|]. intros s' x'. cbn [snd]. split; [intros H; split; [exact H| intros; lia]| intros [H _]; exact H].
  - intros n [i tb] Hn [Hi IH]. cbn [fst snd] in Hi, IH |- *. subst i. split; [reflexivity|].
    intros s' x'. rewrite lookup_delete_Some, IH. split.
    + intros [NE [H1 H2]]. split; [exact H1|]. intros j Hj.
      destruct (Z.eq_dec j n) as [->|]; [congruence| apply H2; lia].
    + intros [H1 H2]. split; [| split; [exact H1| intros j Hj; apply H2; lia]].
      intros E. apply (H2 n); [lia| congruence].
Qed.


Lemma slot_start'_mem r p j : m_mem r = Some p -> slot_start' r j = aadd p (UNIT + get_stride r * j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold slot_start'. rewrite H. reflexivity. Qed.



Definition geom_eq (r r' : meta) : Prop :=
  m_mem r' = m_mem r /\ m_last_idx r' = m_last_idx r /\ m_freeable r' = m_freeable r
  /\ m_sizeclass r' = m_sizeclass r /\ m_maplen r' = m_maplen r.

Lemma geom_eq_refl r : geom_eq r r. Proof. repeat split; reflexivity. Qed.
Lemma geom_of_data r r' : data_of r' = data_of r -> geom_eq r r'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. apply data_of_eq in H. destruct H as (A1 & _ & _ & A4 & A5 & A6 & A7). repeat split; auto. Qed.
Lemma get_stride_geom r r' : geom_eq r r' -> get_stride r' = get_stride r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros (A1 & A2 & A3 & A4 & A5). unfold get_stride. rewrite A2, A4, A5. reflexivity. Qed.
Lemma slot_start'_geom r r' i : geom_eq r r' -> slot_start' r' i = slot_start' r i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros G. unfold slot_start'. rewrite (get_stride_geom r r' G). destruct G as (-> & _). reflexivity. Qed.
Lemma sstart_of_geom r r' i : geom_eq r r' -> sstart_of r' i = sstart_of r i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros G. unfold sstart_of. rewrite (get_stride_geom r r' G). destruct G as (-> & _). reflexivity. Qed.



Section XFER.
Variables (st st' : mstate) (LB : list block).
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis ES : s_shadow st' = s_shadow st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ESL : s_slots st' = s_slots st.
Hypothesis ET : s_tick st' = s_tick st.
Hypothesis EB : c_brk (ctx st') = c_brk (ctx st).
Hypothesis GEO : forall q, is_gm st q -> geom_eq (get_meta_rec st q) (get_meta_rec st' q).
Hypothesis MASK : forall q b, hosts st b q ->
  0 <= m_avail (get_meta_rec st' q) < 2^32 /\ 0 <= m_freed (get_meta_rec st' q) < 2^32
  /\ forall i, 0 <= i ->
       (Z.testbit (m_avail (get_meta_rec st' q)) i = true -> i <= m_last_idx (get_meta_rec st q))
       /\ (Z.testbit (m_freed (get_meta_rec st' q)) i = true -> i <= m_last_idx (get_meta_rec st q)).
Hypothesis NF : forall q b j, hosts st b q -> 0 <= j <= m_last_idx (get_meta_rec st q) ->
  ~ slot_free (get_meta_rec st q) j -> slot_free (get_meta_rec st' q) j ->
  (s_groups st) !! (slot_start' (get_meta_rec st q) j) = None
  /\ Forall (fun blk => blk_slot blk <> slot_start' (get_meta_rec st q) j) LB.

Lemma hosts_x b q : hosts st' b q <-> hosts st b q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold hosts. rewrite EG. tauto. Qed.
Lemma is_gm_x q : is_gm st' q <-> is_gm st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold is_gm. split; intros [b H]; exists b; apply hosts_x; exact H. Qed.
Lemma meta_slot_x q : meta_slot st' q <-> meta_slot st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold meta_slot. rewrite EA. tauto. Qed.
Lemma get_shadow_x rid : get_shadow st' rid = get_shadow st rid.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold get_shadow. rewrite ES. reflexivity. Qed.
Lemma conc_x q : conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite ER. reflexivity. Qed.
Lemma hdr_known_x p b1 i1 : hdr_known st p b1 i1 -> hdr_known st' p b1 i1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold hdr_known. rewrite !get_shadow_x. exact (fun H => H). Qed.

Lemma gmeta_x b g : ci_slots st -> ci_gmeta st -> hosts st b g -> gmeta_ok st' g b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros CS CG HB. pose proof (CG b g HB) as GO. pose proof (GEO g (ex_intro _ b HB)) as Gg.
  pose proof Gg as (M1 & M2 & M3 & M4 & M5).
  destruct (MASK g b HB) as (RA & RF & BITS).
  constructor.
  - apply meta_slot_x. exact (go_slot _ _ _ GO).
  - exact RA.
  - exact RF.
  - rewrite M2. exact (go_li _ _ _ GO).
  - rewrite M3. exact (go_freeable _ _ _ GO).
  - rewrite M4, M2, M5. exact (go_sc _ _ _ GO).
  - rewrite M5. exact (go_maplen _ _ _ GO).
  - intros i Hi. rewrite M2. exact (BITS i Hi).
  - rewrite M1. exact (go_mem _ _ _ GO).
  - destruct (go_region _ _ _ GO) as (r & Hr & Kr & S0 & S16 & SP & TOP). exists r.
    rewrite ER, (sstart_of_geom _ _ _ Gg), M2, M5. repeat split; auto; apply TOP; auto.
  - rewrite (get_stride_geom _ _ Gg). exact (go_stride _ _ _ GO).
  - intros ML. rewrite M5 in ML. destruct (go_nest _ _ _ GO ML) as (g1 & i1 & b1 & SL & HB1 & FB & EQB & I1 & NF1 & LT & HK).
    pose proof (GEO g1 (ex_intro _ b1 HB1)) as G1. pose proof G1 as (N1 & N2 & N3 & N4 & N5).
    exists g1, i1, b1. rewrite ESL, (slot_start'_geom _ _ _ G1), N2, N4, M4.
    split; [exact SL|]. split; [apply hosts_x; exact HB1|]. split; [exact FB|]. split; [exact EQB|]. split; [exact I1|].
    split.
    { intros FR'. destruct (NF g1 b1 i1 HB1 I1 NF1 FR') as [NG _]. rewrite <- EQB in NG.
      destruct HB as [ai Hai]. rewrite Hai in NG. discriminate. }
    split; [exact LT|]. apply hdr_known_x. exact HK.
Qed.

Lemma blks_x : ci_slots st -> Forall (blk_ok st) LB -> Forall (blk_ok st') LB.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros CS H. apply Forall_forall. intros blk Hin. pose proof (proj1 (Forall_forall _ _) H blk Hin) as BK.
  destruct BK as [(g & i & b & SL & HB & FB & I & NFR & (off & O0 & OA & OS & OK & HK)) NG SZ].
  pose proof (GEO g (ex_intro _ b HB)) as Gg. pose proof Gg as (M1 & M2 & M3 & M4 & M5).
  constructor.
  - exists g, i, b. rewrite ESL, M2, (get_stride_geom _ _ Gg), get_shadow_x, conc_x.
    split; [exact SL|]. split; [apply hosts_x; exact HB|]. split; [exact FB|]. split; [exact I|]. split.
    + intros FR'. destruct (NF g b i HB I NFR FR') as [_ NB].
      pose proof (proj1 (Forall_forall _ _) NB blk Hin) as NE. apply NE.
      destruct (CS _ _ _ SL) as (_ & E & _). exact E.
    + exists off. split; [exact O0|]. split; [exact OA|]. split; [exact OS|]. split; [exact OK|]. apply hdr_known_x. exact HK.
  - rewrite EG. exact NG.
  - exact SZ.
Qed.

Lemma KINV_xfer c c' : KINV st LB c -> ci_links_t st' -> ci_heads_t st' -> ci_homog st' -> kctx st' -> usage_ok st' c' -> KINV st' LB c'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K L H HO KC US.
  pose proof (ki_slts _ _ _ K) as CS. pose proof (ki_gmetas _ _ _ K) as CG.
  constructor; auto.
  - intros b g HB. apply gmeta_x; auto. apply hosts_x. exact HB.
  - intros b gh Hb. rewrite EG in Hb. destruct (ki_grps _ _ _ K b gh Hb) as (g & Hg & Hai). exists g. split; [exact Hg|].
    assert (HB : hosts st b g) by (exists (g_active_idx gh); rewrite Hb; destruct gh; cbn in Hg |- *; subst; reflexivity).
    destruct (GEO g (ex_intro _ b HB)) as (_ & -> & _). exact Hai.
  - intros b1 b2 g H1 H2. apply (ki_ginj _ _ _ K b1 b2 g); apply hosts_x; auto.
  - intros s g i Hs. rewrite ESL in Hs. destruct (CS s g i Hs) as (GM & E & I).
    pose proof (GEO g GM) as Gg. rewrite (slot_start'_geom _ _ _ Gg). destruct Gg as (_ & -> & _).
    split; [apply is_gm_x; exact GM| auto].
  - intros b g i HB Hi. apply hosts_x in HB. pose proof (GEO g (ex_intro _ b HB)) as Gg.
    rewrite ESL, (slot_start'_geom _ _ _ Gg). destruct Gg as (_ & M2 & _). rewrite M2 in Hi. exact (ki_sltt _ _ _ K b g i HB Hi).
  - intros b gh o Hb Ho. rewrite EG in Hb. rewrite get_shadow_x. exact (ki_unk _ _ _ K b gh o Hb Ho).
  - intros g b i HB Hi. apply hosts_x in HB. pose proof (GEO g (ex_intro _ b HB)) as Gg.
    rewrite get_shadow_x, (sstart_of_geom _ _ _ Gg). destruct Gg as (_ & M2 & _). rewrite M2 in Hi. exact (ki_h0 _ _ _ K g b i HB Hi).
  - apply blks_x; auto. exact (ki_blks _ _ _ K).
  - exact (ki_nodup _ _ _ K).
  - intros rid off Hb. rewrite EB in Hb. rewrite ER. exact (ki_bk _ _ _ K rid off Hb).
  - pose proof (ki_ticks _ _ _ K) as [T1 T2]. split; intros until 0; rewrite ES, ET; [apply T1| apply T2].
Qed.
End XFER.


Section LINKX.
Variables (st st' : mstate).
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis EL : forall q, m_next (get_meta_rec st' q) = m_next (get_meta_rec st q) /\ m_prev (get_meta_rec st' q) = m_prev (get_meta_rec st q).
Hypothesis EH : forall sc, active st' sc = active st sc.
Hypothesis EF : c_free_meta_head (ctx st') = c_free_meta_head (ctx st).
Hypothesis ED : forall q, m_next (get_meta_rec st q) <> None ->
  m_mem (get_meta_rec st' q) = m_mem (get_meta_rec st q) /\ m_sizeclass (get_meta_rec st' q) = m_sizeclass (get_meta_rec st q).

Lemma heads_lx : ci_heads_t st -> ci_heads_t st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [CF CA]. constructor.
  - intros h Hh. rewrite EF in Hh. destruct (CF h Hh) as [N M]. destruct (EL h) as [E1 _]. rewrite E1.
    destruct (ED h N) as [-> _]. auto.
  - intros sc a Ha. rewrite EH in Ha. destruct (CA sc a Ha) as (SC & N & GM & SCa). destruct (EL a) as [E1 _]. rewrite E1.
    destruct (ED a N) as [_ ->]. pose proof (proj2 (is_gm_ext st st' a EG) GM). auto.
Qed.

Lemma homog_lx : ci_links_t st -> ci_homog st -> ci_homog st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [LN LP LNN LS] HO m nx Hn. destruct (EL m) as [E1 _]. rewrite E1 in Hn. destruct (HO m nx Hn) as [H1 H2].
  assert (Nm : m_next (get_meta_rec st m) <> None) by congruence.
  assert (Nx : m_next (get_meta_rec st nx) <> None).
  { intros E. apply (proj1 (LNN nx)) in E. destruct (LN m nx Hn) as [P _]. congruence. }
  destruct (ED m Nm) as [_ ->]. destruct (ED nx Nx) as [_ ->].
  pose proof (is_gm_ext st st' m EG). pose proof (is_gm_ext st st' nx EG). tauto.
Qed.
End LINKX.


Lemma KINV_xfer_recs st st' LB c c' :
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st -> s_areas st' = s_areas st ->
  s_groups st' = s_groups st -> s_slots st' = s_slots st -> s_tick st' = s_tick st -> s_reserved st' = s_reserved st ->
  c_brk (ctx st') = c_brk (ctx st) -> (forall q, get_meta_rec st' q = get_meta_rec st q) ->
  (forall sc, active st' sc = active st sc) -> c_free_meta_head (ctx st') = c_free_meta_head (ctx st) ->
  KINV st LB c -> kctx st' -> usage_ok st' c' -> KINV st' LB c'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros ER ES EA EG ESL ET ERS EB EM EH EF K KC US.
  eapply (KINV_xfer st st' LB ER ES EA EG ESL ET EB); try exact K; try exact KC; try exact US.
  - intros q _. rewrite EM. apply geom_eq_refl.
  - intros q b HB. rewrite EM. pose proof (ki_gmetas _ _ _ K b q HB) as GO.
    split; [exact (go_avail _ _ _ GO)|]. split; [exact (go_freed _ _ _ GO)|]. exact (go_bits _ _ _ GO).
  - intros q b j _ _ NFR FR. rewrite EM in FR. tauto.
  - apply (links_ext st st' EA); [| exact (ki_links _ _ _ K)]. intros q. rewrite EM. auto.
  - apply (heads_lx st st' EG); [intros q; rewrite EM; auto | exact EH | exact EF | intros q _; rewrite EM; auto | exact (ki_heads _ _ _ K)].
  - apply (homog_lx st st' EG); [intros q; rewrite EM; auto | intros q _; rewrite EM; auto | exact (ki_links _ _ _ K) | exact (ki_hom _ _ _ K)].
Qed.


Lemma KINV_xfer_sbl st st' LB c : same_but_links st st' -> KINV st LB c ->
  ci_links_t st' -> ci_heads_t st' -> ci_homog st' -> KINV st' LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros S K L H HO.
  eapply (KINV_xfer st st' LB (sbl_regions _ _ S) (sbl_shadow _ _ S) (sbl_areas _ _ S) (sbl_groups _ _ S) (sbl_slots _ _ S)
            (sbl_tick _ _ S) (sbl_brk _ _ S)); try exact K; try exact L; try exact H; try exact HO.
  - intros q _. apply geom_of_data. apply (sbl_data _ _ S).
  - intros q b HB. pose proof (ki_gmetas _ _ _ K b q HB) as GO.
    destruct (data_of_fields st st' q (sbl_data _ _ S q)) as (_ & -> & -> & _).
    split; [exact (go_avail _ _ _ GO)|]. split; [exact (go_freed _ _ _ GO)|]. exact (go_bits _ _ _ GO).
  - intros q b j _ _ NFR FR. exfalso. apply NFR. apply (proj1 (slot_free_data _ _ j (sbl_data _ _ S q))). exact FR.
  - pose proof (ki_cx _ _ _ K) as (X1 & X2 & X3 & X4). unfold kctx.
    rewrite (sbl_seq _ _ S), (sbl_secret _ _ S). split; [exact X1|]. split; [intros i; rewrite (sbl_bounces _ _ S); apply X2|].
    split; [intros i; rewrite (sbl_unmap _ _ S); apply X3| exact X4].
  - intros sc Hsc. rewrite (sbl_usage _ _ S). exact (ki_usage _ _ _ K sc Hsc).
Qed.



Lemma rec_set_head st h v q : get_meta_rec (set_head h v st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct h; reflexivity. Qed.
Lemma active_set_active_eq st sc v : active (set_active sc v st) sc = v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold active, set_active, upd_ctx, ctx. cbn [s_ctx c_active set_active_map].
  destruct v as [p|]; [apply lookup_insert_eq| apply lookup_delete_eq].
Qed.
Lemma active_set_active_ne st sc sc' v : sc' <> sc -> active (set_active sc v st) sc' = active st sc'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold active, set_active, upd_ctx, ctx. cbn [s_ctx c_active set_active_map].
  destruct v as [p|]; [rewrite lookup_insert_ne by lia| rewrite lookup_delete_ne by lia]; reflexivity.
Qed.
Lemma get_head_set_head st h v : get_head (set_head h v st) h = v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct h as [sc|]; cbn [get_head set_head]; [apply active_set_active_eq| reflexivity]. Qed.

End WithCeiling2.
Ltac crush_ptr :=
  repeat (match goal with |- context [aptr_eqb ?x ?y] => destruct (aptr_eqb_spec' x y); try subst end);
  cbn [m_next m_prev m_set_prev m_set_next]; try reflexivity; try congruence.

Section WithCeiling3. Context {CE__ : Ceiling}.
Lemma fm_single_next st h g q :
  m_next (get_meta_rec (fm_single st h g) q) = if aptr_eqb q g then Some g else m_next (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fm_single. rewrite !rec_set_head, !rec_upd. crush_ptr. Qed.
Lemma fm_single_prev st h g q :
  m_prev (get_meta_rec (fm_single st h g) q) = if aptr_eqb q g then Some g else m_prev (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold fm_single. rewrite !rec_set_head, !rec_upd. crush_ptr. Qed.
Lemma fm_link_next st g hd pv q : m_prev (get_meta_rec st hd) = Some pv ->
  m_next (get_meta_rec (fm_link st g hd) q) = if aptr_eqb q pv then Some g else if aptr_eqb q g then Some hd else m_next (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros PV. unfold fm_link. rewrite PV. rewrite !rec_upd. crush_ptr. Qed.
Lemma fm_link_prev st g hd pv q : m_prev (get_meta_rec st hd) = Some pv ->
  m_prev (get_meta_rec (fm_link st g hd) q) = if aptr_eqb q hd then Some g else if aptr_eqb q g then Some pv else m_prev (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros PV. unfold fm_link. rewrite PV. rewrite !rec_upd. crush_ptr. Qed.

Lemma queue_ctx_some st h g hd : get_head st h = Some hd -> ctx (queue_st h g st) = ctx st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold queue_st. rewrite H. unfold fm_link. destruct (m_prev (get_meta_rec st hd)); reflexivity. Qed.
Lemma queue_head_none st h g : get_head st h = None -> get_head (queue_st h g st) h = Some g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold queue_st. rewrite H. unfold fm_single. apply get_head_set_head. Qed.
Lemma queue_active_none st h g sc : get_head st h = None -> h <> LActive sc -> active (queue_st h g st) sc = active st sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H NE. unfold queue_st. rewrite H. unfold fm_single. destruct h as [sc0|]; cbn [set_head].
  - rewrite active_set_active_ne by congruence. reflexivity.
  - reflexivity.
Qed.
Lemma queue_fmh_none st sc g : get_head st (LActive sc) = None ->
  c_free_meta_head (ctx (queue_st (LActive sc) g st)) = c_free_meta_head (ctx st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. unfold queue_st. rewrite H. reflexivity. Qed.

Lemma dequeue_next_self st h g q : m_next (get_meta_rec st g) = Some g ->
  m_next (get_meta_rec (dequeue h g st) q) = if aptr_eqb q g then None else m_next (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NX. unfold dequeue. lazy zeta. rewrite NX. cbn [optr_eqb negb]. rewrite aptr_eqb_refl. cbn [negb].
  rewrite !rec_upd, !rec_set_head. crush_ptr.
Qed.
Lemma dequeue_prev_self st h g q : m_next (get_meta_rec st g) = Some g ->
  m_prev (get_meta_rec (dequeue h g st) q) = if aptr_eqb q g then None else m_prev (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NX. unfold dequeue. lazy zeta. rewrite NX. cbn [optr_eqb negb]. rewrite aptr_eqb_refl. cbn [negb].
  rewrite !rec_upd, !rec_set_head. crush_ptr.
Qed.
Lemma dequeue_next st h g nx pv q : m_next (get_meta_rec st g) = Some nx -> m_prev (get_meta_rec st g) = Some pv -> nx <> g ->
  m_next (get_meta_rec (dequeue h g st) q) = if aptr_eqb q g then None else if aptr_eqb q pv then Some nx else m_next (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NX PV NE. unfold dequeue. lazy zeta. rewrite NX, PV. cbn [optr_eqb negb]. rewrite (aptr_eqb_neq nx g NE). cbn [negb].
  rewrite rec_upd.
  match goal with |- context [if ?c then set_head ?hh ?v ?s else _] => destruct c end; rewrite ?rec_set_head, !rec_upd; crush_ptr.
Qed.
Lemma dequeue_prev st h g nx pv q : m_next (get_meta_rec st g) = Some nx -> m_prev (get_meta_rec st g) = Some pv -> nx <> g ->
  m_prev (get_meta_rec (dequeue h g st) q) = if aptr_eqb q g then None else if aptr_eqb q nx then Some pv else m_prev (get_meta_rec st q).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NX PV NE. unfold dequeue. lazy zeta. rewrite NX, PV. cbn [optr_eqb negb]. rewrite (aptr_eqb_neq nx g NE). cbn [negb].
  rewrite rec_upd.
  match goal with |- context [if ?c then set_head ?hh ?v ?s else _] => destruct c end; rewrite ?rec_set_head, !rec_upd; crush_ptr.
Qed.

Lemma dequeue_active st sc g nx pv sc' : m_next (get_meta_rec st g) = Some nx -> m_prev (get_meta_rec st g) = Some pv ->
  active (dequeue (LActive sc) g st) sc' =
    if sc' =? sc then (if aptr_eqb nx g then None else if optr_eqb (active st sc) (Some g) then Some nx else active st sc)
    else active st sc'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NX PV. unfold dequeue. lazy zeta. rewrite NX, PV. cbn [optr_eqb negb].
  change (active (upd_meta g ?f ?s) sc') with (active s sc').
  destruct (aptr_eqb_spec' nx g).
  - cbn [negb set_head]. destruct (Z.eqb_spec sc' sc) as [->|NE]; [apply active_set_active_eq| apply active_set_active_ne; exact NE].
  - cbn [negb get_head set_head].
    change (active (upd_meta nx ?f1 (upd_meta pv ?f2 st)) sc) with (active st sc).
    destruct (active st sc) as [a|] eqn:HA; cbn [optr_eqb].
    + destruct (aptr_eqb_spec' a g).
      * destruct (Z.eqb_spec sc' sc) as [->|NE]; [apply active_set_active_eq| rewrite active_set_active_ne by exact NE; reflexivity].
      * change (active (upd_meta nx ?f1 (upd_meta pv ?f2 st)) sc') with (active st sc'). destruct (Z.eqb_spec sc' sc) as [->|NE]; [exact HA| reflexivity].
    + change (active (upd_meta nx ?f1 (upd_meta pv ?f2 st)) sc') with (active st sc'). destruct (Z.eqb_spec sc' sc) as [->|NE]; [exact HA| reflexivity].
Qed.

Lemma dequeue_fmh st sc g : c_free_meta_head (ctx (dequeue (LActive sc) g st)) = c_free_meta_head (ctx st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold dequeue. lazy zeta.
  destruct (negb (optr_eqb (m_next (get_meta_rec st g)) (Some g))); [| reflexivity].
  destruct (m_prev (get_meta_rec st g)); destruct (m_next (get_meta_rec st g));
    match goal with |- context [if ?c then set_head _ _ _ else _] => destruct c end; reflexivity.
Qed.

Lemma dequeue_shape : forall st g sc nx pv,
  m_next (get_meta_rec st g) = Some nx -> m_prev (get_meta_rec st g) = Some pv ->
  let st' := dequeue (LActive sc) g st in
  (forall x, data_of (get_meta_rec st' x) = data_of (get_meta_rec st x))
  /\ m_next (get_meta_rec st' g) = None /\ m_prev (get_meta_rec st' g) = None
  /\ s_regions st' = s_regions st /\ s_shadow st' = s_shadow st /\ s_areas st' = s_areas st
  /\ s_groups st' = s_groups st /\ s_slots st' = s_slots st /\ s_tick st' = s_tick st /\ s_reserved st' = s_reserved st
  /\ active st' sc = (if aptr_eqb nx g then None else if optr_eqb (active st sc) (Some g) then Some nx else active st sc)
  /\ (forall sc', sc' <> sc -> active st' sc' = active st sc')
  /\ c_free_meta_head (ctx st') = c_free_meta_head (ctx st)
  /\ (forall sc', usage st' sc' = usage st sc') /\ (forall j, bounces st' j = bounces st j) /\ (forall j, unmap_seq st' j = unmap_seq st j)
  /\ c_seq (ctx st') = c_seq (ctx st) /\ c_brk (ctx st') = c_brk (ctx st) /\ c_secret (ctx st') = c_secret (ctx st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st g sc nx pv NX PV. pose proof (sbl_dequeue st (LActive sc) g) as S. cbn zeta.
  split; [exact (sbl_data _ _ S)|].
  split. { rewrite dequeue_mid, rec_upd, aptr_eqb_refl. reflexivity. }
  split. { rewrite dequeue_mid, rec_upd, aptr_eqb_refl. reflexivity. }
  split; [exact (sbl_regions _ _ S)|]. split; [exact (sbl_shadow _ _ S)|]. split; [exact (sbl_areas _ _ S)|].
  split; [exact (sbl_groups _ _ S)|]. split; [exact (sbl_slots _ _ S)|]. split; [exact (sbl_tick _ _ S)|]. split; [exact (sbl_reserved _ _ S)|].
  split. { rewrite (dequeue_active st sc g nx pv sc NX PV), Z.eqb_refl. reflexivity. }
  split. { intros sc' NE. rewrite (dequeue_active st sc g nx pv sc' NX PV). destruct (Z.eqb_spec sc' sc); [lia| reflexivity]. }
  split; [apply dequeue_fmh|].
  split; [exact (sbl_usage _ _ S)|]. split; [exact (sbl_bounces _ _ S)|]. split; [exact (sbl_unmap _ _ S)|].
  split; [exact (sbl_seq _ _ S)|]. split; [exact (sbl_brk _ _ S)| exact (sbl_secret _ _ S)].
Qed.



Lemma KINV_set_usage : forall st LB c sc v,
  KINV st LB c -> c <= sc -> KINV (set_usage sc v st) LB (sc + 1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c sc v K Hc.
  apply (KINV_xfer_recs st (set_usage sc v st) LB c); try reflexivity; try exact K.
  - exact (ki_cx _ _ _ K).
  - intros sc' Hsc'. unfold usage, set_usage, upd_ctx, ctx. cbn [s_ctx c_usage set_usage_map].
    rewrite lookup_insert_ne by lia. exact (ki_usage _ _ _ K sc' ltac:(lia)).
Qed.

Lemma KINV_seq : forall st LB c sc, KINV st LB c -> KINV (record_seq sc (step_seq st)) LB c.
Proof. ltac2:(KReplay.run1 (kr_t_MallocFacts_Bpres ()) [] "p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001Vp,4CE__O1g0036S10g004PS11g0050O1g006OS12Q12g006mS13f3f2f1O3g008Rf4f3f2f0O4g00:6S14f4O1g00;YS15Q15g00<4S16g00<PS17g00<nS18g00>ES19f5O1O1S1:O2g00?ZS1;Q1:g00@6S1<g00@TS1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=g00A9S1>O1O1O1O1O1O1S1?O1O1O1S1@O2O2Q15Q12Q15Q16Q17g00A^S1Af6f0O2S1BO2Q1;Q1BQ1@O2O2i201ipB1120Q15Q12Q15Q16Q17g00C7S1Cf6f0O2S1DO2Q1;Q1DQ1@O2O2pB1120Q15Q16Q17g00DRS1EQ19f5O1O1S1FO2Q1;Q1Fg00ElQ1<Q1=Q1>O1O1S1GQ1<Q1?O1S1HO2S1IO2O2O2O2Q13g00FIS1Jf3g00GeS1Kf6O1O2f5f4O3f0Q15Q16Q17Q18Q19f7O1O1S1LO2Q1;Q1LQ1@O2O2Q15Q12Q15Q16Q17Q1Af9f0O2S1MO2Q1;Q1MQ1@O2O2pB1120Q15Q12Q15Q16Q17Q1Cf9f0O2S1NO2Q1;Q1NQ1@O2O2pB1120Q15Q16Q17Q1EQ19f8O1O1S1OO2Q1;Q1OQ1IO2O2O2O2Q15Q12Q15Q16Q17Q1Af:f0O2S1PO2Q1;Q1PQ1@O2O2pB1120Q15Q12Q15Q16Q17Q1Cf:f0O2S1QO2Q1;Q1QQ1@O2O2pB1120Q15Q16Q17Q1EQ19f9O1O1S1RO2Q1;Q1RQ1IO2O2O2Q13Q1Jf7Q1Kf:O1O2f9f8O3f0Q12Q15Q16Q17Q1Af<f0O2S1SO2Q1;Q1SQ1@O2O2pB1120Q15Q12Q15Q16Q17Q1Cf=f0O2S1TO2Q1;Q1TQ1@O2O2pB1120Q15Q16Q17Q1EQ19f<O1O1S1UO2Q1;Q1UQ1IO2O2O2Q15Q12Q15Q16Q17Q1Cf>f0O2S1VO2Q1;Q1VQ1@O2O2pB1120Q15Q16Q17Q1EQ19f=O1O1S1WO2Q1;Q1WQ1IO2O2Q13Q1Jf;Q1Kf>O1O2f=f<O3f0Q12Q15Q16Q17Q1Cf@f0O2S1XO2Q1;Q1XQ1@O2O2pB1120Q15Q16Q17Q1EQ19f@O1O1S1YO2Q1;Q1YQ1IO2O2g00I?p,4CE__fAQ1Jf>Q1KfAO1O2S1Zf@f?f?g00JlS1[Q18Q19fAO1O1Q1<g00KIS1\Q1\Q1\Q1\Q1\Q1\Q1\Q1>O1O1S1]O1O1O1O1O1O1S1^O2S1_g00KnS1`Q1`g00LNS1ag00LhS1bg00M<S1cg00MZS1dg00N3S1eg00NQO4S1fg00OkS1gQ1`Q10g00QFS1hf@O1g00RgS1ig00T@S1jg00UXS1kg00W;S1lQ12Q12Q1bQ12g00WOS1mg00WhS1nQ12O4S1og00XFQ12Q12Q1og00XbS1pQ12Q1mQ1nQ12O4O4S1qg00YBS1rfAQ1<Q1]O1S1sO2Q18f0O1g00Y_S1tf0O1O7f0O2i211cpB0121Q1`Q10f0Q1iQ1jg00[<S1uQ1<Q1>O1Q1kg00\UQ1og00\hS1vQ12Q1mQ1nQ12O4O2S1wf0O2O2pB0121S1xfCO2Q1iQ1jQ1ug00]@S1yQ18f0O1Q1<Q1>O1O2f0O2pB0121S1zfCO2n0100000020000S1{O2Q1{n0100000020100S1|O1Q1gfCO1O3f0Q1hf?O1Q1`Q1`Q1aQ1fQ1gQ1`Q10f0Q1iQ1jQ1kQ1lQ12Q12Q1oQ1qQ1rfBQ1sO2S1}Q18f0O1Q1tf0O1O7f0O2pB0121S1~Q1iQ1xfDO2S20O2Q20n0100000020100S21O1Q1gfDO1O3f0g00]]S22Q1fQ1gfCO1O2S23Q23i221bn0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ1fQ1gQ1`Q10f0Q1iQ1~Q1iQ1zfDO2S24O2Q24n0100000020100S25O1Q1gfDO1O3f0Q23Q23n0112201020000pB2122n0112201020101pB2122Q1aQ1fQ1gQ1ZO1Q1gfAO1O3eQ1_Q1`Q1`Q1aQ1bQ1cQ1dQ1eg00^7O4S26g00_QS27Q1|O1Q27fCO1O3f0Q1hf?O1Q1`Q1`Q1aQ26Q27Q21O1Q27fDO1O3f0Q22Q26Q27fCO1O2S28Q28n0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ26Q27Q25O1Q27fDO1O3f0Q28Q28n0112201020000pB2122n0112201020101pB2122Q1aQ26Q27Q1ZO1Q27fAO1O3eQ1_Q1`Q1`Q1aQ1bg00`kS29g00bAQ1cQ1dQ12Q1mO4S2:g00b_Q1cQ1dQ1eQ12Q1mQ1nO6S2;g00c@O4S2<g00dXS2=Q1|O1Q2=fCO1O3f0Q1hf?O1Q1`Q1`Q1aQ2<Q2=Q21O1Q2=fDO1O3f0Q22Q2<Q2=fCO1O2S2>Q2>n0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2<Q2=Q25O1Q2=fDO1O3f0Q2>Q2>n0112201020000pB2122n0112201020101pB2122Q1aQ2<Q2=Q1ZO1Q2=fAO1O3eQ1_Q1`Q1`Q1aQ1bQ29Q2:Q2;g00f1O4S2?g00gIS2@Q1|O1Q2@fCO1O3f0Q1hf?O1Q1`Q1`Q1aQ2?Q2@Q21O1Q2@fDO1O3f0Q22Q2?Q2@fCO1O2S2AQ2An0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2?Q2@Q25O1Q2@fDO1O3f0Q2AQ2An0112201020000pB2122n0112201020101pB2122Q1aQ2?Q2@Q1ZO1Q2@fAO1O3eQ1_Q1`Q1`Q1aQ1bQ29Q2:Q2;g00hcS2BQ29Q12O2O4S2Cg00iCS2DQ1|O1Q2DfCO1O3f0Q1hf?O1Q1`Q1`Q1aQ2CQ2DQ21O1Q2DfDO1O3f0Q22Q2CQ2DfCO1O2S2EQ2En0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2CQ2DQ25O1Q2DfDO1O3f0Q2EQ2En0112201020000pB2122n0112201020101pB2122Q1aQ2CQ2DQ1ZO1Q2DfAO1O3eQ1_Q1`Q1`Q1aQ1cg00j\S2FQ1|O1Q2FfCO1O3f0Q1hf?O1Q1`Q1`Q1aQ1cQ2FQ21O1Q2FfDO1O3f0Q22Q1cQ2FfCO1O2S2GQ2Gn0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ1cQ2FQ25O1Q2FfDO1O3f0Q2GQ2Gn0112201020000pB2122n0112201020101pB2122Q1aQ1cQ2FQ1ZO1Q2FfAO1O3eQ1_Q1`Q1`Q1aQ11Q2BQ12Q12O2O1S2Hg00l4S2IQ1|O1Q2IfCO1O3f0Q1hf?O1Q1`Q1`Q1aQ2HQ2IQ21O1Q2IfDO1O3f0Q22Q2HQ2IfCO1O2S2JQ2Jn0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2HQ2IQ25O1Q2IfDO1O3f0Q2JQ2Jn0112201020000pB2122n0112201020101pB2122Q1aQ2HQ2IQ1ZO1Q2IfAO1O3eQ1_Q1`Q1`Q1ag00mPS2Kg00nlS2LQ19Q1|O1S2MO1Q2LQ19fCO1O1S2NO3f0Q1hf?O1Q1`Q1`Q1aQ2KQ2LQ19Q21O1S2OO1Q2LQ19fDO1O1S2PO3f0Q22Q2KQ2NO2S2QQ2Qn0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2KQ2LQ19Q25O1S2RO1Q2PO3f0Q2QQ2Qn0112201020000pB2122n0112201020101pB2122Q1aQ2KQ2LQ19Q1ZO1S2SO1Q2LQ19fAO1O1O3eQ1_Q1`Q1`Q29Q1ag010CS2Tg011[S2UQ1`Q10Q1hfAO1Q1iQ1~Q1`Q10f1Q20Q24n0100000020000S2VO2Q2Vn0100000020100S2Wf0O2Q2UfDf0O2S2XO3i231qpB1123f0Q1hf?O1Q1`Q1`Q29Q1aQ2TQ2UQ1`Q10f1Q1iQ1jQ1kQ1lQ12Q12Q1oQ1qQ1rfCQ1sO2S2YQ18f0O1Q1tf0O1O7f0O2pB0121S2ZQ1iQ1xfEO2S2[O2S2\Q2[n0100000020100S2]f0O2Q2UfEf0O2S2^O3pB1123f0Q29Q22Q2TQ2XO2pB0123S2_Q2_n0112201020000pB2122Q1hf?O1Q1`Q1`Q29Q1aQ2TQ2UQ1`Q10f1Q1iQ2ZQ1iQ1zfEO2S2`O2S2aQ2`n0100000020100S2bf0O2Q2^O3pB1123f0Q2_Q2_n0112201020000pB2122n0112201020101pB2122Q29Q1aQ2TQ2UQ1Jf?Q1KfBO1O2S2cf0O2Q2UfBf0O2O3pB1123eQ1_Q1`Q1`Q12Q1ag0139S2dg014OS2eQ2Wf0O2Q2efDf0O2S2fO3i242scpB1124f0Q1hf?O1Q1`Q1`Q12Q1aQ2dQ2eQ2]f0O2Q2efEf0O2S2gO3pB1124f0Q12Q22Q2dQ2fO2pB0124S2hQ2hn0112201020000pB2122Q1hf?O1Q1`Q1`Q12Q1aQ2dQ2eQ2bf0O2Q2gO3pB1124f0Q2hQ2hn0112201020000pB2122n0112201020101pB2122Q12Q1aQ2dQ2eQ2cf0O2Q2efBf0O2O3pB1124eQ1_Q1`Q1`Q1aQ2dg015gS2iQ2MO1Q2iQ19fCO1O1S2jO3f0Q1hf?O1Q1`Q1`Q1aQ2dQ2iQ2OO1Q2iQ19fDO1O1S2kO3f0Q22Q2dQ2jO2S2lQ2ln0112201020000pB2122Q1hf?O1Q1`Q1`Q1aQ2dQ2iQ2RO1Q2kO3f0Q2lQ2ln0112201020000pB2122n0112201020101pB2122Q1aQ2dQ2iQ2SO1Q2iQ19fAO1O1O3ef=g017IQ18g017kS2mfAO1O1S2nQ1^O2g019BS2oQ1aQ12Q2nQ1^O3Q1[Q2nQ1^O2O2Q1[Q18Q2mfBO1O1Q1^O2Q1`Q2oQ1aQ12Q18Q2mfCO1O1Q1^O3Q15Q15Q16Q17Q18Q2mQ1`Q10Q1hfBO1g019eS2pQ1kQ1lQ12Q12Q1oQ1qQ1}Q18Q2mQ1`Q10f1Q2pQ1uQ1<Q1>O1Q1kQ1wQ2mfEO1O2O2Q1gfEO1Q27fEO1g01;?S2qfEO1g01<[S2rfEO1Q2=fEO1Q2@fEO1Q2DfEO1Q2FfEO1g01>4S2sfEO1Q2IfEO1O;Q2pQ1uQ1yQ18Q2mfEO1O1Q1<Q1>O1O2Q2mfEO1O2Q1gfEO1Q27fEO1Q2qfEO1Q2rfEO1Q2=fEO1Q2@fEO1Q2DfEO1Q2FfEO1Q2sfEO1Q2IfEO1O;n0100000020000S2tO1S2uO1Q1tQ2uO1O7Q2uO2Q1gQ2tO1Q27Q2tO1Q2qQ2tO1Q2rQ2tO1Q2=Q2tO1Q2@Q2tO1Q2DQ2tO1Q2FQ2tO1Q2sQ2tO1Q2IQ2tO1O;Q2tn0100000020101O1S2vO1S2wO2Q1;Q2wQ1@O2O2Q15Q12Q15Q16Q17g01?NS2xQ12Q12g01?iS2yQ12O1Q17g01@ES2zQ12Q12Q1og01@YS2{Q12Q1mQ1nQ12O4S2|f0g01A2S2}Q2mQ1`Q10Q1hfCO1Q2pQ1kQ1lQ12Q12Q1oQ1qQ2YQ18Q2mQ1`Q10f2Q2pQ1uQ1<Q1>O1Q1kQ1wQ2mfFO1O2O2Q1gfFO1Q27fFO1Q2qfFO1Q2rfFO1Q2=fFO1Q2@fFO1Q2DfFO1Q2FfFO1Q2sfFO1Q2IfFO1O;S2~Q2pQ1uQ1yQ18Q2mfFO1O1Q1<Q1>O1O2S30Q2mfFO1O2Q1gfFO1Q27fFO1Q2qfFO1Q2rfFO1Q2=fFO1Q2@fFO1Q2DfFO1Q2FfFO1Q2sfFO1Q2IfFO1O;S31n0100000020000S32O1S33O1Q1tQ33O1O7Q33O2Q1gQ32O1Q27Q32O1Q2qQ32O1Q2rQ32O1Q2=Q32O1Q2@Q32O1Q2DQ32O1Q2FQ32O1Q2sQ32O1Q2IQ32O1O;Q32n0100000020101O1S34O1O6O5S35O2Q1;Q35Q1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ34O1O6O5S36O2Q1;Q36Q1@O2O2pB1120Q15Q16Q17Q1EQ2vO1S37O2Q1;Q37Q1IO2O2O2O2O2f1Q1aQ12Q18Q2mfDO1O1Q1^O3S38Q1hfBO1Q1`Q1`Q15Q15Q16Q17Q18Q2mQ1`Q10f0Q2pQ1kQ1lQ12Q12Q1oQ1qQ1rfDQ1sO2S39Q18Q2mQ2pQ1uQ1<Q1>O1Q1kQ1wQ2mfGO1O2O2Q1gfGO1Q27fGO1Q2qfGO1Q2rfGO1Q2=fGO1Q2@fGO1Q2DfGO1Q2FfGO1Q2sfGO1Q2IfGO1O;S3:O1S3;O1Q1tQ3;O1S3<O7Q3;O2Q1gQ3:O1Q27Q3:O1Q2qQ3:O1Q2rQ3:O1Q2=Q3:O1Q2@Q3:O1Q2DQ3:O1Q2FQ3:O1Q2sQ3:O1Q2IQ3:O1O;S3=Q3:n0100000020100O1S3>O1S3?O2Q1;Q3?Q1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q2mQ1`Q10f1Q2pQ1kQ1lQ12Q12Q1oQ1qQ1rfEQ1sO2S3@Q18Q2mQ2pQ1uQ1<Q1>O1Q1kQ1wQ2mfHO1O2O2Q1gfHO1Q27fHO1Q2qfHO1Q2rfHO1Q2=fHO1Q2@fHO1Q2DfHO1Q2FfHO1Q2sfHO1Q2IfHO1O;S3AO1S3BO1Q1tQ3BO1O7Q3BO2Q1gQ3AO1Q27Q3AO1Q2qQ3AO1Q2rQ3AO1Q2=Q3AO1Q2@Q3AO1Q2DQ3AO1Q2FQ3AO1Q2sQ3AO1Q2IQ3AO1O;Q3An0100000020100O1S3CO1O6O5S3DO2Q1;Q3DQ1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ3CO1O6O5S3EO2Q1;Q3EQ1@O2O2pB1120Q15Q16Q17Q1EQ3>O1S3FO2Q1;Q3FQ1IO2O2O2O2O2f0g01BMS3GQ15Q16Q17Q1<Q1>O1O2Q1;Q1<Q1>O1Q1@O2O2S3HQ15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q2mfGO1O1O6O5S3IO2Q1;Q3IQ1@O2O2pB1120S3JQ15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1lQ12Q12Q1oQ1qQ39Q1<Q1>O1Q1wO7O6O5S3KO2Q1;Q3KQ1@O2O2pB1120S3LQ15Q16Q17Q1EQ2mfFO1O1S3MO2Q1;Q3MQ1IO2O2S3NO2S3OO2S3Pg01BhQ1GQ1HO2S3QQ1;Q17Q1GO2S3RQ16Q17Q1HO2Q1;Q17Q1IO2pB1000S3SpB1000S3TQ16Q17Q1GO2S3Ug01CPS3Vg01ClQ1GQ1Hf1O3pB0000i252HapB0125S3WQ3UQ3VQ16Q17Q1IO2pB1000pB1125S3Xf1Q22g01DPg01E6Q17Q1GO2O2Q3ReO1S3YQ3Sg01EWS3Zg01F7S3[O1Q11Q3[O1g01FcS3\Q12O1g01GAS3]Q12O1g01G_S3^g01HCS3_Q12O1g01HnS3`g01IMS3aQ3ag01ImS3bg01JMS3cQ3_Q12O1Q3`Q3aQ3aQ3bg01K1S3dQ12g01K\S3eQ12Q17O2S3fg01L?S3gQ3eQ12Q1<Q1>O1O2S3hO4g01LfS3iO7Q3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q3hg01MFS3jQ3eQ12Q1@O2S3kO4Q3iO7O7g01MmQ3_Q12O1Q3bO2S3lg01NOf0f2Q22Q1`g01OAS3mO2Q1aQ1`g01Oaf0f2O2Q3mO3dg01PMQ12Q17f1O3O4S3ni264__ffpB2126i278__varmappB2127i285__witpB2128Q3Hf0i297__arithpB2129i2:6__sat6pB212:i2;6__sat5pB212;pB212:S3oQ3GQ3JQ3Of:Q3GQ3LQ3NQ12Q1mf0Q39O2S3pg01PlS3qQ1aQ12f0Q39O3S3rg01QLS3sQ3rO1O2S3tQ3qQ1aQ12f1Q3@O3S3uQ3sQ3uO1S3vQ15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f2Q1lQ12Q12Q1oQ1qQ1rfFQ1sO2S3wQ1<Q1>O1Q1wO7O6O5S3xO2Q1;Q3xQ1@O2O2f0Q1aQ12f2Q3wO3S3yg01QeS3zQ12Q1rfGQ1sO2S3{Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1lQ12Q12Q1oQ1qQ1rfHQ1sO2S3|Q1<Q1>O1Q1wO7O6O5S3}O2Q1;Q3}Q1@O2O2pB0120Q3zg01RCS3~Q12O1g01ReS40Q12Q1<Q1>O1O2S41Q3~Q12O1Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17f0O5S42O2Q1;Q42Q1@O2O2i2<1opB012<S43Q3oQ15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q41O5S44O2Q1;Q44Q1@O2O2eQ2zQ12Q12Q1oQ2|Q3{Q1lQ12Q12Q1oQ1qQ3{Q1<Q1>O1Q1wO7S45O6g01SGS46Q12Q1bQ12Q1mQ1nO3S47g01SiQ12Q1mQ1nO3S48Q2{Q12Q1mQ1nO3S49Q1vQ12Q1mQ1nO3S4:Q1pQ12Q1mQ1nO3S4;g01T@Q12Q1mQ1nO3S4<g01TWQ12Q1mQ1nO3S4=g01ToQ12Q1mQ1nO3S4>Q1mg01UFQ12Q1mQ1nO3S4?Q12Q1wQ3{Q1<Q1>O1O?O6f3f0O6i2=1epB012=f0O1Q3sQ3yO1S4@Q3zQ3~Q12O1Q2zQ12Q12Q1oQ2|f3Q1wO6S4AQ43Q3zQ3~Q12O1g01U_S4BQ12O1Q43Q3QQ3TQ3WQ3XQ3YQ3SQ3ZQ3[O1Q11Q3[O1Q3\Q12O1Q3]Q12O1Q3^Q3_Q12O1Q3`Q3aQ3aQ3bQ3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q3fQ3gQ3fO4Q3iO7Q3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q3fQ3jQ3kO4Q3iO7O7Q3lQ3npB2126pB2127pB2128Q15Q16Q17Q17O2Q1;Q17Q1@O2O2f0pB2129pB212:pB212;pB212:Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q4BQ12O1O5S4CO2Q1;Q4CQ1@O2O2eS4DQ4Ag01VAS4EQ12Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q1mQ4?Q12f3O=O6Q2zQ12Q12Q1oQ2|f3Q45O6g01V_S4FQ12Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q1mQ4?Q12Q1wQ3{f3Q1<Q1>O1Q1aQ12Q3{f3O3S4Gg01WAQ12g01W]fHQ1sO2S4Hf4f0O4Q1aQ12f4Q4HO3g01X<g01X[S4If2f0O1O2i2>3HeqpB212>i2?1HpB012?Q3sQ4GO1eS4JOAO6i2@3NE'pB012@f0O1i2A1si2B1nn200112A01021112=1112Bi2C1dpB212CpB0120f5O4O4O4Q15Q3HQ3PO2S4KeQ4KeQ15Q15Q16Q17Q18Q2mQ2pQ1kQ1lQ12Q12Q1oQ1qQ2YQ18Q2mQ2~O1S4LO1S4MQ1tQ4LO1O7Q4LO2Q1gQ2~O1Q27Q2~O1Q2qQ2~O1Q2rQ2~O1Q2=Q2~O1Q2@Q2~O1Q2DQ2~O1Q2FQ2~O1Q2sQ2~O1Q2IQ2~O1O;O1S4NO1S4OO2Q1;Q4OQ1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q2mQ3=O1S4PO1O6O5S4QO2Q1;Q4QQ1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ4PO1O6O5S4RO2Q1;Q4RQ1@O2O2pB1120Q15Q16Q17Q1EQ4NO1S4SO2Q1;Q4SQ1IO2O2O2O2O2eQ3GQ3HQ15Q3JQ15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1wO6S4TO5S4UO2Q1;Q4UQ1@O2O2pB1120S4VQ3NO2S4WO2S4XQ3oQ3GQ3JQ4Wf:Q3GQ4VQ3NQ12Q3zQ3~Q12O1Q4BQ12O1Q43Q4DQ4TQ4EQ12Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q1mQ4?Q12f0O=O6pB0120f5O4O4O4Q15Q3HQ4XO2S4YeQ4YeQ15Q15Q16Q17Q4MO2Q1;Q4MQ1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q3;O1O6O5S4ZO2Q1;Q4ZQ1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q3<O6O5S4[O2Q1;Q4[Q1@O2O2pB1120Q15Q16Q17Q1EQ4LO1S4\O2Q1;Q4\Q1IO2O2O2O2O2en0112201020101pB2122i2D1EpB012Df0O1Q3sQ38O1Q1hfBO1Q1`Q1`Q15Q15Q16Q17Q18Q2mQ1`Q10f0Q2pQ1kQ1lQ12Q12Q1oQ1qQ39Q18Q2mQ2pQ1uQ1yQ18Q2mfGO1O1Q1<Q1>O1O2S4]Q2mfGO1O2Q1gfGO1Q27fGO1Q2qfGO1Q2rfGO1Q2=fGO1Q2@fGO1Q2DfGO1Q2FfGO1Q2sfGO1Q2IfGO1O;S4^O1S4_O1Q1tQ4_O1S4`O7Q4_O2Q1gQ4^O1Q27Q4^O1Q2qQ4^O1Q2rQ4^O1Q2=Q4^O1Q2@Q4^O1Q2DQ4^O1Q2FQ4^O1Q2sQ4^O1Q2IQ4^O1O;S4aQ4^n0100000020100O1S4bO1S4cO2Q1;Q4cQ1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q2mQ1`Q10f1Q2pQ1kQ1lQ12Q12Q1oQ1qQ3@Q18Q2mQ2pQ1uQ1yQ18Q2mfHO1O1Q1<Q1>O1O2Q2mfHO1O2Q1gfHO1Q27fHO1Q2qfHO1Q2rfHO1Q2=fHO1Q2@fHO1Q2DfHO1Q2FfHO1Q2sfHO1Q2IfHO1O;S4dO1S4eO1Q1tQ4eO1O7Q4eO2Q1gQ4dO1Q27Q4dO1Q2qQ4dO1Q2rQ4dO1Q2=Q4dO1Q2@Q4dO1Q2DQ4dO1Q2FQ4dO1Q2sQ4dO1Q2IQ4dO1O;Q4dn0100000020100O1S4fO1O6O5S4gO2Q1;Q4gQ1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ4fO1O6O5S4hO2Q1;Q4hQ1@O2O2pB1120Q15Q16Q17Q1EQ4bO1S4iO2Q1;Q4iQ1IO2O2O2O2O2f0Q3GQ15Q16Q17Q30O2Q1;Q30Q1@O2O2S4jQ15Q3JQ15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1lQ12Q12Q1oQ1qQ39Q4]Q1tQ2mfGO1O1S4kO7O6O5S4lO2Q1;Q4lQ1@O2O2pB1120S4mQ3NO2S4nO2S4oQ3QQ3TQ3WQ3XQ3YQ3SQ12Q3ZQ3[O1Q11Q3[O1g01Y8Q12f1O2Q3]Q12O1g01YVS4pQ3_Q12O1Q3`Q3aQ3aQ3bg01Z:Q3_Q12O1Q3`Q3aQ3aQ3bQ3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12g01Z^Q12Q1>O2S4qg01[AQ3eQ12Q1^O2O4Q3iO7O6Q4BQ3aO1Q4pQ3_Q12O1Q3`Q3aQ3aQ3bQ3^Q3_Q12O1Q3`Q3aQ3aQ3bQ3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q3fQ3gQ4qO4Q3iO7Q3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q4qQ3jQ3kO4Q3iO7O7Q4BQ3aO1Q3^Q3_Q12O1Q3`Q3aQ3aQ3bQ3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q3fQ3gg01[hQ12Q4qQ3hO3S4rO4Q3iO7Q3cQ3_Q12O1Q3`Q3aQ3aQ3bQ3dQ12Q4rQ3jQ3kO4Q3iO7O7O8O8Q3lQ3npB2126pB2127pB2128i2E4__x1pB012ES4sQ12Q1aQ12f0Q1^O3Q4IpB1000Q15Q16Q17f1O2Q1;f1Q1@O2O2Q15Q16Q17Q1yf2Q1<Q1>O1O2S4tO2Q1;Q4tQ1@O2O2pB1000pB1000pB112ES4uf0Q18Q2mfJO1O1S4vf5fBO3pB2129pB212:pB212;pB212:S4wQ3GQ3JQ4nf:Q3GQ4mQ3NQ12Q3pQ3tQ3qQ3uQ3vQ15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f2Q1lQ12Q12Q1oQ1qQ3wQ1yQ18Q2mfIO1O1Q1<Q1>O1O2Q1tQ2mfIO1O1O7O6O5S4xO2Q1;Q4xQ1@O2O2f0Q3yQ3zQ12Q3{Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1lQ12Q12Q1oQ1qQ3|Q1yQ18Q2mfKO1O1Q1<Q1>O1O2Q1tQ2mfKO1O1O7O6O5S4yO2Q1;Q4yQ1@O2O2pB0120Q3zQ3~Q12O1Q40Q12Q1yQ4vQ1<Q1>O1O2S4zO2S4{Q43Q3QQ3TQ3WQ3XQ3YQ3SQ4sQ4uf0Q18Q2mfNO1O1f9fFO3pB2129pB212:pB212;pB212:Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q4{O5S4|O2Q1;Q4|Q1@O2O2eQ2zQ12Q12Q1oQ2|Q3{Q1lQ12Q12Q1oQ1qQ3{Q4zQ1tQ2mfJO1O1S4}O7S4~O6Q46Q12Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q1mQ4?Q12Q4}Q3{Q4zO?O6f3f0O6pB012=f0O1Q4@Q3zQ3~Q12O1Q2zQ12Q12Q1oQ2|f3Q4}O6Q43f:f3O1Q2zQ12Q12Q1oQ2|f3Q4~O6Q4FQ12Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q1mQ4?Q12Q4}Q3{f3Q4zQ4JOAO6pB012@f0O1n200112A01021112=1112BpB212CpB0120f5O4O4O4Q15Q4jQ4oO2S50eQ50eQ15Q15Q16Q17Q18Q2mQ2pQ1kQ1lQ12Q12Q1oQ1qQ2YQ18Q2mQ31O1S51O1S52Q1tQ51O1O7Q51O2Q1gQ31O1Q27Q31O1Q2qQ31O1Q2rQ31O1Q2=Q31O1Q2@Q31O1Q2DQ31O1Q2FQ31O1Q2sQ31O1Q2IQ31O1O;O1S53O1S54O2Q1;Q54Q1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q2mQ4aO1S55O1O6O5S56O2Q1;Q56Q1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ55O1O6O5S57O2Q1;Q57Q1@O2O2pB1120Q15Q16Q17Q1EQ53O1S58O2Q1;Q58Q1IO2O2O2O2O2eQ3GQ4jQ15Q3JQ15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q4kO6O5S59O2Q1;Q59Q1@O2O2pB1120S5:Q3NO2S5;O2S5<Q4wQ3GQ3JQ5;f:Q3GQ5:Q3NQ12f7f0O1pB0120f5O4O4O4Q15Q4jQ5<O2S5=eQ5=eQ15Q15Q16Q17Q52O2Q1;Q52Q1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q4_O1O6O5S5>O2Q1;Q5>Q1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q4`O6O5S5?O2Q1;Q5?Q1@O2O2pB1120Q15Q16Q17Q1EQ51O1S5@O2Q1;Q5@Q1IO2O2O2O2O2en0112201020101pB2122i2F2NEpB012Ff0O1i2G1rn10212212G01021112=1112BpB2122pB212GQ15Q15Q16Q17Q18Q2SO1S5AO2Q1;Q5AQ1@O2O2Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q2}Q19Q2cO1S5BO1O6O5S5CO2Q1;Q5CQ1@O2O2pB1120Q15Q12Q15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f0Q1tQ5BO1O6O5S5DO2Q1;Q5DQ1@O2O2pB1120Q15Q16Q17Q1EQ2SO1S5EO2Q1;Q5EQ1IO2O2O2O2O2eQ14Q1ZO1eQ12Q16f@f0O2Q1[Q18Q19fCO1O1Q1^O2Q1`Q1`Q1aQ1og01\KS5FQ19fEO1O1Q5FQ19Q1`Q10Q1hfBO1Q1iQ2ZQ1`Q10f0Q2[Q2`n0100000020000S5GO2Q5Gn0100000020100O1O1O3f0Q1hfAO1Q1`Q1`Q1aQ1oQ5FQ19fFO1O1S5HQ5FQ19Q1`Q10f0Q1iQ1jQ1kQ1lQ12Q12Q1oQ1qQ39Q18f0O1Q1tf0O1O7f0O2pB0121S5IQ1iQ1xfFO2S5JO2Q5Jn0100000020100O1O1O3f0Q22Q1oQ5FQ19Q2\O1O1O2Q22Q1oQ5FQ19Q2[O1O1O2n0112201020100pB2122Q1hfAO1Q1`Q1`Q1aQ1oQ5HQ5FQ19Q1`Q10f0Q1iQ5IQ1iQ1zfFO2S5KO2Q5Kn0100000020100O1O1O3f0Q22Q1oQ5FQ19Q2aO1O1O2Q22Q1oQ5FQ19Q2`O1O1O2n0112201020100pB2122n0112201020101pB2122Q1aQ1oQ5FQ19fCO1O1Q5FQ19Q1Jf@Q1KfCO1O2S5LO1O1O3S5MeQ5Mg01]dQ1oQ5FQ19fDO1O1Q1oQ15Q16Q17Q2xQ12Q12Q2yQ12O1Q17Q2zQ12Q12Q1oQ2|f3f0O6O5S5NO2Q1;Q5NQ1IO2O2i2H1gpB012Hg01^@fDfCfBf@f2f1O6Q5FQ19Q1JfAQ1KfDO1O2O1O1f0O6pB212?Q15Q16Q17g01_gQ5Lf1O2S5OO2Q1;Q5OQ1IO2O2ei2I4Hsc0pB012Ii2J3sc0pB012Jg01a>Q1Zf?O2eODi2K2X4pB012Ki2L2X3pB012Lf1f0O2n2001000000121000000pB012?i2M2X2pB012Mf1f0O2n2011000000121000000pB012?i2N2X1pB012Nf1f0O2n2011000000121000000pB212?i2O1KpB012OpB0124pB0121i2P2LBpB012Pi2Q2stpB012Qi2R<CEIL_RANGE__pB212Ro").
Qed.

Lemma KINV_fg_usage st LB c g p i : KINV st LB c -> LPRE st LB c g p i -> KINV (fg_usage_st st g) LB (m_sizeclass (get_meta_rec st g) + 1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K L. unfold fg_usage_st. destruct (_ <? 48).
  - apply (KINV_set_usage st LB c); [exact K| exact (lp_class _ _ _ _ _ _ L)].
  - eapply KINV_mono; [exact K|]. pose proof (lp_class _ _ _ _ _ _ L). lia.
Qed.



Lemma KINV_aor : forall st LB c g p i,
  KINV st LB c -> LPRE st LB c g p i -> KINV (aor_st st g i) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p i K L. pose proof (lpre_gmeta _ _ _ _ _ _ K L) as GO.
  pose proof (lp_i _ _ _ _ _ _ L) as Hi. pose proof (go_li _ _ _ GO) as LI.
  assert (RQ : forall q, get_meta_rec (aor_st st g i) q =
            if aptr_eqb q g then m_set_freed (Z.lor (m_freed (get_meta_rec st g)) (bit i)) (get_meta_rec st g) else get_meta_rec st q).
  { intros q. unfold aor_st. rewrite rec_upd. reflexivity. }
  apply (KINV_xfer st (aor_st st g i) LB) with (c := c); try reflexivity.
  - intros q _. rewrite RQ. case_ptr q g; [| apply geom_eq_refl]. repeat split; reflexivity.
  - intros q b HB. pose proof (ki_gmetas _ _ _ K b q HB) as GQ. rewrite RQ. case_ptr q g.
    + cbn [m_avail m_freed m_set_freed].
      split; [exact (go_avail _ _ _ GQ)|].
      split; [apply (lor_range 32); [exact (go_freed _ _ _ GQ)| apply bit_range; lia]|].
      intros k Hk. split; [intros T; exact (proj1 (go_bits _ _ _ GQ k Hk) T)|].
      rewrite Z.lor_spec, testbit_bit by lia. intros T. apply orb_true_iff in T.
      destruct T as [T|T]; [exact (proj2 (go_bits _ _ _ GQ k Hk) T)| apply Z.eqb_eq in T; lia].
    + exact (conj (go_avail _ _ _ GQ) (conj (go_freed _ _ _ GQ) (go_bits _ _ _ GQ))).
  - intros q b j HB Hj NFR FR. rewrite RQ in FR. case_ptr q g; [| tauto].
    assert (b = p) as -> by (exact (ki_ginj _ _ _ K b p g HB (lp_hosts _ _ _ _ _ _ L))).
    unfold slot_free in NFR, FR. cbn [m_freed m_avail m_set_freed] in FR. rewrite Z.lor_spec, testbit_bit in FR by lia.
    assert (j = i) as ->.
    { destruct (Z.eqb_spec i j); [lia|]. rewrite orb_false_r in FR. tauto. }
    split; [exact (lp_nogroup _ _ _ _ _ _ L)| exact (lp_noblock _ _ _ _ _ _ L)].
  - exact K.
  - apply (links_ext st (aor_st st g i)); [reflexivity | intros q; rewrite RQ; case_ptr q g; split; reflexivity | exact (ki_links _ _ _ K)].
  - apply (heads_lx st (aor_st st g i)); [reflexivity | intros q; rewrite RQ; case_ptr q g; split; reflexivity | intros sc; reflexivity | reflexivity | intros q _; rewrite RQ; case_ptr q g; split; reflexivity | exact (ki_heads _ _ _ K)].
  - apply (homog_lx st (aor_st st g i)); [reflexivity | intros q; rewrite RQ; case_ptr q g; split; reflexivity | intros q _; rewrite RQ; case_ptr q g; split; reflexivity | exact (ki_links _ _ _ K) | exact (ki_hom _ _ _ K)].
  - exact (ki_cx _ _ _ K).
  - exact (ki_usage _ _ _ K).
Qed.

Lemma KINV_act : forall st LB c a act,
  KINV st LB c -> is_gm st a -> m_avail (get_meta_rec st a) = 0 -> 0 <= act ->
  KINV (act_st st a act) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c a act K GM AV Hact. destruct GM as [b HB]. pose proof (ki_gmetas _ _ _ K b a HB) as GO.
  assert (RQ : forall q, get_meta_rec (act_st st a act) q =
            if aptr_eqb q a then m_set_avail (Z.land (m_freed (get_meta_rec st a)) act) (m_set_freed (Z.ldiff (m_freed (get_meta_rec st a)) act) (get_meta_rec st a)) else get_meta_rec st q).
  { intros q. unfold act_st. rewrite rec_upd. reflexivity. }
  apply (KINV_xfer st (act_st st a act) LB) with (c := c); try reflexivity.
  - intros q _. rewrite RQ. case_ptr q a; [| apply geom_eq_refl]. repeat split; reflexivity.
  - intros q b' HB'. pose proof (ki_gmetas _ _ _ K b' q HB') as GQ. rewrite RQ. case_ptr q a.
    + cbn [m_avail m_freed m_set_freed m_set_avail].
      split; [apply (land_range 32); [exact (go_freed _ _ _ GQ)| exact Hact]|].
      split; [apply (ldiff_range 32); exact (go_freed _ _ _ GQ)|].
      intros k Hk. rewrite Z.land_spec, Z.ldiff_spec.
      split; intros T; apply andb_true_iff in T; destruct T as [T _]; exact (proj2 (go_bits _ _ _ GQ k Hk) T).
    + exact (conj (go_avail _ _ _ GQ) (conj (go_freed _ _ _ GQ) (go_bits _ _ _ GQ))).
  - intros q b' j HB' Hj NFR FR. exfalso. apply NFR. rewrite RQ in FR. case_ptr q a; [| exact FR].
    unfold slot_free in FR |- *. cbn [m_avail m_freed m_set_freed m_set_avail] in FR. rewrite Z.land_spec, Z.ldiff_spec in FR.
    left. destruct FR as [T|T]; apply andb_true_iff in T; tauto.
  - exact K.
  - apply (links_ext st (act_st st a act)); [reflexivity | intros q; rewrite RQ; case_ptr q a; split; reflexivity | exact (ki_links _ _ _ K)].
  - apply (heads_lx st (act_st st a act)); [reflexivity | intros q; rewrite RQ; case_ptr q a; split; reflexivity | intros sc; reflexivity | reflexivity | intros q _; rewrite RQ; case_ptr q a; split; reflexivity | exact (ki_heads _ _ _ K)].
  - apply (homog_lx st (act_st st a act)); [reflexivity | intros q; rewrite RQ; case_ptr q a; split; reflexivity | intros q _; rewrite RQ; case_ptr q a; split; reflexivity | exact (ki_links _ _ _ K) | exact (ki_hom _ _ _ K)].
  - exact (ki_cx _ _ _ K).
  - exact (ki_usage _ _ _ K).
Qed.




Definition hkind (st : mstate) (h : lhead) (x : aptr) : Prop :=
  match h with
  | LActive sc => is_gm st x /\ m_sizeclass (get_meta_rec st x) = sc
  | LFree => ~ is_gm st x
  end.

Lemma free_head_not_gm st LB c h : KINV st LB c -> c_free_meta_head (ctx st) = Some h -> ~ is_gm st h.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros K H. exact (proj1 (proj2 (proj2 (kinv_free_head st LB c h K H)))). Qed.

Lemma KINV_queue_gen st LB c g h :
  KINV st LB c -> meta_slot st g ->
  m_next (get_meta_rec st g) = None -> m_prev (get_meta_rec st g) = None ->
  match h with
  | LActive sc => is_gm st g /\ m_sizeclass (get_meta_rec st g) = sc /\ 0 <= sc < 48
  | LFree => ~ is_gm st g /\ m_mem (get_meta_rec st g) = None
  end ->
  KINV (queue_st h g st) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K MSg N0 P0 HH.
  pose proof (ki_links _ _ _ K) as L. pose proof L as [LN LP LNN LS].
  pose proof (ki_heads _ _ _ K) as CH. pose proof CH as [CF CA]. pose proof (ki_hom _ _ _ K) as HO.
  pose proof (sbl_queue st h g) as S. set (st' := queue_st h g st) in *.
  assert (GK : hkind st h g) by (destruct h; cbn; tauto).
  assert (EGM : forall x, is_gm st' x <-> is_gm st x) by (intros x; apply is_gm_ext; exact (sbl_groups _ _ S)).
  assert (ESC : forall x, m_sizeclass (get_meta_rec st' x) = m_sizeclass (get_meta_rec st x)).
  { intros x. destruct (data_of_fields st st' x (sbl_data _ _ S x)) as (_ & _ & _ & _ & _ & E & _). exact E. }
  assert (EMM : forall x, m_mem (get_meta_rec st' x) = m_mem (get_meta_rec st x)).
  { intros x. destruct (data_of_fields st st' x (sbl_data _ _ S x)) as (E & _). exact E. }
  assert (MSx : forall x, meta_slot st x -> meta_slot st' x) by (intros x; apply (meta_slot_sbl st st' x S)).
  
  assert (HD : forall hd, get_head st h = Some hd ->
             m_next (get_meta_rec st hd) <> None /\ hd <> g /\ hkind st h hd /\
             exists pv, m_prev (get_meta_rec st hd) = Some pv /\ pv <> g /\ m_next (get_meta_rec st pv) = Some hd /\ hkind st h pv).
  { intros hd Hhd.
    assert (N : m_next (get_meta_rec st hd) <> None /\ hkind st h hd).
    { destruct h as [sc|]; cbn in Hhd |- *.
      - destruct (CA _ _ Hhd) as (_ & N & GM & SC). auto.
      - split; [exact (proj1 (CF _ Hhd))| exact (free_head_not_gm st LB c hd K Hhd)]. }
    destruct N as [N HK]. split; [exact N|]. split; [congruence|]. split; [exact HK|].
    destruct (m_prev (get_meta_rec st hd)) as [pv|] eqn:PV; [| exfalso; apply N; apply (proj2 (LNN hd)); exact PV].
    exists pv. destruct (LP hd pv PV) as [NP _]. split; [reflexivity|]. split; [congruence|]. split; [exact NP|].
    destruct (HO pv hd NP) as [G1 G2]. destruct h as [sc|]; cbn in HK |- *.
    - destruct HK as [GMh SCh]. assert (GMp : is_gm st pv) by tauto. split; [exact GMp|]. rewrite <- (G2 GMp). exact SCh.
    - tauto. }
  apply (KINV_xfer_sbl st st' LB c S K).
  - 
    destruct (get_head st h) as [hd|] eqn:Hhd.
    + destruct (HD hd eq_refl) as (Nhd & NEhd & HKhd & pv & PV & NEpv & Npv & HKpv).
      assert (FN : forall q, m_next (get_meta_rec st' q) = if aptr_eqb q pv then Some g else if aptr_eqb q g then Some hd else m_next (get_meta_rec st q)).
      { intros q. unfold st', queue_st. rewrite Hhd. apply fm_link_next. exact PV. }
      assert (FP : forall q, m_prev (get_meta_rec st' q) = if aptr_eqb q hd then Some g else if aptr_eqb q g then Some pv else m_prev (get_meta_rec st q)).
      { intros q. unfold st', queue_st. rewrite Hhd. apply fm_link_prev. exact PV. }
      constructor.
      * intros m nx Hn. rewrite FN in Hn. rewrite FP.
        destruct (aptr_eqb_spec' m pv) as [->|NEmp]; [| destruct (aptr_eqb_spec' m g) as [->|NEmg]].
        -- assert (nx = g) as -> by congruence. rewrite (aptr_eqb_neq g hd) by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; exact MSg].
        -- assert (nx = hd) as -> by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; apply LS; exact Nhd].
        -- destruct (LN m nx Hn) as [P1 S1].
           destruct (aptr_eqb_spec' nx hd); [subst; exfalso; rewrite PV in P1; assert (m = pv) by congruence; tauto|].
           destruct (aptr_eqb_spec' nx g); [subst; rewrite P0 in P1; discriminate|].
           split; [exact P1| apply MSx; exact S1].
      * intros m pv0 Hp. rewrite FP in Hp. rewrite FN.
        destruct (aptr_eqb_spec' m hd) as [->|NEmh]; [| destruct (aptr_eqb_spec' m g) as [->|NEmg]].
        -- assert (pv0 = g) as -> by congruence. rewrite (aptr_eqb_neq g pv) by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; exact MSg].
        -- assert (pv0 = pv) as -> by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; apply LS; congruence].
        -- destruct (LP m pv0 Hp) as [N1 S1].
           destruct (aptr_eqb_spec' pv0 pv); [subst; exfalso; rewrite Npv in N1; assert (m = hd) by congruence; tauto|].
           destruct (aptr_eqb_spec' pv0 g); [subst; rewrite N0 in N1; discriminate|].
           split; [exact N1| apply MSx; exact S1].
      * intros m. rewrite FN, FP.
        destruct (aptr_eqb_spec' m pv); [subst| destruct (aptr_eqb_spec' m g); [subst|]].
        -- destruct (aptr_eqb_spec' pv hd); [split; discriminate|]. rewrite (aptr_eqb_neq pv g) by congruence.
           assert (m_prev (get_meta_rec st pv) <> None) by (intros E; apply (proj2 (LNN pv)) in E; congruence).
           split; [discriminate| intros E; exfalso; exact (H E)].
        -- rewrite (aptr_eqb_neq g hd) by congruence. split; discriminate.
        -- destruct (aptr_eqb_spec' m hd); [subst; split; [intros E; exfalso; exact (Nhd E)| discriminate]| apply LNN].
      * intros m Hn. rewrite FN in Hn. apply MSx.
        destruct (aptr_eqb_spec' m pv); [subst; apply LS; congruence|]. destruct (aptr_eqb_spec' m g); [subst; exact MSg| apply LS; exact Hn].
    + assert (FN : forall q, m_next (get_meta_rec st' q) = if aptr_eqb q g then Some g else m_next (get_meta_rec st q)).
      { intros q. unfold st', queue_st. rewrite Hhd. apply fm_single_next. }
      assert (FP : forall q, m_prev (get_meta_rec st' q) = if aptr_eqb q g then Some g else m_prev (get_meta_rec st q)).
      { intros q. unfold st', queue_st. rewrite Hhd. apply fm_single_prev. }
      constructor.
      * intros m nx Hn. rewrite FN in Hn. rewrite FP. destruct (aptr_eqb_spec' m g) as [->|NEmg].
        -- assert (nx = g) as -> by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; exact MSg].
        -- destruct (LN m nx Hn) as [P1 S1]. destruct (aptr_eqb_spec' nx g); [subst; rewrite P0 in P1; discriminate|]. split; [exact P1| apply MSx; exact S1].
      * intros m pv0 Hp. rewrite FP in Hp. rewrite FN. destruct (aptr_eqb_spec' m g) as [->|NEmg].
        -- assert (pv0 = g) as -> by congruence. rewrite aptr_eqb_refl. split; [reflexivity| apply MSx; exact MSg].
        -- destruct (LP m pv0 Hp) as [N1 S1]. destruct (aptr_eqb_spec' pv0 g); [subst; rewrite N0 in N1; discriminate|]. split; [exact N1| apply MSx; exact S1].
      * intros m. rewrite FN, FP. destruct (aptr_eqb_spec' m g); [split; discriminate| apply LNN].
      * intros m Hn. rewrite FN in Hn. apply MSx. destruct (aptr_eqb_spec' m g); [subst; exact MSg| apply LS; exact Hn].
  - 
    assert (NXT : forall x, m_next (get_meta_rec st x) <> None -> m_next (get_meta_rec st' x) <> None).
    { intros x Hx. unfold st', queue_st. destruct (get_head st h) as [hd|] eqn:Hhd.
      - destruct (HD hd eq_refl) as (_ & _ & _ & pv & PV & _). rewrite (fm_link_next st g hd pv x PV).
        destruct (aptr_eqb x pv); [discriminate|]. destruct (aptr_eqb x g); [discriminate| exact Hx].
      - rewrite fm_single_next. destruct (aptr_eqb x g); [discriminate| exact Hx]. }
    assert (NXg : m_next (get_meta_rec st' g) <> None).
    { unfold st', queue_st. destruct (get_head st h) as [hd|] eqn:Hhd.
      - destruct (HD hd eq_refl) as (_ & _ & _ & pv & PV & NEpv & _). rewrite (fm_link_next st g hd pv g PV).
        rewrite (aptr_eqb_neq g pv) by congruence. rewrite aptr_eqb_refl. discriminate.
      - rewrite fm_single_next, aptr_eqb_refl. discriminate. }
    constructor.
    + intros h0 Hh0.
      destruct (get_head st h) as [hd|] eqn:Hhd.
      * unfold st' in Hh0. rewrite (queue_ctx_some st h g hd Hhd) in Hh0. destruct (CF h0 Hh0) as [N M]. rewrite EMM. split; [apply NXT; exact N| exact M].
      * destruct h as [sc|].
        -- unfold st' in Hh0. rewrite (queue_fmh_none st sc g Hhd) in Hh0. destruct (CF h0 Hh0) as [N M]. rewrite EMM. split; [apply NXT; exact N| exact M].
        -- pose proof (queue_head_none st LFree g Hhd) as E. cbn [get_head] in E. fold st' in E. rewrite E in Hh0. assert (h0 = g) as -> by congruence.
           rewrite EMM. split; [exact NXg| exact (proj2 HH)].
    + intros sc a Ha.
      assert (OLD : active st sc = Some a -> 0 <= sc < 48 /\ m_next (get_meta_rec st' a) <> None /\ is_gm st' a /\ m_sizeclass (get_meta_rec st' a) = sc).
      { intros Ho. destruct (CA sc a Ho) as (R & N & GM & SC). rewrite ESC. split; [exact R|]. split; [apply NXT; exact N|]. split; [apply EGM; exact GM| exact SC]. }
      destruct (get_head st h) as [hd|] eqn:Hhd.
      * apply OLD. unfold st' in Ha. unfold active in Ha |- *. rewrite (queue_ctx_some st h g hd Hhd) in Ha. exact Ha.
      * destruct h as [sc0|].
        -- destruct (Z.eq_dec sc sc0) as [->|NE].
           ++ pose proof (queue_head_none st (LActive sc0) g Hhd) as E. cbn [get_head] in E. fold st' in E. rewrite E in Ha. assert (a = g) as -> by congruence.
              destruct HH as (GM & SC & R). rewrite ESC. split; [exact R|]. split; [exact NXg|]. split; [apply EGM; exact GM| exact SC].
           ++ apply OLD. unfold st' in Ha. rewrite (queue_active_none st (LActive sc0) g sc Hhd) in Ha by congruence. exact Ha.
        -- apply OLD. unfold st' in Ha. rewrite (queue_active_none st LFree g sc Hhd) in Ha by congruence. exact Ha.
  - 
    assert (HKx : forall x y, hkind st h x -> hkind st h y -> (is_gm st x <-> is_gm st y) /\ (is_gm st x -> m_sizeclass (get_meta_rec st y) = m_sizeclass (get_meta_rec st x))).
    { intros x y Hx Hy. destruct h as [sc|]; cbn in Hx, Hy; [| tauto]. destruct Hx as [Gx Sx], Hy as [Gy Sy]. split; [tauto| intros _; congruence]. }
    intros m nx Hn. rewrite !EGM, !ESC.
    destruct (get_head st h) as [hd|] eqn:Hhd.
    + destruct (HD hd eq_refl) as (Nhd & NEhd & HKhd & pv & PV & NEpv & Npv & HKpv).
      unfold st', queue_st in Hn. rewrite Hhd, (fm_link_next st g hd pv m PV) in Hn.
      destruct (aptr_eqb_spec' m pv) as [->|NEmp]; [assert (nx = g) as -> by congruence; apply HKx; auto|].
      destruct (aptr_eqb_spec' m g) as [->|NEmg]; [assert (nx = hd) as -> by congruence; apply HKx; auto|].
      exact (HO m nx Hn).
    + unfold st', queue_st in Hn. rewrite Hhd, fm_single_next in Hn.
      destruct (aptr_eqb_spec' m g) as [->|NEmg]; [assert (nx = g) as -> by congruence; split; [tauto| reflexivity]|].
      exact (HO m nx Hn).
Qed.

Lemma KINV_queue : forall st LB c g p sc,
  KINV st LB c -> hosts st p g -> sc = m_sizeclass (get_meta_rec st g) -> 0 <= sc < 48 ->
  m_next (get_meta_rec st g) = None -> m_prev (get_meta_rec st g) = None ->
  active st sc <> Some g ->
  KINV (queue_st (LActive sc) g st) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p sc K HB SC R N0 P0 _.
  apply (KINV_queue_gen st LB c g (LActive sc) K (go_slot _ _ _ (ki_gmetas _ _ _ K p g HB)) N0 P0).
  split; [exists p; exact HB|]. split; [symmetry; exact SC| exact R].
Qed.



Lemma KINV_dequeue : forall st LB c g p sc nx,
  KINV st LB c -> hosts st p g -> sc = m_sizeclass (get_meta_rec st g) ->
  m_next (get_meta_rec st g) = Some nx ->
  KINV (dequeue (LActive sc) g st) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p sc nx K HB SC NX.
  pose proof (ki_links _ _ _ K) as L. pose proof L as [LN LP LNN LS].
  pose proof (ki_heads _ _ _ K) as CH. pose proof CH as [CF CA]. pose proof (ki_hom _ _ _ K) as HO.
  pose proof (ki_gmetas _ _ _ K p g HB) as GO. pose proof (go_mem _ _ _ GO) as MEM.
  assert (GMg : is_gm st g) by (exists p; exact HB).
  pose proof (sbl_dequeue st (LActive sc) g) as S. set (st' := dequeue (LActive sc) g st) in *.
  assert (EGM : forall x, is_gm st' x <-> is_gm st x) by (intros x; apply is_gm_ext; exact (sbl_groups _ _ S)).
  assert (ESC : forall x, m_sizeclass (get_meta_rec st' x) = m_sizeclass (get_meta_rec st x)).
  { intros x. destruct (data_of_fields st st' x (sbl_data _ _ S x)) as (_ & _ & _ & _ & _ & E & _). exact E. }
  assert (EMM : forall x, m_mem (get_meta_rec st' x) = m_mem (get_meta_rec st x)).
  { intros x. destruct (data_of_fields st st' x (sbl_data _ _ S x)) as (E & _). exact E. }
  assert (MSx : forall x, meta_slot st x -> meta_slot st' x) by (intros x; apply (meta_slot_sbl st st' x S)).
  destruct (LN g nx NX) as [Pnx Snx].
  destruct (m_prev (get_meta_rec st g)) as [pv|] eqn:PV; [| apply (proj2 (LNN g)) in PV; congruence].
  destruct (LP g pv PV) as [Npv Spv].
  pose proof (dequeue_fmh st sc g) as EF. fold st' in EF.
  pose proof (fun sc' => dequeue_active st sc g nx pv sc' NX PV) as EH. fold st' in EH.
  
  assert (NEfree : forall h0, c_free_meta_head (ctx st) = Some h0 -> h0 <> g).
  { intros h0 Hh0 ->. destruct (CF g Hh0) as [_ M]. congruence. }
  destruct (aptr_eqb_spec' nx g) as [Enx|NEnx].
  - 
    subst nx. assert (pv = g) as -> by congruence.
    assert (FN : forall q, m_next (get_meta_rec st' q) = if aptr_eqb q g then None else m_next (get_meta_rec st q)).
    { intros q. unfold st'. apply dequeue_next_self. exact NX. }
    assert (FP : forall q, m_prev (get_meta_rec st' q) = if aptr_eqb q g then None else m_prev (get_meta_rec st q)).
    { intros q. unfold st'. apply dequeue_prev_self. exact NX. }
    assert (NXo : forall m x, m_next (get_meta_rec st m) = Some x -> m <> g -> x <> g).
    { intros m x Hm NE ->. destruct (LN m g Hm) as [P1 _]. congruence. }
    assert (PVo : forall m x, m_prev (get_meta_rec st m) = Some x -> m <> g -> x <> g).
    { intros m x Hm NE ->. destruct (LP m g Hm) as [P1 _]. congruence. }
    apply (KINV_xfer_sbl st st' LB c S K).
    + constructor.
      * intros m x Hn. rewrite FN in Hn. rewrite FP. destruct (aptr_eqb_spec' m g) as [?|NEmg]; [discriminate|].
        rewrite (aptr_eqb_neq x g) by (exact (NXo m x Hn NEmg)). destruct (LN m x Hn) as [P1 S1]. split; [exact P1| apply MSx; exact S1].
      * intros m x Hp. rewrite FP in Hp. rewrite FN. destruct (aptr_eqb_spec' m g) as [?|NEmg]; [discriminate|].
        rewrite (aptr_eqb_neq x g) by (exact (PVo m x Hp NEmg)). destruct (LP m x Hp) as [P1 S1]. split; [exact P1| apply MSx; exact S1].
      * intros m. rewrite FN, FP. destruct (aptr_eqb_spec' m g); [tauto| apply LNN].
      * intros m Hn. rewrite FN in Hn. destruct (aptr_eqb_spec' m g); [congruence|]. apply MSx. apply LS. exact Hn.
    + constructor.
      * intros h0 Hh0. rewrite EF in Hh0. destruct (CF h0 Hh0) as [N M]. rewrite FN, EMM, (aptr_eqb_neq h0 g) by (exact (NEfree h0 Hh0)). auto.
      * intros sc' a Ha. rewrite EH in Ha. rewrite ?aptr_eqb_refl in Ha.
        destruct (Z.eqb_spec sc' sc); [discriminate|].
        destruct (CA sc' a Ha) as (R & N & GM & SCa).
        assert (NEa : a <> g) by (intros ->; apply n; rewrite SC; symmetry; exact SCa).
        rewrite FN, ESC, (aptr_eqb_neq a g NEa). split; [exact R|]. split; [exact N|]. split; [apply EGM; exact GM| exact SCa].
    + intros m x Hn. rewrite !EGM, !ESC. rewrite FN in Hn. destruct (aptr_eqb_spec' m g); [discriminate|]. exact (HO m x Hn).
  - 
    assert (NEpv : pv <> g) by (intros ->; rewrite Npv in NX; apply NEnx; congruence).
    assert (FN : forall q, m_next (get_meta_rec st' q) = if aptr_eqb q g then None else if aptr_eqb q pv then Some nx else m_next (get_meta_rec st q)).
    { intros q. unfold st'. apply dequeue_next; assumption. }
    assert (FP : forall q, m_prev (get_meta_rec st' q) = if aptr_eqb q g then None else if aptr_eqb q nx then Some pv else m_prev (get_meta_rec st q)).
    { intros q. unfold st'. apply dequeue_prev; assumption. }
    assert (Nnx : m_next (get_meta_rec st nx) <> None) by (intros E; apply (proj1 (LNN nx)) in E; congruence).
    assert (Ppv : m_prev (get_meta_rec st pv) <> None) by (intros E; apply (proj2 (LNN pv)) in E; congruence).
    assert (NXT : forall x, x <> g -> m_next (get_meta_rec st x) <> None -> m_next (get_meta_rec st' x) <> None).
    { intros x NE Hx. rewrite FN, (aptr_eqb_neq x g NE). destruct (aptr_eqb x pv); [discriminate| exact Hx]. }
    apply (KINV_xfer_sbl st st' LB c S K).
    + constructor.
      * intros m x Hn. rewrite FN in Hn. rewrite FP. destruct (aptr_eqb_spec' m g) as [?|NEmg]; [discriminate|].
        destruct (aptr_eqb_spec' m pv) as [->|NEmp].
        -- assert (x = nx) as -> by congruence. rewrite (aptr_eqb_neq nx g NEnx), aptr_eqb_refl. split; [reflexivity| apply MSx; exact Snx].
        -- destruct (LN m x Hn) as [P1 S1].
           destruct (aptr_eqb_spec' x g); [subst; exfalso; rewrite PV in P1; assert (m = pv) by congruence; tauto|].
           destruct (aptr_eqb_spec' x nx); [subst; exfalso; rewrite Pnx in P1; assert (m = g) by congruence; tauto|].
           split; [exact P1| apply MSx; exact S1].
      * intros m y Hp. rewrite FP in Hp. rewrite FN. destruct (aptr_eqb_spec' m g) as [?|NEmg]; [discriminate|].
        destruct (aptr_eqb_spec' m nx) as [->|NEmn].
        -- assert (y = pv) as -> by congruence. rewrite (aptr_eqb_neq pv g NEpv), aptr_eqb_refl. split; [reflexivity| apply MSx; exact Spv].
        -- destruct (LP m y Hp) as [N1 S1].
           destruct (aptr_eqb_spec' y g); [subst; exfalso; rewrite NX in N1; assert (m = nx) by congruence; tauto|].
           destruct (aptr_eqb_spec' y pv); [subst; exfalso; rewrite Npv in N1; assert (m = g) by congruence; tauto|].
           split; [exact N1| apply MSx; exact S1].
      * intros m. rewrite FN, FP. destruct (aptr_eqb_spec' m g); [tauto|].
        destruct (aptr_eqb_spec' m pv); [subst| destruct (aptr_eqb_spec' m nx); [subst|]].
        -- destruct (aptr_eqb_spec' pv nx); [split; discriminate|]. split; [discriminate| intros E; exfalso; exact (Ppv E)].
        -- split; [intros E; exfalso; exact (Nnx E)| discriminate].
        -- apply LNN.
      * intros m Hn. rewrite FN in Hn. destruct (aptr_eqb_spec' m g); [congruence|]. apply MSx.
        destruct (aptr_eqb_spec' m pv); [subst; exact Spv| apply LS; exact Hn].
    + constructor.
      * intros h0 Hh0. rewrite EF in Hh0. destruct (CF h0 Hh0) as [N M]. rewrite EMM. split; [apply NXT; [exact (NEfree h0 Hh0)| exact N]| exact M].
      * intros sc' a Ha. rewrite EH, ?(aptr_eqb_neq nx g NEnx) in Ha. rewrite ESC.
        assert (OLD : active st sc' = Some a -> a <> g -> 0 <= sc' < 48 /\ m_next (get_meta_rec st' a) <> None /\ is_gm st' a /\ m_sizeclass (get_meta_rec st a) = sc').
        { intros Ho NE. destruct (CA sc' a Ho) as (R & N & GM & SCa). split; [exact R|]. split; [apply NXT; auto|]. split; [apply EGM; exact GM| exact SCa]. }
        destruct (Z.eqb_spec sc' sc).
        -- subst sc'. destruct (active st sc) as [a0|] eqn:A0; cbn [optr_eqb] in Ha; [|discriminate].
           destruct (aptr_eqb_spec' a0 g).
           ++ assert (a = nx) as -> by congruence. destruct (CA _ _ A0) as (R & _ & _ & _). destruct (HO g nx NX) as [G1 G2].
              split; [exact R|]. split; [apply NXT; [exact NEnx| exact Nnx]|]. split; [apply EGM; tauto| rewrite (G2 GMg); symmetry; exact SC].
           ++ apply OLD; [exact Ha| congruence].
        -- apply OLD; [exact Ha|]. intros ->. destruct (CA sc' g Ha) as (_ & _ & _ & SCg). apply n. rewrite SC. symmetry. exact SCg.
    + intros m x Hn. rewrite !EGM, !ESC. rewrite FN in Hn. destruct (aptr_eqb_spec' m g) as [?|NEmg]; [discriminate|].
      destruct (aptr_eqb_spec' m pv) as [->|NEmp].
      * assert (x = nx) as -> by congruence. destruct (HO pv g Npv) as [A1 A2]. destruct (HO g nx NX) as [B1 B2].
        split; [tauto|]. intros Gp. rewrite (B2 GMg). exact (A2 Gp).
      * exact (HO m x Hn).
Qed.



Lemma KINV_grp_del : forall st LB c g p,
  KINV st LB c -> hosts st p g -> m_next (get_meta_rec st g) = None ->
  (forall j, 0 <= j <= m_last_idx (get_meta_rec st g) ->
     (s_groups st) !! (slot_start' (get_meta_rec st g) j) = None
     /\ Forall (fun blk => blk_slot blk <> slot_start' (get_meta_rec st g) j) LB) ->
  KINV (grp_del st g p) LB c
  /\ ~ is_gm (grp_del st g p) g
  /\ (forall s j, (s_slots (grp_del st g p)) !! s <> Some (g, j)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p K HB GN CLR.
  pose proof (ki_links _ _ _ K) as L. pose proof L as [LN LP LNN LS].
  pose proof (ki_heads _ _ _ K) as [CF CA]. pose proof (ki_hom _ _ _ K) as HO.
  pose proof (ki_gmetas _ _ _ K) as CG. pose proof (CG p g HB) as GO. pose proof (go_mem _ _ _ GO) as MEM. pose proof (go_li _ _ _ GO) as LI.
  pose proof (ki_slts _ _ _ K) as CS. pose proof (ki_sltt _ _ _ K) as CT. pose proof (ki_ginj _ _ _ K) as GI.
  set (st' := grp_del st g p).
  assert (CNT : 0 <= m_last_idx (get_meta_rec st g) + 1) by lia.
  
  assert (SL : forall s x, (s_slots st') !! s = Some x <->
            (s_slots st) !! s = Some x /\ forall j, 0 <= j <= m_last_idx (get_meta_rec st g) -> s <> slot_start' (get_meta_rec st g) j).
  { intros s x. unfold st', grp_del. rewrite (del_slots_lookup p _ _ (del_group p st) s x CNT). cbn [s_slots del_group set_groups].
    split; intros [H1 H2]; split; auto; intros j Hj; rewrite ?(slot_start'_mem _ p j MEM); [apply H2; lia|].
    rewrite <- (slot_start'_mem _ p j MEM). apply H2. lia. }
  
  assert (GR : forall b gh, (s_groups st') !! b = Some gh <-> b <> p /\ (s_groups st) !! b = Some gh).
  { intros b gh. unfold st'. rewrite grp_del_groups, lookup_delete_Some. split; intros [A B]; split; auto; congruence. }
  assert (HX : forall b q, hosts st' b q <-> b <> p /\ hosts st b q) by (intros; apply hosts_grp_del).
  assert (Hg : forall b, hosts st b g -> b = p) by (intros b Hb; exact (GI b p g Hb HB)).
  assert (Hp : forall q, hosts st p q -> q = g).
  { intros q [ai Hq]. destruct HB as [ai' Hb']. rewrite Hb' in Hq. congruence. }
  assert (GMX : forall q, q <> g -> (is_gm st' q <-> is_gm st q)).
  { intros q NE. split; intros [b Hb]; exists b; [apply HX in Hb; tauto|]. apply HX. split; [| exact Hb]. intros ->. apply NE. apply Hp. exact Hb. }
  assert (NGM : ~ is_gm st' g).
  { intros [b Hb]. apply HX in Hb. destruct Hb as [NE Hb]. apply NE. apply Hg. exact Hb. }
  
  assert (KEEP : forall s, (exists gh, (s_groups st) !! s = Some gh) \/ (exists blk, blk ∈ LB /\ blk_slot blk = s) ->
            forall j, 0 <= j <= m_last_idx (get_meta_rec st g) -> s <> slot_start' (get_meta_rec st g) j).
  { intros s Hs j Hj ->. destruct (CLR j Hj) as [C1 C2]. destruct Hs as [[gh Hgh]|[blk [Hin Hbs]]]; [rewrite C1 in Hgh; discriminate|].
    exact (proj1 (Forall_forall _ _) C2 blk Hin Hbs). }
  assert (LINKED_NE : forall q, m_next (get_meta_rec st q) <> None -> q <> g) by (intros q Hq ->; exact (Hq GN)).
  split; [| split; [exact NGM|]].
  2:{ intros s j Hs. apply SL in Hs. destruct Hs as [H1 H2]. destruct (CS _ _ _ H1) as (_ & E & J). exact (H2 j J E). }
  constructor.
  - apply (links_ext st st'); [reflexivity| intros; split; reflexivity| exact L].
  - constructor.
    + intros h Hh. exact (CF h Hh).
    + intros sc a Ha. destruct (CA sc a Ha) as (R & N & GM & SC). split; [exact R|]. split; [exact N|]. split; [apply GMX; [apply LINKED_NE; exact N| exact GM]| exact SC].
  - intros m nx Hn. change (get_meta_rec st' m) with (get_meta_rec st m) in Hn.
    change (m_sizeclass (get_meta_rec st' nx)) with (m_sizeclass (get_meta_rec st nx)).
    change (m_sizeclass (get_meta_rec st' m)) with (m_sizeclass (get_meta_rec st m)).
    destruct (HO m nx Hn) as [A B].
    assert (NEm : m <> g) by (apply LINKED_NE; rewrite Hn; discriminate).
    assert (NEn : nx <> g).
    { apply LINKED_NE. intros E. apply (proj1 (LNN nx)) in E. destruct (LN m nx Hn) as [P _]. rewrite E in P. discriminate. }
    pose proof (GMX m NEm). pose proof (GMX nx NEn). tauto.
  - intros b q HBq. apply HX in HBq. destruct HBq as [NEb HBq].
    assert (NEq : q <> g) by (intros ->; apply NEb; apply Hg; exact HBq).
    pose proof (CG b q HBq) as GQ.
    constructor; try (change (get_meta_rec st' ?x) with (get_meta_rec st x)); try exact (go_avail _ _ _ GQ); try exact (go_freed _ _ _ GQ);
      try exact (go_li _ _ _ GQ); try exact (go_freeable _ _ _ GQ); try exact (go_sc _ _ _ GQ); try exact (go_maplen _ _ _ GQ);
      try exact (go_bits _ _ _ GQ); try exact (go_mem _ _ _ GQ); try exact (go_region _ _ _ GQ); try exact (go_stride _ _ _ GQ).
    + exact (go_slot _ _ _ GQ).
    + intros ML. destruct (go_nest _ _ _ GQ ML) as (g1 & i1 & b1 & S1 & HB1 & FB & EQB & I1 & NF1 & LT & HK).
      exists g1, i1, b1. change (get_meta_rec st' ?x) with (get_meta_rec st x).
      split. { apply SL. split; [exact S1|]. apply KEEP. left. destruct HBq as [ai Hai]. eexists; exact Hai. }
      split. { apply HX. split; [| exact HB1]. intros ->. pose proof (Hp g1 HB1) as ->.
               destruct (CLR i1 I1) as [C1 _]. rewrite <- EQB in C1. destruct HBq as [ai Hai]. rewrite C1 in Hai. discriminate. }
      change (get_meta_rec st' g1) with (get_meta_rec st g1). change (get_meta_rec st' q) with (get_meta_rec st q).
      split; [exact FB|]. split; [exact EQB|]. split; [exact I1|]. split; [exact NF1|]. split; [exact LT|]. exact HK.
  - intros b gh Hb. apply GR in Hb. destruct Hb as [_ Hb]. exact (ki_grps _ _ _ K b gh Hb).
  - intros b1 b2 q H1 H2. apply HX in H1. apply HX in H2. exact (GI b1 b2 q (proj2 H1) (proj2 H2)).
  - intros s q i Hs. apply SL in Hs. destruct Hs as [Hs NK]. destruct (CS s q i Hs) as (GM & E & I).
    change (get_meta_rec st' q) with (get_meta_rec st q).
    assert (NEq : q <> g) by (intros ->; exact (NK i I E)).
    split; [apply GMX; auto| auto].
  - intros b q i HBq Hi. change (get_meta_rec st' q) with (get_meta_rec st q) in Hi |- *.
    apply HX in HBq. destruct HBq as [NEb HBq].
    assert (NEq : q <> g) by (intros ->; apply NEb; apply Hg; exact HBq).
    apply SL. split; [exact (CT b q i HBq Hi)|].
    intros j Hj E. pose proof (CT p g j HB Hj) as Tg. rewrite <- E, (CT b q i HBq Hi) in Tg. exfalso. apply NEq. congruence.
  - intros b gh o Hb Ho. apply GR in Hb. exact (ki_unk _ _ _ K b gh o (proj2 Hb) Ho).
  - intros q b i HBq Hi. apply HX in HBq. exact (ki_h0 _ _ _ K q b i (proj2 HBq) Hi).
  - apply Forall_forall. intros blk Hin. pose proof (proj1 (Forall_forall _ _) (ki_blks _ _ _ K) blk Hin) as BK.
    destruct BK as [(q & i & b & S1 & HBq & FB & I & NFR & REST) NG SZ].
    constructor; [| unfold st'; rewrite grp_del_groups, lookup_delete_None; right; exact NG | exact SZ].
    exists q, i, b. change (get_meta_rec st' ?x) with (get_meta_rec st x). change (conc st' ?x) with (conc st x). change (get_shadow st' ?x) with (get_shadow st x).
    split. { apply SL. split; [exact S1|]. apply KEEP. right. exists blk. auto. }
    split. { apply HX. split; [| exact HBq]. intros ->. pose proof (Hp q HBq) as ->.
             destruct (CS _ _ _ S1) as (_ & E & _). exact (KEEP (blk_slot blk) (or_intror (ex_intro _ blk (conj Hin eq_refl))) i I E). }
    split; [exact FB|]. split; [exact I|]. split; [exact NFR|]. exact REST.
  - exact (ki_nodup _ _ _ K).
  - exact (ki_cx _ _ _ K).
  - exact (ki_usage _ _ _ K).
  - exact (ki_bk _ _ _ K).
  - exact (ki_ticks _ _ _ K).
Qed.



Lemma KINV_put_meta0 st LB c g :
  KINV st LB c -> ~ is_gm st g -> m_next (get_meta_rec st g) = None ->
  (forall s j, (s_slots st) !! s <> Some (g, j)) ->
  KINV (put_meta g meta0 st) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K NGM GN NS.
  pose proof (ki_links _ _ _ K) as L. pose proof L as [LN LP LNN LS]. pose proof (proj1 (LNN g) GN) as GP.
  assert (RQ : forall q, get_meta_rec (put_meta g meta0 st) q = if aptr_eqb q g then meta0 else get_meta_rec st q) by (intros q; apply rec_put).
  assert (GMne : forall q, is_gm st q -> q <> g) by (intros q Hq ->; exact (NGM Hq)).
  assert (LKne : forall q, m_next (get_meta_rec st q) <> None -> q <> g) by (intros q Hq ->; exact (Hq GN)).
  apply (KINV_xfer st (put_meta g meta0 st) LB) with (c := c); try reflexivity.
  - intros q Hq. rewrite RQ, (aptr_eqb_neq q g (GMne q Hq)). apply geom_eq_refl.
  - intros q b HB. pose proof (ki_gmetas _ _ _ K b q HB) as GQ. rewrite RQ, (aptr_eqb_neq q g (GMne q (ex_intro _ b HB))).
    exact (conj (go_avail _ _ _ GQ) (conj (go_freed _ _ _ GQ) (go_bits _ _ _ GQ))).
  - intros q b j HB _ NFR FR. rewrite RQ, (aptr_eqb_neq q g (GMne q (ex_intro _ b HB))) in FR. tauto.
  - exact K.
  - apply links_put_meta0; [exact L| exact GN].
  - apply (heads_lx st (put_meta g meta0 st)); [reflexivity | | intros sc; reflexivity | reflexivity | | exact (ki_heads _ _ _ K)].
    + intros q. rewrite RQ. case_ptr q g; [rewrite GN, GP; split; reflexivity| split; reflexivity].
    + intros q Hq. rewrite RQ, (aptr_eqb_neq q g (LKne q Hq)). split; reflexivity.
  - apply (homog_lx st (put_meta g meta0 st)); [reflexivity | | | exact L | exact (ki_hom _ _ _ K)].
    + intros q. rewrite RQ. case_ptr q g; [rewrite GN, GP; split; reflexivity| split; reflexivity].
    + intros q Hq. rewrite RQ, (aptr_eqb_neq q g (LKne q Hq)). split; reflexivity.
  - exact (ki_cx _ _ _ K).
  - exact (ki_usage _ _ _ K).
Qed.

Lemma KINV_fm : forall st LB c g,
  KINV st LB c -> meta_slot st g -> ~ is_gm st g ->
  m_next (get_meta_rec st g) = None ->
  (forall s j, (s_slots st) !! s <> Some (g, j)) ->
  KINV (fm_st st g) LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g K MSg NGM GN NS. unfold fm_st.
  apply (KINV_queue_gen (put_meta g meta0 st) LB c g LFree).
  - apply KINV_put_meta0; assumption.
  - exact MSg.
  - rewrite rec_put, aptr_eqb_refl. reflexivity.
  - rewrite rec_put, aptr_eqb_refl. reflexivity.
  - cbn. split; [| rewrite rec_put, aptr_eqb_refl; reflexivity]. intros [b [ai Hb]]. apply NGM. exists b, ai. exact Hb.
Qed.



Lemma snd_slot_start' st g p j : gmeta_ok st g p -> 0 <= j -> snd p + 16 <= snd (slot_start' (get_meta_rec st g) j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros GO Hj. rewrite (slot_start'_mem _ p j (go_mem _ _ _ GO)). cbn [aadd snd].
  pose proof (go_stride _ _ _ GO) as [S16 _]. unfold UNIT in *.
  assert (0 <= get_stride (get_meta_rec st g) * j) by (apply Z.mul_nonneg_nonneg; lia). lia.
Qed.

Lemma free_slot_clear : forall st LB c g p j,
  KINV st LB c -> hosts st p g -> 0 <= j <= m_last_idx (get_meta_rec st g) ->
  slot_free (get_meta_rec st g) j ->
  (s_groups st) !! (slot_start' (get_meta_rec st g) j) = None
  /\ Forall (fun blk => blk_slot blk <> slot_start' (get_meta_rec st g) j) LB.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p j K HB Hj FR.
  pose proof (ki_gmetas _ _ _ K) as CG. pose proof (CG p g HB) as GO. pose proof (ki_sltt _ _ _ K p g j HB Hj) as Tj.
  set (s := slot_start' (get_meta_rec st g) j) in *.
  split.
  - destruct (s_groups st !! s) as [gh|] eqn:Hs; [| reflexivity]. exfalso.
    destruct (ki_grps _ _ _ K s gh Hs) as (g' & Hg' & _).
    assert (HB' : hosts st s g') by (exists (g_active_idx gh); rewrite Hs; destruct gh; cbn in Hg' |- *; subst; reflexivity).
    pose proof (CG s g' HB') as GO'.
    destruct (Z.eq_dec (m_maplen (get_meta_rec st g')) 0) as [ML|ML].
    + destruct (go_nest _ _ _ GO' ML) as (g1 & i1 & b1 & S1 & HB1 & FB & EQB & I1 & NF1 & _).
      rewrite Tj in S1. assert (g1 = g) as -> by congruence. assert (i1 = j) as -> by congruence. exact (NF1 FR).
    + destruct (go_region _ _ _ GO') as (r & _ & _ & _ & _ & _ & TOP). destruct (TOP ML) as [S0 _].
      destruct (go_region _ _ _ GO) as (r0 & _ & _ & P0 & _).
      pose proof (snd_slot_start' st g p j GO ltac:(lia)) as LE. fold s in LE. lia.
  - apply Forall_forall. intros blk Hin E.
    pose proof (proj1 (Forall_forall _ _) (ki_blks _ _ _ K) blk Hin) as BK.
    destruct BK as [(q & i & b & S1 & HBq & FB & I & NFR & _) _ _].
    rewrite E, Tj in S1. assert (q = g) as -> by congruence. assert (i = j) as -> by congruence. exact (NFR FR).
Qed.

Lemma top_region_clear : forall st LB c g p i,
  KINV st LB c -> LPRE st LB c g p i -> m_maplen (get_meta_rec st g) <> 0 ->
  (forall j, 0 <= j <= m_last_idx (get_meta_rec st g) -> j <> i -> slot_free (get_meta_rec st g) j) ->
  forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> b = p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB c g p i K L ML ALLF.
  pose proof (ki_gmetas _ _ _ K) as CG. pose proof (lp_hosts _ _ _ _ _ _ L) as HB. pose proof (CG p g HB) as GO.
  destruct (go_region _ _ _ GO) as (r & Hr & _ & _ & _ & _ & TOP). destruct (TOP ML) as [P0 _].
  assert (REC : forall n, forall b gh, 0 <= snd b < Z.of_nat n -> (s_groups st) !! b = Some gh -> fst b = fst p -> b = p).
  { induction n as [|n IH]; intros b gh Hn Hb Hf; [lia|].
    destruct (ki_grps _ _ _ K b gh Hb) as (g' & Hg' & _).
    assert (HB' : hosts st b g') by (exists (g_active_idx gh); rewrite Hb; destruct gh; cbn in Hg' |- *; subst; reflexivity).
    pose proof (CG b g' HB') as GO'.
    destruct (Z.eq_dec (m_maplen (get_meta_rec st g')) 0) as [ML'|ML'].
    - destruct (go_nest _ _ _ GO' ML') as (g1 & i1 & b1 & S1 & HB1 & FB & EQB & I1 & NF1 & _).
      pose proof (CG b1 g1 HB1) as GO1.
      destruct (go_region _ _ _ GO1) as (r1 & _ & _ & B10 & _).
      pose proof (snd_slot_start' st g1 b1 i1 GO1 ltac:(lia)) as LE. rewrite <- EQB in LE.
      assert (E1 : b1 = p).
      { destruct HB1 as [ai1 Hb1]. apply (IH b1 _ ltac:(lia) Hb1). rewrite FB. exact Hf. }
      subst b1. assert (g1 = g) as ->.
      { destruct HB1 as [ai1 Hb1]. destruct HB as [ai Hb0]. rewrite Hb0 in Hb1. congruence. }
      exfalso. destruct (Z.eq_dec i1 i) as [->|NE].
      + pose proof (lp_nogroup _ _ _ _ _ _ L) as NG. rewrite <- EQB in NG. rewrite NG in Hb. discriminate.
      + exact (NF1 (ALLF i1 I1 NE)).
    - destruct (go_region _ _ _ GO') as (r' & _ & _ & _ & _ & _ & TOP'). destruct (TOP' ML') as [B0 _].
      apply injective_projections; [exact Hf| rewrite B0, P0; reflexivity]. }
  intros b gh Hb Hf.
  destruct (ki_grps _ _ _ K b gh Hb) as (g' & Hg' & _).
  assert (HB' : hosts st b g') by (exists (g_active_idx gh); rewrite Hb; destruct gh; cbn in Hg' |- *; subst; reflexivity).
  destruct (go_region _ _ _ (CG b g' HB')) as (rb & _ & _ & B0 & _).
  apply (REC (S (Z.to_nat (snd b))) b gh); [| exact Hb| exact Hf]. rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
Qed.




Definition ZINV (st : mstate) (Zs : list aptr) : Prop :=
  forall q b, m_mem (get_meta_rec st q) = Some b -> hosts st b q \/ In q Zs.

Lemma ZINV_of_CINV st LB : CINV st LB -> ZINV st [].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros C q b H. left. exact (ci_memh _ _ C q b H). Qed.

Lemma ZINV_ext st st' Zs : (forall q, m_mem (get_meta_rec st' q) = m_mem (get_meta_rec st q)) ->
  s_groups st' = s_groups st -> ZINV st Zs -> ZINV st' Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros EM EG Z q b H. rewrite EM in H. destruct (Z q b H) as [HB|HI]; [left| right; exact HI].
  unfold hosts in *. rewrite EG. exact HB.
Qed.

Lemma ZINV_sbl st st' Zs : same_but_links st st' -> ZINV st Zs -> ZINV st' Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros S. apply ZINV_ext; [| exact (sbl_groups _ _ S)].
  intros q. destruct (data_of_fields st st' q (sbl_data _ _ S q)) as (E & _). exact E.
Qed.

Lemma ZINV_aor st g i Zs : ZINV st Zs -> ZINV (aor_st st g i) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_ext; [| reflexivity]. intros q. unfold aor_st. rewrite rec_upd. destruct (aptr_eqb_spec' q g); [subst; reflexivity| reflexivity]. Qed.

Lemma ZINV_act st a act Zs : ZINV st Zs -> ZINV (act_st st a act) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_ext; [| reflexivity]. intros q. unfold act_st. rewrite rec_upd. destruct (aptr_eqb_spec' q a); [subst; reflexivity| reflexivity]. Qed.

Lemma ZINV_ctx st f Zs : ZINV st Zs -> ZINV (upd_ctx f st) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_ext; reflexivity. Qed.

Lemma ZINV_fg_usage st g Zs : ZINV st Zs -> ZINV (fg_usage_st st g) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Z. unfold fg_usage_st. destruct (_ <? 48); [apply ZINV_ctx|]; exact Z. Qed.

Lemma ZINV_seq st sc Zs : ZINV st Zs -> ZINV (record_seq sc (step_seq st)) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Z. unfold record_seq, step_seq.
  destruct (c_seq (ctx st) =? 255); destruct (sc_in_seq_range sc); repeat apply ZINV_ctx; exact Z.
Qed.

Lemma ZINV_dequeue st h g Zs : ZINV st Zs -> ZINV (dequeue h g st) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_sbl. apply sbl_dequeue. Qed.

Lemma ZINV_queue st h g Zs : ZINV st Zs -> ZINV (queue_st h g st) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_sbl. apply sbl_queue. Qed.

Lemma ZINV_grp_del st g p Zs : ZINV st Zs -> hosts st p g -> ZINV (grp_del st g p) (g :: Zs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Z HB q b H. change (get_meta_rec (grp_del st g p) q) with (get_meta_rec st q) in H.
  destruct (Z q b H) as [Hq|HI]; [| right; right; exact HI].
  destruct (aptr_eqb_spec' b p).
  - subst. right. left. destruct Hq as [ai Hq]. destruct HB as [ai' HB]. rewrite HB in Hq. congruence.
  - left. apply hosts_grp_del. split; [exact n| exact Hq].
Qed.

Lemma ZINV_fm st g Zs : ZINV st (g :: Zs) -> ZINV (fm_st st g) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Z. unfold fm_st. apply ZINV_queue.
  intros q b H. rewrite rec_put in H. destruct (aptr_eqb_spec' q g); [subst; cbn in H; discriminate|].
  destruct (Z q b H) as [Hq|[E|HI]]; [left; exact Hq| exfalso; exact (n (eq_sym E))| right; exact HI].
Qed.
End WithCeiling3.
