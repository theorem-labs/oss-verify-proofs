(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/Spec/MI_Pres1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 10 of its 187 lines of code are new or changed and 413 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_Pres1 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4meta00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8aptr_eqbK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc<get_meta_recC35stdpp4base6lookupI35stdpp4gmap4gmap00C35stdpp9decidable;prod_eq_decI47Corelib7Numbers7BinNums1N00C45stdpp7numbers1N6eq_decI47Corelib7Numbers7BinNums1Z00C45stdpp7numbers1Z6eq_decC35stdpp9countable>prod_countableC35stdpp9countable;N_countableC35stdpp9countable;Z_countableC35stdpp4gmap;gmap_lookupC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc7s_metasC47Corelib4Init5Logic3iffC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Kit=aptr_eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or02K47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7and_indC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv4tbitK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_last_idxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv2MRC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic6or_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv6x_pendI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc;slot_start'K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc8upd_metaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Kit@lookup_metas_upd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma slot_key_inj X st BL (IS : inv_S X st BL) b1 m1 b2 m2 i1 i2 :
  hosts st b1 m1 -> hosts st b2 m2 -> 0 <= i1 <= m_last_idx (MR st m1) -> 0 <= i2 <= m_last_idx (MR st m2) ->
  slot_start' (MR st m1) i1 = slot_start' (MR st m2) i2 -> m1 = m2 /\ i1 = i2.
Proof.
  intros H1 H2 R1 R2 E.
  pose proof (is_total _ _ _ IS _ _ _ H1 R1) as T1. pose proof (is_total _ _ _ IS _ _ _ H2 R2) as T2.
  rewrite E in T1. rewrite T1 in T2. inversion T2. auto.
Qed.


Lemma one5_E_irrel (A B C D E E' : Prop) : one5 A B C D E -> ~ E -> ~ E' -> one5 A B C D E'.
Proof.
  unfold one5. intros (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10) NE NE'.
  split; [destruct H0 as [a|[b|[c|[d|e]]]]; [left; exact a| right; left; exact b| right; right; left; exact c| right; right; right; left; exact d| exfalso; exact (NE e)]|].
  repeat split; try assumption; intros [? ?]; apply NE'; assumption.
Qed.

Section MASK.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g b : aptr) (ai : Z) (A' F' : Z) (pend' : option aptr).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! b = Some (mkGhdr (Some g) ai).

Let X' := mkX (x_idle X) (x_zomb X) pend' (x_orph X) (x_fresh X).
Let f := fun r : meta => m_set_avail A' (m_set_freed F' r).
Let st' := upd_meta g f st.
Local Notation R := (MR st).
Local Notation R' := (MR st').

Hypothesis C_masks : 0 <= A' /\ 0 <= F'
  /\ (forall i, 0 <= i -> tbit A' i = true -> i <= ai)
  /\ (forall i, 0 <= i -> tbit F' i = true -> i <= m_last_idx (R g))
  /\ (forall i, 0 <= i -> tbit A' i = true -> tbit F' i = true -> False)
  /\ (forall i, ai < i <= m_last_idx (R g) -> tbit F' i = true).
Hypothesis C_part : forall i, 0 <= i <= m_last_idx (R g) ->
  let s := slot_start' (R g) i in
  one5 (tbit A' i = true) (tbit F' i = true) (In s (map bslot BL)) (s_groups st !! s <> None) (pend' = Some s).

Hypothesis C_pend : pend' = x_pend X \/
  ((forall s, x_pend X = Some s -> exists i, 0 <= i <= m_last_idx (R g) /\ s = slot_start' (R g) i)
   /\ (forall s, pend' = Some s -> exists i, 0 <= i <= m_last_idx (R g) /\ s = slot_start' (R g) i)).
Hypothesis C_rest : x_fresh X <> Some g -> forall sc, In g (LS (LActive sc)) -> Some g <> head_of (LS (LActive sc)) -> A' = 0 /\ F' <> 0.
Hypothesis C_unlisted : x_fresh X <> Some g -> m_sizeclass (R g) < 48 -> ~ in_list LS g -> A' = 0 /\ F' = 0.
Hypothesis C_under : x_fresh X <> Some g -> m_sizeclass (R g) < 48 -> get_stride (R g) < UNIT * size_class (m_sizeclass (R g)) -> A' = 0 /\ F' = 0.

Lemma R'_eq x : R' x = if aptr_eqb x g then f (R g) else R x.
Proof. unfold st', MR. apply get_meta_rec_upd. Qed.
Lemma R'_other x : x <> g -> R' x = R x.
Proof. intros NE. rewrite R'_eq, aptr_eqb_neq by exact NE. reflexivity. Qed.
Lemma R'_g : R' g = f (R g).
Proof. rewrite R'_eq, aptr_eqb_refl. reflexivity. Qed.

Lemma fR_mem : m_mem (f (R g)) = m_mem (R g). Proof. reflexivity. Qed.
Lemma fR_prev : m_prev (f (R g)) = m_prev (R g). Proof. reflexivity. Qed.
Lemma fR_next : m_next (f (R g)) = m_next (R g). Proof. reflexivity. Qed.
Lemma fR_last : m_last_idx (f (R g)) = m_last_idx (R g). Proof. reflexivity. Qed.
Lemma fR_freeable : m_freeable (f (R g)) = m_freeable (R g). Proof. reflexivity. Qed.
Lemma fR_sc : m_sizeclass (f (R g)) = m_sizeclass (R g). Proof. reflexivity. Qed.
Lemma fR_maplen : m_maplen (f (R g)) = m_maplen (R g). Proof. reflexivity. Qed.
Lemma fR_avail : m_avail (f (R g)) = A'. Proof. reflexivity. Qed.
Lemma fR_freed : m_freed (f (R g)) = F'. Proof. reflexivity. Qed.
Lemma fR_stride : get_stride (f (R g)) = get_stride (R g). Proof. reflexivity. Qed.
Lemma fR_gbase : gbase (f (R g)) = gbase (R g). Proof. reflexivity. Qed.
Lemma fR_sstart i : sstart (f (R g)) i = sstart (R g) i. Proof. reflexivity. Qed.
Lemma fR_slot_start' i : slot_start' (f (R g)) i = slot_start' (R g) i. Proof. reflexivity. Qed.
Lemma fR_gend : gend (f (R g)) = gend (R g). Proof. reflexivity. Qed.
Lemma fR_cnt : cnt_of (f (R g)) = cnt_of (R g). Proof. reflexivity. Qed.


Lemma R'_mem x : m_mem (R' x) = m_mem (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_prev x : m_prev (R' x) = m_prev (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_next x : m_next (R' x) = m_next (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_last x : m_last_idx (R' x) = m_last_idx (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_freeable x : m_freeable (R' x) = m_freeable (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_sc x : m_sizeclass (R' x) = m_sizeclass (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_maplen x : m_maplen (R' x) = m_maplen (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_stride x : get_stride (R' x) = get_stride (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_gbase x : gbase (R' x) = gbase (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_sstart x i : sstart (R' x) i = sstart (R x) i. Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_slot_start' x i : slot_start' (R' x) i = slot_start' (R x) i. Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_gend x : gend (R' x) = gend (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_cnt x : cnt_of (R' x) = cnt_of (R x). Proof. rewrite R'_eq. destruct (aptr_eqb_spec x g) as [->|]; reflexivity. Qed.
Lemma R'_avail_other x : x <> g -> m_avail (R' x) = m_avail (R x). Proof. intros; rewrite R'_other; auto. Qed.
Lemma R'_freed_other x : x <> g -> m_freed (R' x) = m_freed (R x). Proof. intros; rewrite R'_other; auto. Qed.

Lemma st'_groups : s_groups st' = s_groups st. Proof. reflexivity. Qed.
Lemma st'_slots : s_slots st' = s_slots st. Proof. reflexivity. Qed.
Lemma st'_regions : s_regions st' = s_regions st. Proof. reflexivity. Qed.
Lemma st'_ctx : s_ctx st' = s_ctx st. Proof. reflexivity. Qed.
Lemma st'_areas : s_areas st' = s_areas st. Proof. reflexivity. Qed.
Lemma st'_shadow : s_shadow st' = s_shadow st. Proof. reflexivity. Qed.
Lemma hosts' bb m : hosts st' bb m <-> hosts st bb m. Proof. apply hosts_ext. reflexivity. Qed.
Lemma live' m : live_group st' m <-> live_group st m. Proof. apply live_group_ext. reflexivity. Qed.
Lemma keys' x : s_metas st' !! x <> None <-> s_metas st !! x <> None \/ x = g.
Proof.
  ltac2:(KReplay.run1 (kr_t_MI_Pres1 ()) [] "p%1p%2p'2g0000S10g001FS11g001dS12g002FS13O1g003^S14Q12Q13O1g004>S15f0p,1gO2S16g005XS17Q13p,1fg006:p,2stp,1gO2O1O2S18g007XS19Q10Q13g007lQ10g008@g008^S1:g009<S1;g009US1<g00:3S1=O4S1>g00:LQ1:Q1;g00:mQ1<Q1=g00;KO6S1?Q13O4S1@g00;iQ10Q1>Q1?Q13O4S1Af0g00<BS1Bp,2stO1O6S1Cn0100000020000Q12Q13O1g00=[S1Dg00>4S1Eg00>MS1FQ12Q13O1f0g00>gS1GQ13O1O3O1g00?IS1HQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af1Q1Bp,2stO1O6Q1GQ13O1O3O1Q1FQ10f1p,1gO3O2O2i201opB0120g00?cf0p,1gO2g00ABS1IQ1FQ10f0p,1gO3S1JQ16O2Q15f1p,1gO2Q14Q1IQ1FQ10f2p,1gO3Q1DQ1EQ1FQ12Q13O1Q14Q12Q13O1f1Q18Q19Q10Q13Q1@Q1Af4Q1Bp,2stO1O6S1Kn0100000020000Q1GQ13O1O3O1Q1HQ1EQ1FQ12Q13O1Q1KQ1GQ13O1O3O1S1LQ1FQ10f4p,1gO3O2S1MO2f1Q1FQ10f3p,1gO3S1NQ11Q10p,1gQ10Q1DQ1EQ1FQ12Q13O1Q18Q1GQ13O1O3S1OO1S1PQ1HQ1EQ1FQ12Q13O1Q1CQ1GQ13O1O3O1Q1JO2S1QO2i211xpB0121g00AeS1RQ1PQ1HQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Ap,1gQ1Bp,2stO1O6Q1GQ13O1O3O1S1SQ1FQ10p,1gp,1gO3S1TO2S1UpB1000Q1UQ1PpB1000Q1Pg00B@Q1SQ1Tg00BZQ10p,1gO2O3i221HpB0122Q1UQ1Og00C4Q12Q13O1Q18Q12Q13O1Q12Q13p-0f0g00CPg00ClS1Vn10112000021000000i231epB0123g00DIQ1GQ13O1f0O6Q1Vg00DeQ1Vf0O2S1Wi242H0pB2124pB0122Q1Pei252_HpB0125O4f4f0O6pB0123f0O1Q1EQ1NO1g00EDS1Xg00EaS1Yg00F=S1Zp,2A'O2S1[g00F[S1\Q1YQ1Zp,2F'O2S1]Q1\Q1<Q1YQ1Zf0O2S1^Q1FQ14g00G6S1_p,2A'f1O2g00HLS1`O3S1aQ1Yf2p,2aiO2pB1000pB1000i261ipB1126S1bQ1\Q1<Q1^Q1FQ14Q1_p,2F'f1O2Q1`O3S1cQ1Yf2g00Hlg00JHp,2stp,1gO2S1dO1S1eO2pB1000pB1000pB1126S1fQ1\Q1<Q1^Q1aQ1FQ14Q1_p,2F'f2O2Q1`O3Q1VpB1000pB1000pB1000pB1126S1gQ1<Q1\g00K\p,2aif0O2Q1Yf0Q1eO2S1hO2Q1cpB1000pB1126S1iO2S1jO2S1kO2S1lO2S1mQ1DQ1LQ1MO2Q1[Q1mQ1XQ1]Q1lQ1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af6Q1Bp,2stO1O6Q1GQ13O1O3O1S1nQ1HQ1nQ1FQ10f6p,1gO3O2O2Q1]Q1lQ1XQ1bQ1kQ1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af8Q1Bp,2stO1O6Q1GQ13O1O3O1S1oQ1HQ1oQ1FQ10f8p,1gO3O2O2Q1bQ1kQ1XQ1fQ1jQ1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af:Q1Bp,2stO1O6Q1GQ13O1O3O1S1pQ1HQ1pQ1FQ10f:p,1gO3O2O2Q1fQ1jQ1XQ1gQ1iQ1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af<Q1Bp,2stO1O6Q1GQ13O1O3O1S1qQ1HQ1qQ1FQ10f<p,1gO3O2O2Q1gQ1ig00L8S1rQ1FQ12Q10O1p,5pend'g00LTS1sp,1XO1O3S1tQ1\Q10Q1FQ12Q10O1Q1sp,1XO1Q17Q10f0O2S1uO3g00MlQ1<Q1<Q1\Q1\Q1^Q1hO2Q1FQ10f2g00NFQ1df0O2O3O2pB0126O2S1vpB1000i271spB1127S1wQ10Q1FQ12Q10O1p,5pend'Q1uO3Q1vpB1000pB1127S1xO2S1yQ1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af>Q1Bp,2stO1O6Q1GQ13O1O3O1S1zQ1HQ1zQ1FQ10f>p,1gO3O2O2Q1tQ1RQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af?Q1Bp,2stO1O6Q1GQ13O1O3O1S1{Q1HQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af@Q1Bp,2stO1O6Q1GQ13O1O3S1|O1S1}Q1FQ10f@p,1gO3S1~O2pB1000Q1HQ1{Q1FQ10f?p,1gO3O2S20Q1}pB1000Q1{g00OcS21Q1}Q1~Q1|f1f0O1Q1VQ1Wi282H8pB2128i292H7pB0129Q1}eO3i2:2H6pB012:Q20Q1|Q1rQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1AfAQ1Bp,2stO1O6Q1GQ13O1O3O1S22Q1FQ10fAp,1gO3S23Q1VQ22f0f1O1Q1VQ1WpB212:pB0128Q23f>f0O1Q1VQ1WpB212:pB0128f1O6pB0129Q1}epB012:O4i2;2H4pB012;Q1yQ1XQ1wQ1xQ1DQ1{Q20O2Q1wQ1xQ1RQ22Q1HQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1AfBQ1Bp,2stO1O6Q1GQ13O1O3S24O1S25Q1FQ10fBp,1gO3S26O2pB1000Q1HQ22Q23O2S27Q25pB1000Q22Q21Q25Q26Q24f1f0O1Q1VQ1Wi2<2H9pB212<pB0128Q25eO3pB012;Q27Q24Q1rQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1AfCQ1Bp,2stO1O6Q1GQ13O1O3O1S28Q1FQ10fCp,1gO3S29Q1VQ28f0f1O1Q1VQ1WpB212;pB012<Q29f@f0O1Q1VQ1WpB212;pB012<f1O6pB0128Q25epB012;O4pB0129pB012:f0O5pB012;p,6C_pendO6i2=2H5pB012=i2>2H3pB012>f0O5pB012;i2?2H2pB012?f0O5pB012>pB0124f0O5pB012?i2@2H1pB012@f0O5pB0124pB0122p,7C_masksO5i2A2NEpB012Af0O1i2B1bi2C1ri2D1nn10212B12C0102111231112Di2E2b0pB212EpB212CQ19Q10Q13Q1@Q1Af0Q1Bg00P=p,1gp,1fp,2stO3O1O6g00QWp,2stp,1gp,1ff0O4O6Q1DQ1EQ1FQ12Q13O1Q19Q10Q13Q1@Q1Af0Q1Bp,3st'O1O6Q1GQ13O1O3O1Q1QO2epB0121o").
Qed.

Lemma g_hosts : hosts st b g. Proof. exists ai. exact Hg. Qed.

Theorem INVL_mask_change : INVL X' st' L BL LS.
Proof.
  destruct INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof IM as IM0. pose proof IG as IG0. pose proof IS as IS0.
  assert (Gpres : s_metas st !! g <> None).
  { exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)). }
  assert (HD : forall m, live_group st m -> m <> g -> True) by auto.
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  -  destruct IR; constructor; rewrite ?st'_regions, ?st'_ctx, ?st'_groups; try assumption.
  -  destruct IA; constructor; rewrite ?st'_regions, ?st'_ctx, ?st'_areas; try assumption.
    + intros m mr Hm. assert (K : s_metas st' !! m <> None) by congruence. apply keys' in K.
      destruct K as [K| ->].
      * destruct (s_metas st !! m) as [mr0|] eqn:E; [| congruence]. exact (ia_metas m mr0 E).
      * destruct (s_metas st !! g) as [mr0|] eqn:E; [| congruence]. exact (ia_metas g mr0 E).
    + destruct ia_avail as [A1 A2]. split; [exact A1|]. intros Hc. destruct (A2 Hc) as (a & ? & ? & Hk). exists a. split; [assumption|]. split; [assumption|].
      intros k Hk2. destruct (s_metas st' !! mslot a k) eqn:E; [| reflexivity]. exfalso.
      assert (K : s_metas st' !! mslot a k <> None) by congruence. apply keys' in K. destruct K as [K|K].
      * apply K. apply Hk. exact Hk2.
      * apply Gpres. rewrite <- K. apply Hk. exact Hk2.
    + intros sc Hsc. unfold usage, ctx. rewrite st'_ctx. fold (ctx st). fold (usage st sc). rewrite (ia_usage sc Hsc).
      unfold gcnt. rewrite st'_groups. f_equal. apply map_ext. intros [bb h]. cbn. destruct (g_meta h); [| reflexivity].
      rewrite R'_sc, R'_cnt. reflexivity.
  -  destruct IM as [M1 M2 M3 M4 M5]; constructor.
    + intros m Hm. rewrite R'_mem in Hm. rewrite R'_eq. destruct (aptr_eqb_spec m g) as [->|NE].
      * exfalso. pose proof (hosts_mem _ _ _ IM0 _ _ g_hosts). congruence.
      * apply M1. exact Hm.
    + intros m bb Hm. rewrite R'_mem in Hm. setoid_rewrite hosts'. apply M2. exact Hm.
    + intros bb h Hb. rewrite st'_groups in Hb. destruct (M3 bb h Hb) as (m & ? & ? & ?). exists m. rewrite R'_mem, R'_last. auto.
    + intros m Hm. destruct (M4 m Hm) as [E NI]. split; [| exact NI].
      unfold st'. rewrite lookup_metas_upd. destruct (aptr_eqb_spec m g) as [->|NE]; [| exact E].
      exfalso. pose proof (hosts_mem _ _ _ IM0 _ _ g_hosts) as Hmem. unfold MR, get_meta_rec in Hmem. rewrite E in Hmem. cbn in Hmem. discriminate.
    + intros z Hz. destruct (M5 z Hz) as (? & ? & ? & bb & ? & ?). rewrite R'_next, R'_prev, R'_mem, st'_groups. repeat split; auto. exists bb. auto.
  -  destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor.
    + intros h. unfold st'. rewrite get_head_upd_meta. apply L1.
    + intros h. pose proof (L2 h) as D. destruct (LS h) as [|a l]; [exact I|]. cbn [dll] in D |- *.
      eapply linked_ext; [| | exact D]; intros; rewrite ?R'_next, ?R'_prev; reflexivity.
    + exact L3.
    + exact L4.
    + intros m. rewrite R'_next, R'_prev. apply L5.
    + intros m Hm. rewrite R'_eq. destruct (aptr_eqb_spec m g) as [->|NE]; [| apply L6; exact Hm].
      exfalso. pose proof (L6 g Hm) as Z0. pose proof (hosts_mem _ _ _ IM0 _ _ g_hosts) as Hmem. rewrite Z0 in Hmem. cbn in Hmem. discriminate.
    + intros sc m Hm. rewrite live', R'_sc. apply L7. exact Hm.
    + exact L9.
  -  destruct IG as [G1 G2 G3 G4 G5]; constructor.
    + intros m bb aim Hm. rewrite st'_groups in Hm. pose proof (G1 m bb aim Hm) as GO.
      destruct (aptr_eqb_spec m g) as [->|NE].
      * 
        pose proof (hosts_inj _ _ _ IM0 _ _ _ (ex_intro _ aim Hm) g_hosts) as Ebb. subst bb.
        rewrite Hg in Hm. assert (aim = ai) by congruence. subst aim.
        destruct GO; constructor; rewrite ?R'_g, ?fR_last, ?fR_sc, ?fR_maplen, ?fR_freeable, ?fR_avail, ?fR_freed, ?fR_stride, ?fR_gend, ?st'_regions, ?st'_slots; try assumption.
        all: try (apply keys'; left; exact g_present).
        all: try exact C_masks.
        all: try (intros NF Hp; apply g_partial; [exact NF| exact Hp]).
        all: try (intros NF Hsc NI; apply C_unlisted; assumption).
        all: try (intros NF sc Hm Hh; apply (C_rest NF sc Hm Hh)).
        all: try (intros NF Hsc Hs; apply C_under; assumption).
        all: try (intros Hml; destruct (g_nest Hml) as (p & i & ? & ? & ? & ? & ?); exists p, i; rewrite R'_gbase, R'_sstart, R'_stride, R'_sc; auto 10; fail).
        all: match goal with |- ?g => idtac "REMAINS-G" g end.
      * destruct GO; constructor; rewrite ?(R'_other m NE), ?st'_regions, ?st'_slots; try assumption.
        all: try (apply keys'; left; assumption).
        all: try (intros Hml; destruct (g_nest Hml) as (p & i & ? & ? & ? & ? & ?); exists p, i; rewrite R'_gbase, R'_sstart, R'_stride, R'_sc; auto 10; fail).
        all: match goal with |- ?g => idtac "REMAINS-O" g end.
    + intros bb aim H. rewrite st'_groups in H. eapply G2. exact H.
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2. rewrite st'_groups in H1, H2. rewrite !R'_last, !R'_sc. eapply G3; eassumption.
    + intros rid r Hr Hk Ho. destruct (G4 rid r Hr Hk Ho) as (m & Hm & Hml). exists m. rewrite hosts', R'_maplen. auto.
    + intros bb h H. rewrite st'_groups in H. rewrite st'_regions. eapply G5. exact H.
  -  destruct IS as [S1 S2 S3 S4 S5 S6]; constructor.
    + intros s m i H. rewrite st'_slots in H. destruct (S1 s m i H) as (? & ? & ?). rewrite live', R'_last, R'_slot_start'. auto.
    + intros bb m i Hb Hi. rewrite st'_slots, R'_slot_start'. apply (S2 bb); [apply hosts'; exact Hb| rewrite <- R'_last; exact Hi].
    + intros bb m aim i Hb Hi. rewrite st'_groups in Hb. rewrite R'_last in Hi. rewrite R'_slot_start', st'_groups.
      rewrite R'_eq. destruct (aptr_eqb_spec m g) as [->|NE].
      * rewrite fR_avail, fR_freed. apply C_part. exact Hi.
      * 
        pose proof (S3 bb m aim i Hb Hi) as P. cbn zeta in P |- *.
        destruct C_pend as [EP|[C_pend_old C_pend_new]]; [unfold X'; cbn [x_pend]; rewrite EP; exact P|].
        assert (NP1 : forall s, x_pend X = Some s -> s <> slot_start' (R m) i).
        { intros s Hs ->. destruct (C_pend_old _ Hs) as (j & Hj & E).
          destruct (slot_key_inj _ _ _ IS0 _ _ _ _ _ _ (ex_intro _ aim Hb) g_hosts Hi Hj E) as [Em _]. exact (NE Em). }
        assert (NP2 : forall s, pend' = Some s -> s <> slot_start' (R m) i).
        { intros s Hs ->. destruct (C_pend_new _ Hs) as (j & Hj & E).
          destruct (slot_key_inj _ _ _ IS0 _ _ _ _ _ _ (ex_intro _ aim Hb) g_hosts Hi Hj E) as [Em _]. exact (NE Em). }
        assert (O1 : ~ (x_pend X = Some (slot_start' (R m) i))) by (intros E; exact (NP1 _ E eq_refl)).
        assert (O2 : ~ (pend' = Some (slot_start' (R m) i))) by (intros E; exact (NP2 _ E eq_refl)).
        exact (one5_E_irrel _ _ _ _ _ _ P O1 O2).
    + intros s Hs. rewrite st'_slots. destruct C_pend as [EP|[_ C_pend_new]].
      * apply S4. rewrite <- EP. unfold X' in Hs. exact Hs.
      * destruct (C_pend_new _ Hs) as (j & Hj & ->). rewrite (S2 b g j g_hosts Hj). discriminate.
    + exact S5.
    + intros k Hk. destruct (S6 k Hk) as (m & i & ? & ?). exists m, i. rewrite st'_slots, R'_stride. auto.
  -  apply (inv_SH_view st st'); try reflexivity; try assumption.
    + apply R'_gbase. + apply R'_stride. + apply R'_last. + apply R'_maplen.
Qed.
End MASK.
