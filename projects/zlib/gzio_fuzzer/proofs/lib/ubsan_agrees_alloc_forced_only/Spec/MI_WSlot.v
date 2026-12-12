(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WSlot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc KInv MI_Tree MI_Inv MI_Kit MI_Arith MI_Geom MI_List MI_Ext MI_Shadow
  MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_Read MI_WFree2 MI_Ledger MI_WAMeta MI_WAMeta2 MI_WTry MI_WTry2 MI_WGroup MI_WCreate MI_Cnt MI_TF2 MI_WCreate2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WSlot () := KReplay.lz_vm "#$-BK47Corelib4Init5Logic2ex01I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$5lhead00I!tC19Datatypes4list00C!tIu4aptrI!uc73an!ta5!u~'q!t[x1M!s{v5queueK!w||1!u&qI_Inv4INVL!s~o9MI_WFree25xpend!t&o8MI_WSlot4X_asK!{&;6option!vNuTF23TF2!|'woptr!s~v6active!|j,7Numbers7BinNums1Z00C!}K8notI35stdpp4gma!s'%00C!s:&9decidable;prod_eq_dec!t7>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD,!#6^u4ghdr!#4`w8s_groups!y<ws_tick!v-v6shadow!v0{!t+%!t&v:m_last_idx!#6su2MR!u&v;m_sizeclas!y;w:get_stride!v1v6sstart!zAwregion!zAx9s_!t+%s!{Fzecret!#<1rPres4;queue_fram!x>p7MI_List8!t-%st!zIws_next_rid!#7jvarea!yEx7s_areas!#HL<prod!tI{slot!~wxs_reserve!wTp!zh+=ctx_but_heads!v<x5s_ctxC:!u4qWSlot6FINISH8fin_INV4K!#6:uextras01K!#O<@1!#GXC2!#D978eq_ind_r!#Qa9q!#H8p!vY+9geo_facts!w`~H7fin_geo!#:svcnt_of!#8jvm_maplenK!#SW;1!vS~H<fin_!#80$eq!#:>w@INVL_clear_freshI!z{C0!x0v7x!tK%!#Jg&4base6lookupC!#M4-;gmap_!s?%!#UXu!#Jv$1!}U86!}U%!#=[rGeom9hosts_inj!tH85proj!#]=q!w=$5inv_M00!t%{L!t%}G!t%}S!t%x6!t%$H!#U]9!xQ$2!uH{A!vK}R00!#5W~9fin_!|+$!vU87f_equalC56Stdlib6ZArith6BinInt1Z2ltC4!sB&5Lists4List2I!#7x,!#ZJ52!sD=8positive!sKI1!sKG3!#6Qvin_li!#J6w7m_avail!va@1!tGyfreed!vMwhead_of!y`<3mul!uIv4UNIT!#JLwize_!#WKs!}V,geo_of!#O~vmeta00K!#N{@!yuw5m_memK!uI{!u%w9mask_upto!zw=sub!#KxA2!#K88or!#F\~!#J1%LS4!#8%79False!#BPr!#5s'l_disj!#uc75!tH$!#:v~!uq&MR4!#:W=e!tN~!tN'!#9osTF28TF2_kept!#3~w=geom!t,$_geo!x-26Specif7sumbool!#pT+!#Jn$decide!s:0:!s:%_rel!#IOrList<lhea!#qk&!~]v8ge!#ZN$!#Bb~!#Bb$ead3!vAw:!#R=$!u;$!v?vupd_meta!t&v;m_set!#AA$!|VsKitA!xJ'_!u:'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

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

Lemma geo_facts r r' : geo_of r' = geo_of r ->
  (forall i, sstart r' i = sstart r i) /\ cnt_of r' = cnt_of r /\ m_maplen r' = m_maplen r /\ get_stride r' = get_stride r.
Proof.
  unfold geo_of. intros H. injection H. intros E1 E2 E3 E4.
  assert (ES : get_stride r' = get_stride r) by (unfold get_stride; rewrite E2, E3, E1; reflexivity).
  unfold sstart, cnt_of, gbase. rewrite ES, E4, E3, E2. auto.
Qed.

Lemma geom_kept_geo st st' :
  (forall b h, s_groups st !! b = Some h -> s_groups st' !! b = Some h) ->
  (forall x, geo_of (MR st' x) = geo_of (MR st x)) ->
  geom_kept st st'.
Proof.
  intros HG HM b m Hm. pose proof Hm as [ai Hb]. split; [exists ai; apply HG; exact Hb|].
  destruct (geo_facts _ _ (HM m)) as (A & B & C & _). auto.
Qed.

Lemma INVL_idle_sub X idle' st L BL LS :
  (forall x, In x idle' -> In x (x_idle X)) -> INVL X st L BL LS -> INVL (xidle X idle') st L BL LS.
Proof.
  intros SUB (IR & IA & IM & IL & IG & IS & ISH).
  split; [exact (inv_R_X X (xidle X idle') st L eq_refl IR)|]. split; [exact IA|].
  split.
  { destruct IM as [Q1 Q2 Q3 Q4 Q5]; constructor; cbn; auto. }
  split; [exact IL|]. split; [exact (inv_G_X X (xidle X idle') st LS eq_refl eq_refl IG)|]. split; [exact (inv_S_X X (xidle X idle') st BL eq_refl IS)| exact ISH].
Qed.

Section FREE_IDLE.
Variables (idle : list aptr) (m : aptr) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL (X_as (m :: idle)) st L BL LS.
Hypothesis NIm : ~ In m idle.
Let st' := fm_st st m.
Let LS' := fupd LS LFree (LS LFree ++ [m]).

Let IM := proj1 (proj2 (proj2 INV)).
Lemma fi_metas : s_metas st !! m = Some meta0.
Proof. exact (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). Qed.
Lemma fi_put : put_meta m meta0 st = st.
Proof. unfold put_meta. apply set_metas_id. apply insert_id. exact fi_metas. Qed.

Lemma free_idle_ok :
  INVL (X_as idle) st' L BL LS'
  /\ s_shadow st' = s_shadow st /\ s_tick st' = s_tick st /\ s_groups st' = s_groups st /\ s_slots st' = s_slots st
  /\ s_regions st' = s_regions st /\ s_next_rid st' = s_next_rid st
  /\ (forall sc, active st' sc = active st sc) /\ (forall sc, usage st' sc = usage st sc)
  /\ c_mmap_counter (s_ctx st') = c_mmap_counter (s_ctx st)
  /\ c_bounces (s_ctx st') = c_bounces (s_ctx st) /\ c_seq (s_ctx st') = c_seq (s_ctx st).
Proof.
  pose proof (INVL_idle_sub (X_as (m :: idle)) idle st L BL LS ltac:(intros x Hx; right; exact Hx) INV) as INV1.
  assert (MRm : MR st m = meta0) by (unfold MR, get_meta_rec; rewrite fi_metas; reflexivity).
  unfold st', fm_st. rewrite fi_put.
  pose proof (INVL_queue (xidle (X_as (m :: idle)) idle) st L BL LS m LFree INV1 ltac:(rewrite MRm; reflexivity)
                ltac:(rewrite fi_metas; discriminate) ltac:(cbn; rewrite MRm; split; [reflexivity| tauto])) as INV2.
  destruct (queue_frame LFree m st) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & FC).
  split; [exact INV2|]. split; [exact F2|]. split; [exact F7|]. split; [exact F5|]. split; [exact F6|]. split; [exact F1|]. split; [exact F3|].
  split; [intros sc; change (active ?s sc) with (get_head s (LActive sc)); rewrite queue_head; destruct (decide (LActive sc = LFree)); [discriminate| reflexivity]|].
  split; [intros sc; unfold usage, ctx; rewrite (cb_usage _ _ FC); reflexivity|].
  split; [exact (cb_mc _ _ FC)|]. split; [exact (cb_bounces _ _ FC)| exact (cb_seq _ _ FC)].
Qed.
End FREE_IDLE.

Section FINISH.
Variables (T : Type) (idle : list aptr) (st2 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m b : aptr) (ai last sc ml : Z) (k : mstate -> M T) (bail : M T).
Let X2 := mkX idle [] None None (Some m).
Hypothesis INV : INVL X2 st2 L BL LS.
Hypothesis Hb : s_groups st2 !! b = Some (mkGhdr (Some m) ai).
Hypothesis Em : MR st2 m = mkMeta None None (Some b) (mask_upto ai) (mask_upto last - mask_upto ai) last 1 sc ml.
Hypothesis Hai : 0 <= ai <= last.
Hypothesis Hl : last <= 31.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis HA : active st2 sc = None.
Hypothesis UND : get_stride (MR st2 m) < UNIT * size_class sc -> ai = 0 /\ last = 0.
Hypothesis TF : TF2 st2.

Let st3 := upd_meta m (fun r => m_set_avail (m_avail r - 1) r) st2.
Let st4 := queue_st (LActive sc) m st3.
Let LS4 := fupd LS (LActive sc) (LS (LActive sc) ++ [m]).
Let s0 : aptr := (fst b, sstart (MR st2 m) 0).

Lemma fin_hosts : hosts st2 b m. Proof. exists ai. exact Hb. Qed.
Lemma fin_empty : LS (LActive sc) = [].
Proof.
  pose proof (il_head _ _ (proj1 (proj2 (proj2 (proj2 INV)))) (LActive sc)) as HH. cbn in HH. rewrite HA in HH.
  destruct (LS (LActive sc)); [reflexivity| discriminate].
Qed.

Lemma mask_upto_pred a : 0 <= a -> mask_upto a - 1 = Z.ldiff (mask_upto a) 1.
Proof.
  intros Ha. apply Z.sub_nocarry_ldiff. apply Z.bits_inj'. intros i Hi. rewrite Z.ldiff_spec, Z.bits_0, testbit_mask_upto by lia.
  destruct (Z.eq_dec i 0) as [->|NZ].
  - cbn. replace (0 <=? a) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (Z.testbit 1 i) with false; [reflexivity|]. symmetry. change 1 with (2 ^ 0). rewrite Z.pow2_bits_eqb by lia. apply Z.eqb_neq. lia.
Qed.

Lemma testbit_avail' i : 0 <= i -> Z.testbit (mask_upto ai - 1) i = ((1 <=? i) && (i <=? ai)).
Proof.
  intros Hi. rewrite mask_upto_pred by lia. rewrite Z.ldiff_spec, testbit_mask_upto by lia.
  change 1 with (2 ^ 0) at 1. rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.leb_spec i ai); destruct (Z.leb_spec 1 i); destruct (Z.eqb_spec 0 i); cbn; try reflexivity; lia.
Qed.

Lemma st3_eq : st3 = upd_meta m (fun r => m_set_avail (mask_upto ai - 1) (m_set_freed (mask_upto last - mask_upto ai) r)) st2.
Proof.
  unfold st3, upd_meta. f_equal. fold (MR st2 m). rewrite Em. reflexivity.
Qed.

Lemma fin_INV3 : INVL (mkX idle [] (Some s0) None (Some m)) st3 L BL LS.
Proof.
  rewrite st3_eq.
  pose proof (created_masks ai last Hai Hl) as CM. cbn zeta in CM. destruct CM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & _).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  assert (Elast : m_last_idx (MR st2 m) = last) by (rewrite Em; reflexivity).
  apply (INVL_mask_change X2 st2 L BL LS m b ai (mask_upto ai - 1) (mask_upto last - mask_upto ai) (Some s0) INV Hb).
  - rewrite Elast. unfold tbit. split; [unfold mask_upto; assert (P2 : 2 ^ 1 <= 2 ^ (ai + 1)) by (apply Z.pow_le_mono_r; lia); change (2 ^ 1) with 2 in P2; lia|].
    split; [exact M2|]. split; [intros i Hi Hb'; rewrite testbit_avail' in Hb' by lia; apply andb_true_iff in Hb' as [_ Hb']; apply Z.leb_le in Hb'; exact Hb'|].
    split; [exact M4|]. split; [| exact M6].
    intros i Hi Ha Hf. rewrite testbit_avail' in Ha by lia. apply andb_true_iff in Ha as [_ Ha]. apply Z.leb_le in Ha. exact (M5 i Hi (M7 i ltac:(lia)) Hf).
  - rewrite Elast. intros i Hi. cbn zeta. unfold tbit.
    pose proof (is_part _ _ _ IS _ _ _ i Hb ltac:(rewrite Elast; exact Hi)) as P5. cbn zeta in P5. rewrite Em in P5. cbn [m_avail m_freed x_pend X2] in P5.
    rewrite <- Em in P5.
    destruct P5 as (_ & _ & nAC & nAD & _ & nBC & nBD & _ & _ & _ & _).
    rewrite testbit_avail' by lia.
    destruct (Z.eq_dec i 0) as [->|NZ].
    + assert (A0 : Z.testbit (mask_upto ai) 0 = true) by (apply M7; lia).
      apply one5_iff_create; [apply one5_E| intros C; exact (nAC (conj A0 C))| intros D; exact (nAD (conj A0 D))].
      * cbn. discriminate.
      * intros F. exact (M5 0 ltac:(lia) A0 F).
      * unfold s0. rewrite (slot_start'_eq _ _ _ IM _ _ 0 fin_hosts). reflexivity.
    + destruct (Z.le_gt_cases i ai) as [Hle|Hgt].
      * assert (A : Z.testbit (mask_upto ai) i = true) by (apply M7; lia).
        apply one5_iff_create; [apply one5_A| intros C; exact (nAC (conj A C))| intros D; exact (nAD (conj A D))].
        -- replace (1 <=? i) with true by (symmetry; apply Z.leb_le; lia). replace (i <=? ai) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
        -- intros F. exact (M5 i ltac:(lia) A F).
        -- unfold s0. rewrite (slot_start'_eq _ _ _ IM _ _ i fin_hosts). intros E. injection E. intros E2.
           pose proof (sstart_lt _ _ _ IG _ _ 0 i fin_hosts ltac:(lia)). pose proof (stride_ge _ _ _ IG _ _ fin_hosts). unfold UNIT in *. lia.
      * assert (F : Z.testbit (mask_upto last - mask_upto ai) i = true) by (apply M6; lia).
        apply one5_iff_create; [apply one5_B| intros C; exact (nBC (conj F C))| intros D; exact (nBD (conj F D))].
        -- replace (i <=? ai) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r. discriminate.
        -- exact F.
        -- unfold s0. rewrite (slot_start'_eq _ _ _ IM _ _ i fin_hosts). intros E. injection E. intros E2.
           pose proof (sstart_lt _ _ _ IG _ _ 0 i fin_hosts ltac:(lia)). pose proof (stride_ge _ _ _ IG _ _ fin_hosts). unfold UNIT in *. lia.
  - right. split; [intros s Hs; discriminate|]. intros s Hs. inversion Hs. exists 0. rewrite Elast. split; [lia|].
    rewrite (slot_start'_eq _ _ _ IM _ _ 0 fin_hosts). reflexivity.
  - intros NF. exfalso. apply NF. reflexivity.
  - intros NF. exfalso. apply NF. reflexivity.
  - intros NF. exfalso. apply NF. reflexivity.
Qed.

Lemma fin_MR3 : MR st3 m = mkMeta None None (Some b) (mask_upto ai - 1) (mask_upto last - mask_upto ai) last 1 sc ml.
Proof. unfold st3, MR. rewrite get_meta_rec_upd_same. fold (MR st2 m). rewrite Em. reflexivity. Qed.
Lemma fin_MR3_other x : x <> m -> MR st3 x = MR st2 x.
Proof. intros NE. unfold st3, MR. apply get_meta_rec_upd_other. exact NE. Qed.

Lemma fin_queue_eq : queue (LActive sc) m st3 k bail = k st4.
Proof. apply queue_eq; fold (MR st3 m); rewrite fin_MR3; reflexivity. Qed.

Lemma fin_head3 : get_head st3 (LActive sc) = None.
Proof. unfold st3. rewrite get_head_upd_meta. cbn. exact HA. Qed.

Lemma fin_INV4 : INVL (mkX idle [] (Some s0) None (Some m)) st4 L BL LS4.
Proof.
  apply (INVL_queue (mkX idle [] (Some s0) None (Some m)) st3 L BL LS m (LActive sc) fin_INV3).
  - rewrite fin_MR3. reflexivity.
  - unfold st3. rewrite s_metas_upd_meta, lookup_insert_eq. discriminate.
  - cbn. split; [exact Hsc|]. split; [exists b; exists ai; exact Hb|]. split; [rewrite fin_MR3; reflexivity| reflexivity].
Qed.

Lemma fin_LS4 : LS4 (LActive sc) = [m].
Proof. unfold LS4. rewrite fupd_eq, fin_empty. reflexivity. Qed.

Lemma fin_MR4 : geo_of (MR st4 m) = geo_of (MR st3 m) /\ m_avail (MR st4 m) = m_avail (MR st3 m) /\ m_freed (MR st4 m) = m_freed (MR st3 m).
Proof.
  pose proof (queue_data (LActive sc) m st3 m) as D. apply data_of_eq in D. destruct D as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  unfold geo_of. fold st4 in D1, D2, D3, D4, D5, D6, D7. rewrite D1, D4, D7, D6, D2, D3. auto.
Qed.

Lemma fin_geo x : geo_of (MR st4 x) = geo_of (MR st2 x).
Proof.
  pose proof (queue_data (LActive sc) m st3 x) as D. apply data_of_eq in D. destruct D as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  fold st4 in D1, D2, D3, D4, D5, D6, D7. unfold geo_of. rewrite D1, D4, D6, D7.
  destruct (aptr_eq_dec x m) as [->|NE].
  - rewrite fin_MR3, Em. reflexivity.
  - rewrite (fin_MR3_other x NE). reflexivity.
Qed.

Theorem slot_finish_ok :
  exists LS',
    queue (LActive sc) m st3 k bail = k st4
    /\ INVL (xpend (X_as idle) (Some s0)) st4 L BL LS'
    /\ TF2 st4
    /\ active st4 sc = Some m /\ (forall sc', sc' <> sc -> active st4 sc' = active st2 sc')
    /\ s_groups st4 = s_groups st2 /\ s_tick st4 = s_tick st2 /\ s_shadow st4 = s_shadow st2
    /\ m_last_idx (MR st4 m) = last /\ m_sizeclass (MR st4 m) = sc /\ get_stride (MR st4 m) = get_stride (MR st2 m)
    /\ (forall i, sstart (MR st4 m) i = sstart (MR st2 m) i) /\ s_regions st4 = s_regions st2 /\ s_secret st4 = s_secret st2.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WSlot ()) [] "#$V:p%1p%2p%3p%4p'2g0000S10g000JS11g001eS12g002ES13O1pB1!sI$4Q14g003]S15g0048S16g004Rp,1TO1g005gp,1Tg007@S17p,2scO1p,1mp,3st3p,1kp,4bailO6!s3%3st4O1O3S18Q!s|$8[S19g00:3g00;Op,4idle!t+$<iS1:Q13p,2s0O2S1;O2S1<!sk%p,1Lp,2BLf0O5!sq%=KS1=!t1'Q15Q!t}$>bS1>g00@:S1?!sb'2scO2Q!t+&1mO2S1@O3S1A!sp%ATS1Bg00B2S1CQ16Q1Bf0!s\%3O1S1D!s:$>Q!sw'f1O2!s3'2f1O2O3!vc%i203sc'pB1120S1E!td+BKS1FQ13g00B_g00C=S1Gg00C[S1HQ!tK$D4S1IO4S1Jg00DMQ1GQ1Hg00DnS1KQ1BQ1Ig00ELO6S1Lg00EjS1MO4S1Ng00GDS1O!v&,!s1%2!w@%P!tT%Q!t?$H`S1Q!sO,Q!sO/R!sO'F!tK%Q1Kg00J:O4S1Sg00KVS1T!sb,T!sb/U!sb'Bg00M2S1Vg00NPS1W!x-+!w=$XO1S1Yp,4lastO3S1Z!s_/OfS1[Q!sK%\!wG&S1]!sI/QES1^!sI&_Q1^Q!t0&2!t0'`O1S1aO3S1b!s^$B!sa+RcS1cQ1Xf0O2Q1cQ1`f0O2O3i211i!wz$1S1d!u{8T=O4S1eg00UYS1f!u{,f!u{/g!t9+W6S1h!sL,h!sL/iO2S1jO2S1kO2S1lO2S!u0%nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2O2i223LS'pB0122p,3LS4g00XRQ!}E6O3!uA'eQ1fg00Z3!sM9S1u!uA,3!ts%v!sb'SQ1TQ!sG%T!sG/w!yl/[PS1x!sL&x!sL/y!vl-3Q1JQ!zy$\nO4g00^HS1z!s\&z!s\/{!s\'NQ1O!sG&O!sG/|!s}8_cS1}!s7$BO2!t0$`CS1~!sg&~!sg-20!u4+Q1Q!sG&Q!sG/1!z2+Q1h!sG&h!sG/2!sG'2Q1}!sM$BO2O1g00a^S23!sY%23!sY/4g00c<g00daS25!s@'Q25!sS$O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O!tM%vQ2>!s/$8!s+$9Q!#6,3!y:%O5S2?Q1tO2S2@O2S2Af0!sd-wQ2=Q!s:%!s1$15Q1yQ2<!s:&!s1$15Q1{Q2;!s:&!s1$15Q1|Q2:!s:&!s1$15Q20Q29!s:%!s1%15Q21Q28!s:&!s1$15Q22Q27!s:&!s1$15Q24Q26!s:&4Q26g00f:Q19g00g_!#8|%g00i;S2BQ13O1Q1;g00i[S2CQ1GO1Q1@O5S2D!u~:g00j=S2E!yr%!wJ+1N!z-%f0!#6;/i231g!|{$3g00j[S2F!s_-2O1O2Q!#6v+fBO6Q1Pg00k5Q1`Q1Xg00lTS2Gp,1mO1!}G&!#3h'Bg00n8S2HQ1XO1Q2HQ1`!y@%I!sI/oRS2J!#5H$2KQ2J!sL+LQ1bO2S2MO2S2N!y%&dQ2N!wV&!s1$15Q2IQ2M!vr&!s1$15Q!sc$!s:&LQ1bg010nS2OQ18Q2@g011IQ2OQ!yL$g0132Q!vq:p,1mf>Q2Fg014XS2P!w\$g015:Q2D!v@%3!#7+%2PQ1M!sC$6US2Q!s?$MQ1Ng016i!~$+Q1MO4S2Rf1!vz-O6Q1:Q1Mg017BS2SQ1@f0O2O2S2TO3g018\S2U!wc-4!xD+!tD&Q!t?-Q2Rf3f0O6S2V!s~%Q!sy%2O2!#=d$0123!x{0f@O6!st>2!y'/6!sz01!sz%g0198p,2X2!sN%p,2LSg01:VS2Wg01;1S2X!sF3O3S2YQ15g01<LS2Z!sA/2!s>%=gS2[!s^5!sC%?BS2\!sC1BL!tZ$@]S2]!s;/!uq%2S2^g01B9S2_g01BTS2`!uN'!yN$YQ2^O2S2aQ!sG$CoS2b!t/01L!{N%!s^-2aO2p,3INVO3O3O3p,1bf3p,1mg01EJQ10!#6?$!v~>4!v~12TO3i242ai!wq$4f2f0O4O9!|C$!t-&O3Q2U!s4&!sr$!t'<!~S06S2c!x-04!v5%d!#<>+3f1p,1bO!sz$1Bf5p,2aiO3O2i253Hb!#D/$5i262b!#=B$!yQ>!tm%!tN0e!tN03!yV%Q2U!sh,e!s1+!s~,f0!s]05!u,%fO3i271o!tU$7!sJ1!u,%!sM$gp,2Hb!{I2gQ!ul%!s90!t?-1!t?07!sp%h!vF-p,1b!vH%S2i!vK&8!vK&S2jO2!#G]$f0!tE3f!tE5!t8-6!t8%k!{/$G0S2l!v,,B!s[,P!w&$Bf0!s-'f0i286g_metai29<g_active_idxn01123000120128129!tv$n101127000210!sG$i2:1e!vl$:!ty$hf0!vU%1B!sX$f7!y-'!s5%8O3!uV%!s7'9O3Q2EQ1Bf:!{Z$5Q!v:+;f0!y\%;1z!t1$;Q2O!sE,:f:O3Q2F!vx&O2!s2$Bf:O2O4!t'%0O6i2<2H1pB212<i2=2H0!sq$=f0O!s<%=i2>1H!s;$>!s;%012>n2002!ua%000101!yy92k!~=&!tc'7!x>+m!x>'!z&%Q2f!sX%F!wY,kO2!tS&>!s+$5!sQ$5f4f0f1O7!s@%!|u,3!|u02!|u+!sH,4!sH03!sH&!#5S$GMS2nf4Q1YO2g01GiS2o!#Oh%!#:Z$Q17Q1\O1!#<=$p!u3%!uS$nQ1\g01H@S2qg01H^S2rQ!s%'g01ICS2sg01IhS2t!sg$!s$&S2uO2S2vQ1Cg01JM!#;k+O2O1S2w!#=p,1KhS2x!#=p%yg01MCS2zO3S2{!sI+MaS2|!sI&}Q!sD%~O2S30!#Te%31!u,,1BQ!uX5f0!uW&32Q!#R<$2!#=:$Q1@g01O<S33!sS,!u;%34O1O3O1S35!v,${Q1CQ2~O1O2S36!xS'!#RP$?2scpB112?S37Q2v!v[$_g01PWS38g01Q4S39g01RLS3:!w6%2O2Q!u8'!s+%!~0$3;O2!|:&3f6!xH&2E!#7j9cQ2hO3Q2j!wx%f9!xW$Q!x6+3;!zN,1!z%'!#570e!{5%2m!}G%!yT$!#9~2eQ2TO3S3<!t5&1!t59125i2@3ai!#8?$@!sj3gO3Q!#D7&!uX$}!s%'>Q1BO2S3=!s-&!s6'?g01SjS3@!xm%3AQ3@!#D&&3BQ2Ug01UFS3CQ1`Q3!xH$!sZ$V`S3DQ!sm$Q3DQ!s~$Q3D!t7%g01W@S3E!sz&FQ1YO4Q2KO4Q1\O4S3GQ!sc=Q3Ef0O1Q1V!yk$4Q2J!s/&1[!s/%O3i2A1m!uy$Af0g01XYS3HQ2C!z1%!s-'!#Z%&bO2S3Ig01Z3S3J!}t%1g01[PS3KQ3J!#V#&1Q!sD+O2S3L!s>&Q2qQ2tO1p,2scp,2mlO9S3Mp,2EmO6S3N!v3%Q!uLCQ3M!uM$!s-$!uN$!s0'1[!s0&S3OO3S3PQ2lQ3?Q1>!s+$}!s{&1>f0!s4$=!s4&1!xI+!s4$f1i2B1pn200112B!#9]&712;!s:3B!s::!#9i%3GQ3Of0O6S3Q!y^$>Q3FQ3IO3S3R!tk'B!tk1B!tk0B!tk0Bf1f0!tfl1O6S3SQ1Z!tXK!tJ5!t6H2O6S3T!#5|$Q2K!xi%3S3U!tF=!t89!s|03O6S3VQ1]Q1]Q3UQ1ZQ3Rf3pB0!#:s$!s+2!#<?'>!s0Ai2C1G!s1$C!s+%Q1]!#3w'scQ!#>C%n!#4,%YO2S3W!#7p+Q34!#b>&!#41%0Q2uO2S3XQ!#8L-37Q3X!#6|$Q38Q39Q3:f1!#6l;O2!#?H+!t=/!#8Z'!#[p%O1S3YO3S3Z!tR/!u0%!tU%[!tU+S3\!tX'[!tX2!st'2S3]O2S3^!ta2S3_O2S3`O2!t\$EQ12!#PX&[m!v$'!#UJ%O3S3a!sG'!u0,f0O3i2D1l!uO$Dg01\M!#9C$!uN%1mO3!vu-!ss+!#B0'mO2O3Q3Yg01\gS3bO6S3ci2E2_!#Ad$E!vJ$\Q3`!uV$wg01^KS3dQ30f0Q10Q11Q11!vi3f0!#VI$F1h!sl$F!vz,Q3cO4O1O2i2G2NI!sE$G!t9-7Q3_!{2$2Q35Q3dQ36g01^j!#R@$!wp&2WQ!#P#%!s8&O2S3e!wm$[!#Td,!s@$!#CA$\!s=-2BLO3Q!#Oq%4!#Oq,S3fQ2_Q2X!sj4S3g!xT$eQ3fO2S3h!sN$!#OU$!#kQ%3gQ3hO2S3i!sB$b!#V</!#P-/4O1Q3iO2fM!#P&$O3Q17f2O1!#c20f!vJ$8!x=$1!sH4O3S3j!sB,3!#<Q%1f!sJ0g01`ES3k!z/%!#?O%!sW,!ss/l!sB,4!sB1Q2l!s?$B!x[&!#3a$f6n0112D!#JF&?!#G'%:Q17f5!sh/!#JL+f5!#iX%!s5&6!s5&!#JL&f!sY&3!#3213k!}o'!s=1!y:%jQ3ki2H1EpB112Hi2I2Hh!s2$Ii2J3Hin!s3$Ji2K3sc!tt%KQ3Z!#DJ3Q33Q3Y!#D6$!v++!zv'!vK0mQ2U!}D+3Y!s1+!sx6!{r%!#K9%Df1Q3aQ3bO6!tL9aO1S3nO3!#Je-!t2$n!#Je'!|B%!}U%!s2%Jf8f1f7f6f5O9f8f0O6!#Lz$!sD$!#Lt,!s6$!#Lo4D!#Lo+1!y]'0!xp0!yX'!u;%!#6$-!tu%!vH/O2S3o!#La/H!#6w%!t|&!wG'[Q3^g01`!#ns$!#@D$!#Cx$!#oF$!#4N%S3p!w;%q!#Jg'Q2yQ2xQ3pO1S3rO3S3s!s?'}Q2|!s?&tO3S3uO2S3v!#MV$3qQ3v!#4h$!s1%15Q3sQ3u!s:&!s1$!yy$Q3r!#:B%!zV%0!#KN$3wQ2~!#9<+!sP%t!sP/Q3r!sQ$Q3w!sN/3CQ!#DA53IQ!#Cy%2aiO1!#Ca&O2S3xQ!#CxAyQ3C!v--xf0O1!tH%!s8&|!s8+!tW&A!zr$BQ1_!sF$nf0Q3]!ts'f9Q1afGO6Q2nQ1a!s@$S3zp,3UND!#G$$!t:&!#=I$!v,%!#Ns%!tw+!s;$|!w3&{Q3|!v6-x!tl/3L!th&f0Q3{!vh&2z!sA$<!xz$!#IY$!vR9Jf1O1Q!#GT3!#>8$!vT>!#S+&bFS3}Q2zf2O2Q3}f!sZ'!#>u$z!xe,4!uI&~Q3|!#Mp&Q!#LT1dO3!u_1KQ3Jf6!x=/!up0!u+46!sI+!#N{0i2L3UND!s3$Li2M3Ha!#wY$Mi2N2Em!s2$Ni2O2Hb!s2$O!x9$4!to2!#\4,Q2z!#_?$S40!w'EQ2z!w+7!s=$!w,EQ!w$$!t@$S41!s4%!w,:!sN&3S42!w-/40Q3|!y1015Q!sq'!#j$$!u;P!yK%!u6'f1!u1:3}f2!sA$s!s%-!#X?,S43!u5+42Q3~!y/,!xq0!tH%!xr1S44!y<04!t`/!xq,!x^$P2Hl!s2$P!xW%!xi'Q!vb$!xY$Q!v0&41!v%R!s1&!tH'S45!wJ$!v-:Q2zQ!uk142!uk+2OQ!uK+!sm$O3S46!#`4$!xl&7Q47O4!sa$4Q46O2!#b&$L!s+$P!s+$N!s+$M!y7&f0f3f4p,2Hlf2O:!#:J$!s+$5!s`-M!s`-O!#aA%p,2Hbp,2Emp,!|>$!#4n$AO!#Ld$>f1f0O2n2001!#;:%2!s/&i2R1apB212Ri2S2HU!s2$S!#6a-Q3y!#6b2!s9,O2eQ3pg01bbO6Q2}f0O6Q2yf1O6i2T2EF!tO$Ti2U2EA!s2$U!t[=!uh-E!sL?212R!sL$S!sR%O4O4O4Q1\!#dC$V3Esc!sL$V!v\%f8!#bS&!vp,f7f0f4!s:'!t<21!v?/W2Eb!st$W!s+$5!wX-@!s+$6O9Q2OQ!$3i-sg01dF!#p7&3st4!~0$S!$&9,!s4$6Q1Sf0!$00/!sy$!#Kp$S!s?/2Q!$0a+f\O6S48!sz$G!$$^,!s4$6Q1Gf0!$1h/i2X1n!t#$X!t#$G!sD/2Q!$2F+fHO6S49g01eb!u40!#o,%!#6a,!#pg01!#ul5!$0B$Q!#|q/2O!#wS3!#w>%f!#w674!#w6$!s=$!#A~$Fi2Y2bb!s2$YQ2GO4p,2TFO6!wJ$AQ1r!t@$>g01gES4:Q3mQ1CQ3mO1S4;!s?&eS4<Q3mg01h9S4=!#IX&6Q11O1g01hQS4>!#G+76O2S4?!#Ew$!ss%j2S4@!wH%!#D</4A!#^;$f0O2S4BQ1@i2Z1x!#m~$Z!#J^&R00S4CQ4A!{Q-!z:%!s'$Q1>!te$>f0Q1@!v>&7Q4?Q!uP%4;O2!s1+!sP%!s5->f0Q!t'@@O3f0Q3!#dD$>!#`C+!tC&!u]+f0Q!u8$!u35!td/2F!s`$@O2Q4Ag01kN!x$&:f0O1Q4;Q3oQ3mQ3d!tx'A!tQ%1f0!#Rz$[3Heq!|u$[!zm%f0O1i2\1s!#Zq%\!tI':1012X!sQ$\Q4@Q1u!wC/g01m4S4D!#Pi0!wk44!#N`%>Q!x0&!#X\-2!tj$e!ym$EQ1qQ1BQ1D!vH&4:!yD%!#jh%!#M=/4EQ1CQ4EO1S4!v0$4<Q4EQ!y}3Q!yx$!sd2!yu$G!w{$!yj,f!}]$!y7E!sY&2!sY+!yF,GQ4:!tS$F!yF&j!{{$j!#OX%!yK%l!s:$lO1S4H!yS,!tV-4!{?%I!tY:!tN/3!tN%f0Q3l!#SP95!#SP3i2]1!#=z$]!#T?3!#SU,!$C-%3!y_-C!tK05!tv%JO3f!#Z3$2!yj-!zK&H!x8'!s^-!uV&K!vs0J!{F24KO2Q4@g01nS!#`D$Cg01ooQ3K!#KW'!#A5&f0O2i2^1r!sh$^S4L!#5\%!vm,g021N!#6j&1mQ4L!sA'!z\-IQ4KO3e!{z,!{u0112:11!{u5!#J8$Q!{m<!sF$!{j8!s`'!v:-!#b>$3ei2_2NE!tX$_!s+$0!|0$PQ1pf=!s1$RQ1oQ4!#;Z$UQ1nQ48!#ow+3BQ3NQ3PQ3QQ3RQ!#gi$3TQ3UQ!#eg3!sh$ZQ1mf1!s1$]Q1lf3!s1$bQ1kf:!s1$dQ1jfC!s1$gQ1i!xE$e!$@3,!s4$6Q1ef0!$Bd/!#9a$!xC$e!s?/2Q!$C=+fjO6!#HZ%!$=k+!s4$6!#iY%h!sw2;!#D2%!s?-2Q!$Ch+fNO6!#@=$O4O4i2`2E!#W;$`i2a2E!#QM$ai2b2E!sv%bi2c2E4!s2$cf!#hVI!s+$!#hQ%!t<,!tB'd2S!sv%di2e2S!t6%e!#A9<!sF$>i2f2S!tn%f!sREg2S!uN%g!sR?!#EM$h2G4!s2$hi2i4INV!s4%ii2j2FC!sl$ji2k2F9!s2$k!tLEl2F8!s2$l!sREm2F!#D3$m!sREn2F!#:o$n!sR+1!sR;o2F!#DS$o!sREp2F!wX%p!sREq2F!wx%q!sREr2F!wx%r!sREs2F!wx%s!sR?212RO4o").
Qed.
End FINISH.
