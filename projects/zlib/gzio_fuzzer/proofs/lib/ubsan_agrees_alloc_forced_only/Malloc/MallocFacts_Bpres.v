(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/MallocFacts_Bpres.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep MallocTree MallocBlocks MallocKit_B MallocFacts_B MallocModel_B.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocFacts_Bpres () := KReplay.lz_vm "#$c<C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-I!t0i4Spec!t5&6mstate00I47Corelib4Init9Datatypes4list00!uTq<!s,%Blocks5block!tO,7Numbers7BinNums1Z00I!tMpA!s,%Facts_Bpres4KINV!u\s!t555ki_cx!t4~!t4$4kctx!x?25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!wM?1C!z@u5c_seq!t#v3ctx!u`>t!u`@2!sD=8positive!sKI3!uQv7bounces!t%v9unmap!wYz8c_secret!w^<3pow!tGv:record!uM{ste!vQo!~7<>KINV_xfer_recs!vd=eqb!zZG1!#8D<bool!#8d3!#3K$2eq00I35stdpp4gma!s'%!sT/!|`4N00C4!sX%7n!sB%1N6eq_decC!sq&9countable;N_!s2+!#;;vregion!#8=k!|N0s_!t+%!}Sw?sc_in_seq_range!#3avupd_ctx!w=v4mctx!w;xAset_!#4g'_map!yj'4base6insert!z?4Z!z?=Z!z?,!sD'8fin_maps:map_!sy&!{l/Bgmap_partial_alter!}X=sub!v#v;c_!#7f~7set!t%$!v|/5empty!v$0:!v$$!s>%!ux<addK!#3e:1!~Twshadow!z?x8s_!t+%!t&v4aptr!za+decid!za$prod_!{#;>!sD$!#6C~4area!vkx7s_areas!u'wghdr!xp{groups!#<A<prod!vO{slot!#9hv6s_tick!#Bqvs_reserved!xWv8brk!#R8%!u2v5c_brk!#;iwet!|cy<get_meta_rec!#4Tvoptr!z?wactiv!#@xv@c_free!v3%head!#:I;8eqb_sp!vVx5s_!#T[4!#3;+7reflect00K!vzv!#[C%1!~=ynext_rid!#5Hxmetas!#=ay!#QZ$!#<C%6option;from_!s2%C!wu;2id!#EP0lookup!#AS/;gmap_!s?&!u6u9c_!#Ut%K!#[H;1!{Q<>pow_pos_nonneg!#Of74True!#\4=:pow!sf9!vG,:comparison!sp>7!sL%eK!#<B;list01I4!sg&9micromega:ZM!s1';!s|%!v}$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?0<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!y-@CZ!sT$Checker_soundK!#X_@1!sxA=!sx0C!yb<4f!xM56Specif7sum!#Yr$C!}u8not!s?88eq_ind_r!yL<!#4v%00K!sHC1!#RQ3@!#4]$!#RT%_!#Oh,gmap9gmap_f!#S}-!s=,o!s=3!#P'$merge!sl7old!#6,5finmap!u0D2!u04<!u0&!#Q[/!uN;ne!vz86eq_symC5!sB'!#]m&6IntDef!#T}%!sa79False_!x]5!sE%5!sE$!#4CA2!~#F8!sJF7!}xE2!}1I!~jF!#imwc_usag!wk=in!#?Sj!t@&!#eY48ki!tS&!#D:u!t#o!u8=!t4$_ok!t7q=!t705hos!#QGw;m_sizeclas!#RNwm_next!y\~!y\+linksI!wJ~:c!t3&_t!#Vuxdequeue!#K`u5lhead!#K_w6m_prev!xPq9!s,%Rep9meta_sl!#==93iff!ys~!ys+head!ys~!ys%!t3$!ysz5m_mem!#4Q~5is_gm!wS~!wS$6ki_ho!u?~_B8c!t1$og!uB~!uB$9ki_gmeta!yp~_B8!t1$_ok!$0]r!t516go_mem!#nA9x!#4&k!vl<;sbl_!#6A%!$4M~pres>same_but!#8_$!$4W~!$4W$9!|k$_!#<9~!#<9%:sbl!#kA%!t9~!t9$>data_of_fie!$=Gs!#7n5!y7$ata!#=Rvm_avail!t%yfree!#a,v:m_last_idx!t+yfreeabl!#ISv8m_maplen!yM~!yM$=!#?h'_sblC:!t<~res<WithCeiling3;!#4}%_fmh!tG~!tG5>!tG'!#mD{8aptr_eq!$'<v8o!t&'!#Zx:tran!#fN8!#ec$!#:K~!#5Q$!uu'_spec'!tw87f_equa!z1~!z16A!xh'next_self!tM~!tM>prev!tM%!~=~!~=$!$=Z+sblK!t<p!#PN<1!#dGA2!umq;!s,%Kit_B<!z9+neq!uf~!uf$!#LA&1!{H,7Classes9MorphismsBsubrelation_proper!sU?:respectful!sM5>!sM+_Prop@and_iff_m!s=&!sX-Program6Basics4flip!sD=impl!tc?F!u:/!to?!sY,@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!s\?<PER!v;7!sO&?R!sj'!s6&Equivalence_PER!sXFiff_e!s\,!vc@reflexive!xu&_proxy!ul@!sY,!sc0!s\7!ti3=iff_R!s\'!ybD!w#$!s&+mpl!vV>!to,H!u=$!$?k&pp!s[,!#6V~!#6V2<!#7}-!tH~!tH>prev!vG,!#k{-proj1!sA=!#5bq!#\J+=!#5`'!}41!#<r-and_ind".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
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
Proof. ltac2:(KReplay.run1z (kr_t_MallocFacts_Bpres ()) [] "#${Qp%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001X!s4/3:S10g004VS11g0056!s=$6WS12Q12g0075S13f3f2f1O3g008\f4!s5$0O4g00:BS14f4!s\$;gS15Q15g00<BS16g00<^S17g00=<S18g00>US19f5O1O1S1:O2g00?lS1;Q1:g00@HS1<g00@fS1=Q!s%7g00AKS1>O1!s$,S1?!s/'@O2O2Q15Q1!s+%6Q!tL$B0S1Af6f0O2S1BO2Q1;Q1BQ!sU%i201ipB1120!s`5CKS1C!s`'D!s`&D!s`&!s[-!sU&DhS1EQ!uX,F!sX&Fg00FDQ1<!u<$!u4$S1G!s6$?O1S1HO2S1IO2!s$%Q13g00FaS1Jf3g00H?S1Kf6O1O2f5f4O3f!tC,Q18Q19f7!sy%L!t>&LQ!v%8Q1Af9!uB%M!sP&M!uB5!sV/C!sV'N!sV&N!ur9Q!um%8!tU%O!sS&OQ!uK/!tY4:!t%%P!sT&P!tYC!sV&Q!sV&Q!tY@9!tY%R!sS&R!tY+Q13Q1Jf7Q1Kf:!vr$9f8!vr%!tm1<!t=%S!sh&S!tmC=!sV%T!sV&T!tm@<!tm%U!sS&U!tm-!t#4>!t#%V!sR&V!t#@=!t#%W!sS&W!t#&!ul&;Q1Kf>!ul$=f<!ul5Cf@!t;%X!sf&X!t;@@!t;%Y!sS&Y!t;&g00I[!#3m%fAQ1Jf>Q1KfAO1O2S1Zf@f?f?g00KJS1[!{$&AO1O1Q!~]$KgS1\Q!s%6!|G&]O!~\0^O2S1_g00LLS1`Q1`g00LlS1ag00MFS1bg00MZS1cg00N8S1dg00NQS1eg00NoO4S1fg00PKS1gQ1`Q10g00QhS1hf@O1g00SKS1ig00TfS1jg00V@S1kg00WeS1l!v]$2Q1b!#6+$X9S1mg00XRS1nQ12O4S1og00Y0!sO'!s4$LS1p!s4$mQ!sM&O4S1qg00YlS1rfA!~y$]O1S1sO2Q18f0!tY$ZIS1tf0O1O7f0O2i211cpB0121!u0%f0Q1iQ!tt$[hS1u!sm$>O1Q!u#$]C!tM%]VS1v!tM22S1wf0!xX%0121S1xfCO2!su%Q1ug00]nS1y!tZ&!t#'O2f0!sY,zfCO2n010!s#$20000S1{O2Q1{!s<-100S1|O1Q1gfCO1!zC%hf?O!u;%`Q1aQ1fQ!wT'!uJ'Q1kQ!w6,oQ1qQ1rfBQ1sO2S1}!tg+!v>-!tf'~!sh$xfDO2S20O2Q20!t^22!z;$gfD!t^%g00^KS22!tV%!tt$2S23Q23i221bn0112201!uY%pB2122!u9F!tU%z!tU%4O2Q24!tU35!tU0Q!tA$!t<7!s:-101!tP'!tC+Z!sm%AO1O3eQ1_!td-bQ1cQ1dQ!{e$^eO4S26g00`AS27Q!w]$27!w]<26Q27Q!vK$27!tt,2!s?%!vF'8Q28!vAH!su&5!su2!sf;!uk;!sm%!uk$27!uk9g00a]S29g00c5!ux'2Q1mO4S2:g00cS!v6+!|$+O6S2;g00d4O4S2<g00eNS2=!vD&=!vD=<Q2=!vD&=!vD0<!s]'2S2>Q2>!vDI!su%5!su2!sf;!vD<!sm$!vD%=!y1:29Q2:Q!uk$fiO4S2?g00hCS2@!uk&@!uk=?Q2@!uk&@!uk0?!s]'2S2AQ2A!ukI!su%5!su2!sf;!uk<!sm$!uk%@!ukEi_S2BQ29Q12O2O4S2Cg00j?S2D!uv&D!uv=CQ2D!uv&D!uv0C!s]'2S2EQ2E!uvI!su%5!su2!sf;!uv<!sm$!uv%D!uv8cg00kZS2F!uX&F!#7:<cQ2F!uX&F!uX/!s?$!uX'GQ2G!#5vH!su%5!su2!sf;!#5H;!sm$!uX%F!uX81Q2B!#9,$O2O1S2Hg00m4S2I!uh&I!xB=HQ2I!uh&I!xB0H!s]'2S2JQ2J!xBI!su%5!su2!sf;!xB<!sm$!uh%I!uh6g00nRS2Kg!#9I$LQ19!u`$S2MO1Q!s6$!u1$1S2N!um9K!sL%!up$S2O!s\+D!s\%P!u}+KQ2NO2S2QQ2Q!uyI!t%+5O1S2RO1Q!su'!sj;!u}<!sq'1ZO1S2S!tt+AO1!v2229!v5$11IS2Tg012cS2U!sB$!us$AO1!#=6&`Q10f1Q20!#=20000S2VO2Q2V!#=H2Wf0O2Q2UfDf0O2S2XO3i231qpB112!v|4!tX$Q2TQ!tN'f1!#@l>C!#@l$2Y!#@l=2Z!#@l%EO2S2[O2S2\Q2[!tv3]!tv'E!tv%^O3!tq+29!x<$TQ2X!s}&3S2_Q2_!xBE!uG:!tc&z!tc%`O2S2aQ2`!tc3b!tc%!tZ0!tF;!xv8!tM0Jf?Q1KfB!}M%c!ug'Bf0O2!t0'!|8/2!y+%4CS2dg015[S2eQ!x?'e!x?'fO3i242sc!sg$4!|>4!zK%dQ2eQ!w''e!w''g!tE&!s\$2!w'$dQ2f!w'&4S2hQ2h!|GF!t2/!vR&!t%/!sm<!|J9!st/!vD&e!vD04!#6@0!v<$75S2iQ!#3I$i!#3I,j!#3I8dQ2iQ!#3A$i!#3A,k!#3A'dQ2jO2S2lQ2l!#3AH!sy%RO1Q!sm'!sb;!#39;!si%S!td+!#31&f=g018YQ18g019;S2m!sA%S2nQ1^O2g01:TS2oQ1a!x6$!s<$3Q1[!s1&2O2Q!#R$$2m!z>$1!s<$!|/$!s['!sC%C!sC'3Q15!#SU,8Q2m!|O%Q1hfBO1g01;7S2p!~w7}!sV/f1Q2pQ!#OR/Q1wQ2mfEO1!th%gfEO1Q27fE!s~$<SS2q!s2&>1S2r!sE%=!s,%@!s,%D!s,%F!sN&?LS2s!s9%I!t#$;!tD'y!uP&E!#To%!#O~%!tO+!tM1Q!tH%Q!tCEQ!t>2!#752tO1S2uO1Q1tQ2uO1O7Q2u!t=$Q2t!t>$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;Q2t!#4f/!y-$vO1S2w!#XF$2w!#_U8g01@hS2x!x'%g01ACS2yQ12O1!sD%A_S2z!xI+g01B3S2{Q1!#TH-S2|f0g01BLS2}!y;0CO!xh%!y642Y!y602!y6;F!y6,F!vO$!s,%q!s,%r!s,%=!s,%@!s,%D!s,%F!s,%s!s,%I!sp$;S2~!y&3F!y&1S30!tF+!tDl31!y0232O1S33!y0%33!y0$33!y0%32!tA$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;Q32!y0434O1O6O5S35!y4%35!#ao?!y5'Q!y0,Q!y'-Q2|f0!u?$!s~+6!s~&6!#`%<!z]$37!sO&7!#e],O2f1!#4?/D!#4?'S38!#4&%!#6s&!#4O8f0!z591rfD!#@>$39!sV&!z7:G!z7,G!wV$!s,%q!s,%r!s,%=!s,%@!s,%D!s,%F!s,%s!s,%I!sp$;S3:O1S3;!x`&;O1S3<O7Q3;!xc&:!t3$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;S3=Q3:!#@X0O1S3>O1S3?!w9&?!#kG9!x\H!~F-f1!w2<E!w2&@!w2AH!w2,H!u}$!s,%q!s,%r!s,%=!s,%@!s,%D!s,%F!s,%s!s,%I!sp$;S3AO1S3B!w2&B!|l%B!w/&A!t0$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;Q3A!w+5C!{l'!#qC%3D!|li!s~+E!s~&E!|l=!xY%!#r:%3F!|l10g01CiS3G!sY-!#;Z'1;!wg,!t+$S3H!y9]!{d$!u,&I!t\&I!u,0S3J!v0Y!z+139!u,,wO7!t@%K!t@&K!t@2L!#480!#8S%S3!#sx%3M!vN&S3NO2S3OO2S3Pg01DDQ1GQ1HO2S3Q!vH$7Q1GO2S3R!su'H!va&!#5#$pB1000S3S!s/'T!sN'!s\$Ug01DlS3Vg01EH!t&%f1O3pB0000i252HapB0125S3WQ3UQ3V!sf'!t'+!uJ$5S3Xf1Q22g01Elg01FR!t4'O2Q3ReO1S3YQ3Sg01G3S3Zg01GSS3[O1Q11Q3[O1g01H?S3\!w8$g01H]S3]!s3'I;S3^g01I_S3_!s;'JJS3`g01JiS3aQ3ag01KIS3bg01KiS3cQ!sQ&Q3`Q!sG$Q!sB$LMS3d!#?S$M8S3!#cR$7O2S3fg01M[S3gQ!s<&!#='+hO4g01NBS3iO7Q!t&9Q!s}$Q3hg01NbS3j!sm'@O2S3kO4Q3iO7O7g01OI!sg,bO2S3lg01Okf0f2Q22Q1`g01P]S3mO!#Z_$`g01Q=f0f!vm$mO3dg01Qi!u1%f1O3O4S3ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3Hf0i297__arith!s<$9i2:6__sat6!s6$:i2;!s6%5!s6$;!s<%S3oQ3GQ3JQ3Of:!s1$LQ3N!t_$mf0Q39O2S3pg01RHS3q!#<=$!s>%3S3rg01RhS3sQ3r!v~%tQ!sK+1Q3@O3S3uQ3sQ3uO1S3v!}RP2!#8X5F!#8X%w!}\6x!}+&x!}\&f0!tX&2Q3wO3S3yg01SAS3!t5%rfG!ss&!#E]$!#3<^1rfH!ss&|!th6}!th&}!#3F'0120Q3zg01S_S3~!{q'TAS4!#v=$!zq+41Q!sF&!tq@f0O5S42!t7%4!zk%O2i2<1o!t<$<S43Q3o!u]A41O5S44!sk&4!sk&e!uu2Q3{!#643{!ul0S45O6g01TcS46!sL$b!s+$mQ1nO3S47g01UE!s908Q!#J+,O3S49Q!#w_,O3S4:Q!#y?,O3S4;g01U\!s90<g01V3!s90=g01VK!s90>Q1mg01V!tc1?!s4$w!uB-O?O6f3f0O6i2=1e!vf$=f0O1!{8$yO1S4@Q3z!wf+!y<23Q1wO6S4AQ43!sM-g01W;S4B!sZ%43Q3QQ3TQ3WQ3XQ3YQ3SQ3ZQ!#6Q-Q!#6L%Q!#6G%Q3^!#4f8!#4}?fQ3gQ3f!#4m%!sSEjQ!#5B,Q3lQ3n!#4?$!#43$!#4&%!#;G+7!#:P+!}5&!#47$!#3o$!#3{-!zCB!v8%O5S4C!zH&C!zH'S4DQ4Ag01W]S4!yW$47Q48Q49Q4:Q4;Q4<Q4=Q!xP$Q!x@$f3O=O6!wa5!z`&X;S4F!snG!y0%f3!{N,a!vG${f3O3S4Gg01X]!#:+$Y9!~k'4Hf4f0O4!#46%4Q4HO3g01YXg01Z7S4If2f0O1O2i2>3Heq!v>$>i2?1H!z+$?Q3sQ4GO1eS4JOAO6i2@3NE'!sC$@f0O1i2A1si2B1nn200112A01021112=1112Bi2C1d!s}$C!#3|$f5O4O4O4Q15Q3HQ3PO2S4KeQ4Ke!w^$!#Lt0!#S{@2~O1S4LO1S4MQ1tQ4LO1O7Q4L!#GJ$2~!#GJ$!s-%q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;O1S4NO1S4!$61%4O!#K?d3=O1S4P!#E0%4!$6,%4Q!#H7g!s~,!$6X%4R!#H7<!uQ%!$6?%4S!#H7/eQ3GQ!#Gd$!#FcZwO6S4TO5S4!$6E%4U!#FJ04VQ3NO2S4WO2S4XQ!#>V'4W!#>V$!sG$Q12!#5G-!#4s,4DQ4TQ!}JJ0O=O6!zM84XO2S4YeQ4Y!zM14!#Gz%4M!xdb3;!w\'Z!sx&Z!x\e3<!sy%[!sy&[!xW>!|=$\!sO&\!xW1!#fL6i2D1E!vK$D!#9r'8O1!#Wf_!#W\2!#][&G!#][14]!#Wj'!#Whk4^O1S4_O1!|2$_O1S4`O7Q4_!#3;$4^!t3$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;S4aQ4^!#Sb34bO1S4c!wK&c!#3Od!#Wh?!#W^2!w4'H!#gm4H!w1'!#Wgg4dO1S4e!w1&e!#7C$e!w-&d!t0$!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;Q4d!w'5f!|x'g!w/&g!#6Vh!s~+h!s~&h!|}>!xX$i!sO&i!#Wg1Q!#Wb-30!sL%30!su&S4jQ!#6r]!}%44]Q1t!|u+S4k!#J>%4l!tm&l!#7:1m!#7:%nO2S4o!#DW512!#DZ2g01ZTQ12f1O2Q!#T#+[2S4p!#SO9[V!#D|Sg01\:!uR$>O2S4qg01\]!#S,&^O2!#Df&6Q4BQ3aO1Q!tL9!#FH]4q!#FHG4q!#FH2!t`'!tI\g01]D!t&'hO3S4r!tYIr!tY2O8O8!#H#:i2E4__x1pB012ES4s!vy$!#T+%1^O3Q4I!#ZW$!zU+!xa$1;f1!#4}-!{n%yf!#Pa/t!z-&t!z-,!#[H$!#[N&ES4uf0!#4U%J!zl%vf5fBO3!#IK:S4w!#>p&n!#>p%m!#>p&pQ!#Uo$3uQ!#UZb3w!#6>+I!#6>1!|k%!s<$!|h'!#Uj%4!#Uj,3yQ!#UX$!#UNe3|!t\,K!t\8K!t\/y!t\&y!w>+!#U^%!#B0+!#UT$yQ4v!ww/zO2S4{!#P;84sQ!ws-NO1O1f9fF!wp=!uiA4{O5S4|!tx&|!tx&!#UZH4z!ul&!yI&}O7S4~O6Q!#U\$!#MzC4}!sl%!#T#+!#Sz,!#SrA4}O6Q43f:f3!sE8!tU$F!tUMf3Q4zQ!#N4$!#N,+!#M{8!#Mv:4jQ4oO2S50eQ50!#MvT31O1S5!s'$!yf$5!yb$Q5!#>b$!sE$Q27!s-&q!s-&r!s-&=!s-&@!s-&D!s-&F!s-&s!s-&I!s-$O;O1S53O1S5!#[F%54!#AMd4aO1S55!#=F%5!#wu%56!#>Fg!s~,!#Vy%57!#>F<!uQ%8!sO&8!#Mv4!#>&_4k!tW%9!t-&9!#=_05:!#=_$5;O2S5<Q!#6%'5;!#6%$!sG$Q12f7f0O1!y_85<O2S5=eQ5=!y_15!#a'%52!wvb4_!vn'>!sx&>!wne4`!sy%!#x|%5?!wi>!{O$@!sO&@!#M0FF2N!#M1$F!#XZ$G1rn10212212G!}Z62!s+$GQ!}?3SO1S5A!tH&A!vfb19Q2cO1S5B!vn'!#]^%5C!{^i!s~+!#xg%5D!vs=!uQ%!#x8%5E!{^214Q1ZO!$Tv%6!$cW$Q!$bF'!$7#'2!$9Q+1og01]gS5FQ19!$4w%!s2$!$78/!$@f&!#Q:&[!$@_0000S5GO2Q5G!#JT2!$J}+AO!$Lp-o!t4%!#v`%5H!tC/f!$^5<39!$D==5I!$D=%FO2S5JO2Q5J!t^:22!tQ+Q2\!s=$2!s;1[!s;%!zf0!$=6,!uD4!u86!t^&z!t^%KO2Q5K!t^Ga!t^7`!t^=!$>2:!w'+C!xE/Jf@Q1K!$O$%5L!tQ%S5MeQ5Mg01_B!s^,!$0/%o!{:P3f0!{4%!$pF%5N!zc&i2H1g!wq$Hg01_^fDfCfBf@f2f1O6!tm,AQ1K!tI$2O1O1!#>t$212?!tT+g01aGQ5Lf!u8$!#au%5!$q$&ei2I4Hsc0!t9$Ii2J3!s3'Jg01b`Q1Zf?O2eODi2K2X4!sA$Ki2L2X3!s2$Lf1f0O2n20!ws'12!s/&!sF$?i2M2X!z4%M!sR+1!sR;N2X!#8Q$N!sR?2!sR$O1K!sQ$O!s+$!ti%1i2P2LB!s2$Pi2Q2st!s2$Qi2R<CEIL_RANGE__!sk$Ro").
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
Proof. ltac2:(KReplay.run1z (kr_t_MallocFacts_Bpres ()) [] "#,JZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000p,4CE__O1g001X!s4/3:S10g004Vg0056!s:$6WS11g00a]S12Q12Q11Q12g0075S13f6f5f4O3g01dIS14f7f3!s6%0LlS15Q11f3g01ekS16g012cS17f8f5O2O1O3Q15g014CS18g01gJS19Q17f9f6O2O1g01TAS1:Q12f3O2S1;!t7$hdf:f9f8f3O4g01jMS1<f:O1f0Q1<f;O1Q1<f<Q13g01l6S1=g01mQS1>f8O1f:f=O3f<f;O3f0Q!uI&5Q18Q!tJ%Bf1O2O1Q!tE%0O2S1?!uF$;gS1@!sQ%g01nlS1AQ17fC!sV%S1B!sY&2O2S1CO3g020FS1D!sH&2pB1000i202nxpB1120i211m!s1$1!tW1BQ1?O3Q!t='!th&D!th'CO3Q1D!s6&!s~+22pv!ss$2!sy+g021hS1E!sm0C!uK%F!v~$W;S1GQ1!wS'!sL$AQ1FO1Q!s>+O!sw/1RhS1H!tf20!tf%!sW+1Q1DfEf1!tk'!sf%g022AfDfCfBf=O4g023jS1IfD!x%%IfEO1Q1IfFQ13Q1=Q1>fBO1fDfGO3fFfE!ww+!wI&75S1Jg00>US1KfIO1O1!vV,!tq1Jf1O2S1L!tt3!sp%25SS1MQ!sE2!vw+31h!u7$3!{a%!tN+5[S1NfKf1O2!tF,@g00<BS1Og00<^S1Pf2O2g00?lS1Qf2g00@Hg00@fS1RQ!s%'g00Kgg00AKO1!s$,S1SO!yc$T!uH6L!uH%U!uH3@g026lS1V!sH%!sZ$1Q16Q1UO1f2O3O2!yK/41a!uR$4i252sc!s2$5g028NfJfIfHfC!wo$:5S1WfJO1g02;ZfK!sC$DfG!sG$7g02=DfKfHfG!{]$>kfL!sc$0O4!u''M!u'%I!|j-HO2S1X!sX$@N!{g'4fNf0fKO3i261bpB0126fIfEO4Q1VfMfJO2g02@h!#4e%fNQ1>fIO1fK!tw$BTS1YfN!yU&!s>$fNO3O2!s8&JO1fLfOO3Q10!|/%DE!sq'Qf1f0g02Eo!s1$2O3O5i271x!tT$7!tm$EQ1Vf1f0O2Q1VfQ!{`$!|,%7!su%GZS1Z!sx'Rf2!sx$IIS1[!s4$3f0O4O5!~9-!v7$!#3o%\O1!s7&R!s7%]!}N%!sS%1g02K2S1^Q!sO%^Q!sF5LMS1_!sF&_!sF6MhS1`!sF&`!sF6OFS1a!sF&a!sF3!y]$!sA$6!sA&S1b!sa+PdS1c!sF&c!sF&!z'%!s$%!uj33!{$%d!uj+S!s7%e!tB2^Q!sJ%^Q!sA4_!sA&_!sA5`!sA&`!sA5a!sA&a!sA56!sA&6!sA+!s>%c!s>&c!s>&!uL/!s`+7f4f2!{F%!s4$T!#8Y$fO1S1g!#4k$!uu-5f3!sR%!s4$U!#;#$h!ur57f6f4O2S1i!u{&7fV!s7%j!v+5i!v+&j!v+5i!v+&j!v+5i!v+&j!v+5i!uD&jO1S1k!v/0i!v/&j!v/3!u417f5O2S1l!u4+W!s7%m!u45l!u4&m!u45l!u4&m!u45l!u4&m!u45l!u4&m!x:2l!u1&m!u1/!x808!#?h$!s4&X!s4%!x2+!uA'9f7!sL%!s4$Yf7O2S1n!uO57f:f8O2S1o!uX&7fZ!s7%p!ua5o!ua&p!ua5o!ua&p!ua5o!t{&p!ua2o!ua&p!ua1!tl1;f9O2S1q!tl+[!s7%r!tl5q!tl&r!tl5q!tl&r!tl5q!tl&r!tl2q!tl&r!tl,!wM0<f:!wM-\!s4%!wM/!t|$=f;!sL%!s4$]!s4%!u/37f>f<O2S1s!u8&7f^!s7%t!uA5s!uA&t!uA5s!t]&t!uA2s!uA&t!uA/!tO1?f=O2S1u!tO+_!s7%v!tO5u!tO&v!tO5u!tO&v!tO2u!tO&v!tO'!vh0@f>!vh-`!s4%!vh/!t_$Af?!sL%!s4$a!s4%!tj37fBf@O2S1w!ts&7fb!s7%x!t|5w!tB&x!t|2w!t|&x!t|,!t21CfAO2S1y!t2+c!s7%z!t25y!t2&z!t22y!t2&!s>$!v-2DfB!v--d!s4%!v-/!tB$EfC!sL%!s4$e!s4%!tM37fFfDO2S1{!sv+f!s7%|!t_2{!t_&|!t_'!sm1GfEO2S1}!sm+g!s7%~!sm2}!sm&!s>0!sW$HfF!uL-h!s4%!uL/!s>$IfG!sL-i!s4%!t007fJfH!sJ%!s4$j!s4%O3f1i283_H4pB0128i291E!s1$9!#AL$n20010!s#$12!s-%0i2:1H!sK$:i2;3_H3!s3$;!sX6!s/&!sS'<3_H2!s3$<!sSE=3_H1!s3$=!sS+1!sS;>3_H!s3%>!sSE?2_!u6%?!sR?2124!#DX,b!#DD'Q!#D?+Sf!wR$[!s/$4!#D:83f0O2S20O!#AN+!s7$1O1O3S2!#<O0!sM%^Q!sD%!sA-_!sA&_!sA5`!sA&`!sA5a!sA&a!sA56!sA$S23!s1$1!yG1!s\%c!s>&!#>K+!#C|44f1O2S24!uT+T!s7%5!t=2^Q!sJ%^Q!sA4_!sA&_!sA5`!sA&`!sA5a!sA&a!sA56!sA&6!sA$S26!uQ04!uQ&5O!#D#4!#CS+2O!#CS-2O2S27!}1-!sO'6!#C|/Vf3O2S28!ur417f7f4O2S29O!#An+!s7$:!v+59!v+&:!v+59!v+&:!v+59!v+&:!v+59!v+&:!xT29!v%&:!v%1f!},%?!~g2!|2D2!#MP/R@!|4'Tf4f0f5O5!|]-DfT!#N4$Df5!#VW17fCfQfNfJ!u=,!#Wl$7fTfNO!#Q#+QO2S2;O3!st%N!z]2!sW$UfO!sW-RO2S2<!sW%!s@$Q13f6fUfT!xG/!s_$WfQ!s_-TO2S2=!s_%XfRO2!sL&YfVO!#]o$S_S2>Q1!s3$0^KS2?Q!s6&!u]%5!s5'!s`&ZfWO!sC%3!s@%!sI5\fYO2S2@O1S2A!sO$13f=f\f[O3i2@2PV!vM$@f1!se8]fZO2S2BO1S2CQ1?O3fLf[!x<$!vv/9Q17f^!#^c/[O2S2D!ud%!s@%2!sW3_!|/'!sW$\O2S2E!sW%!s@$Q13f@f_f^!vv/!s_$af4!s_-^O2S2F!s_%bf5O2g02Snfcf^f`!zh&8Q1JQ1K!#UF%^O1f`fcO3!#[d$JQ1KfcO!#4l%1g02Ugfef`fbf_f8f0f[f7O8i2A3sc'!z<$A!{b$!s~%!#VU&`O1fbfeO3f0O2g00LLS2GQ18g00KJS2Hf0f`O2Q!s:&2WcS2If_fbO2!#ZJ&!sB+Y?S2JQ1Nfef`O2S2K!u_&b!vc%!s2$_O2S2LQ2Kn!#;B&20000!s41!sj%0O2!s=1O3!xb$A!#b;,!uz$f!#^l'S2M!s@$2f1fdO3S2Ng01SAS2OQ12fe!s_3i!s_+g01Z7S2Pi2B3Hh!}A%Bi2C2h!#<#$C!s^0h!s^%!uG$eO2S2QO3fPff!{T%!#]u3iffO2S2RO!#`?5Q1MQ!s@2!si7jfgO2S2S!si<!s@0Q2Pf0!si3lfiO2S2TO1S2U!sl917fmfjO2S2V!su/g02Z[S2W!|r,!xg&!sY%nfkO2S2XO1S2Y!v4&!sk$Zg01X]S2[!s_+2Y!sb'f0O4fQO6!}q0!yf'Z!wW$_BS2\!sC5>!s--p-0f0Q2Pg01DlS2]i2D1on10112D000!#7R&S2^i2E1e!x9$ES2_g02[9S2`!t|&!u6$af0O6!sr%YXS2b!vc$O2S2cpB212:i2F3Heq!s3$Fi2G1M!su$G!#B'10!#8w=Bf2f0f1O7!#Bk$Q1HQ2NO1S2d!ti%B!z&'2Q2MQ2d!#8f,Cg02[US2e!#9N&!~g$g01:TS2f!{[&!s:$Q2I!s/$2O2Q2Ifafd!}u%!sL+!~L$!~h/fK!u_%g!~$%Q!~S$!zq$h!s8%f!~J2Q!~E%k!sK%i!vd&hO2S2jO2Q2QQ2i!}q1S2k!~A5k!tE%l!~D;3fKfjfiO3i2H2EH!s=$Hf!u-%2fcffO3S2m!u@,!u7,h!t~,!t+;!~q%h!~q,2U!#io%!v4%A!{t%!#8i$2Z!#7M$n!#8-&OfnfmO3i2I3S!#oh%Ii2J3P!s3&Ji2K2NX!s2$K!xD$!#8X0kfh!t#%j!t@/!}S%n!vn&!}e$o!tG%!}M$g02]DS2p!{z,2!{u1Q12f0f0fB!{i5i2L1t!tW$L!t,&AO2S2qQ2aQ!~8-2q!tV$!~&$r!sB$!}s-rQ2qf@O4!sW0!sL%af1!s<0a!u^&nfAO2O1S2s!ss3sQ2af<O4f<O6!s$%!xF&AfkO3!we&l!#=s7pfmO2S2tO1S2u!w{0!tB$q!#=f/nO2S2v!vd%r!x,'SfrfqO3i2M3S!#so%Mi2N3N!s3&N!#?C$!vN$!tO6oflO2S2w!t3+!s5$x!tV/!tl%y!sF&!t~$z!tS%qfnO2!#DT$]afsQ1>fnO1fpf0f7O5!sh-1!|},If0fp!#<`,!u_%sf0O2O1!{G3S2{ei2O1q!u5$O!y<${!uG$O!tE%_`ftQ1>foO1fqf0f8!tE,!#E?%!#uZ$!tK-q!tK/!sK$t!tK;|e!tF-|!tF+!#<j,!u3$v!wl'?O3S2}!#:L&2f2ftO3O1S2~!s7+uO3S30!y&&v!sp3z!#|o$!xw%2Pi2P2H!#z$$P!#HB&!sT-y!#Bb/vO2O3fif5fw!#DI1!u[$zfwO2S3!#>++5O2S32!x7%!sC$!#HD4{fxO2S33!sZ+6O2S34!sZ%!sC&5!#=8%!s]-}fz!tf-8O2S36!sZ%~f{O2Q!~UF;!~U5!~P%S37!s~&:O2S38!s3&|O2S39!}n/3!t\&p+01@!sF%:O1S3;Q39!}t/3;Q38f1!~i1!sL%39f?!s<09!w?%!sy%:!~l$3<!sv3<Q39f5O4f5!~l2:f|O3Q!#<|$8f0O1O2S3=!#<s$!#<h$i2Q2P!#Ns$Q!#<tGPf3f0f2!#<t-30O1S3>ei2R2N!#[J$R!sR%!yX%!s+$!$$f&2}Q2~Q3>!#=4'!#Nz'!s+$!$%51!xK$w!{S/3?Q3>!{B+vO3S3@!{B&w!s_3{!{B1!{<7!zg&!{</!zs$A!{?&x!#Lb3!zZ$!{+$35!#LL4|fy!sq$!zq'!s6$!zn0!sM$!zT$S3BO1S3CQ!zj&!yN+!zm237Q!z4+}O2S3D!z43!y9'A!sF%EO1S3FQ3D!y<0F!z47!sL$3D!z42D!{/,A!z4'G!sv3GQ3Df5O4S3H!sc0G!sy&5!sy5!th%I!sp3IQ3D!#;a2!sL%3Df@!sm2!t-&H!{S,!{[4}O3Q!{M1!{Gb@O1S3Je!{AB!zY%3J!{A;g02a_S3K!#E[&vfVfuftfWfog02cMS3LfV!#8;5Xf!}n$MO1S3N!{l&OQ2\!sH,Yf2O2S3PO1!s:$5Q18f0Q1CO!#e6$DS3Qf0!#:0+2fvO2S3R!#;X1y!sl%SO1S3T!#EX13Uf6f2O1O6S3V!tl&3U!zS&!tm$WO3S3X!}A$8!t9/!|]$Y!#;F1z!t9%Z!#;I2!u5$@!u8,!t,$4O2O3S3[Q1Df[f3O2O2!uM'\Q!#IJ+3fwO3S3]!#Hz+!s8&^Q2I!s2$2S3_O2S3`Q2If4!#9C$a!#IT/5fyO3S3!$$Y$!u=&f1!vF2~f7O2S3cO1S3d!u6234O3S3e!~u,!v$+7!#8`$f!v$1!~R%!sv$gO1S3h!sv3!#:e%_!sJ%iO2i2S2Hn!yh$S!#IE'6fzO3S3j!yN'!t1&!t\%k!yB'!tG'8Q2^i2T2e!#;$$TQ!#O2'!t3$lf0O6S3mQ2PQ2b!uA68!#3m$n!uA5A!#<j$oO1S3p!xI3!t0$9O2S3q!uK%`!sT%rO2f0O2!#P7$!t`$S!s+$Ef0O1!}6$jO1S3s!z5'd!uN&tQ2OQ2Gg02e6S3u!tn$!tz0f0!v$,!t\3!tR$3r!ya&6fnf8f7!#8;03h!#7@0!v;$v!#8B-3p!sn%!sH%!us&w!#@b1p+01B!un%xO1Q38!us%a!s9%yO2!#@Z0p+01C!#?Q$z!#:2';O2S3{!t8+D!s7%|g01CiS3}!sf3Ef<O2S3~!sf+=O2S4!uS$Dfd!sC$41f1f`f<f0O2S42O4i2U2S!#>H$U!#6,;!s-%!#6,%Q3fg02eVS43!}:'7f|f:!vh%f1O4O4O6!x?%i2V4NEmg!s4$Vf0O1i2W1ri2X1nn10212612W00021112E1112Xf2O1!t8$6!s+$W!#3B%Zf2O2S44O1!#4A&!sE$S!yP-!#7>0!v;+3MO1S45!#>N%\!s<'PO1Q!#5w,!#5n-AQ3S!#4R2S46f5!tG%!t%&46Q3W!#N5%!|5'!#5I-9Q!#5@53\Q3]Q3`Q!#41'!#3}<AQ3cO1S47!#3t5!}V3!#3h-9Q3gO1S48!#3\6!#3S$Y2HppB112Yf1Q3jQ3kQ!~X;!~O/9Q!~C$49!|e;!~02Y!~0-!~$+47!u8%!}}$Q!}xB!t9=!}x&m!}x548!ua&!}l049!sb&w!#C_0!}T+!}K19Q!}?$!}5$3|Q!||,9Q3~O1S4:Q!|i$41f1Q42O4!|RRQ!|M19!|M6Y!|E,!|;M9Q!|2$7!|2-Y!st-!|2-!#=J10ftO2S4;!#;=1w!#31$<!#=J7!$J7%!wv,O3S4=!w7'5!s<,!#=R&!tC0!t:/AQ!t1A!tv,1fuO2S4>!tv2x!#JM$!}k3?!th/@Q4=!tX,!#?%'0ftO3!#>L+!s5%4;O2Q4>!}['@!tX2!#>]3{f4O2S4A!u;5!tN'!~E=!s\?O2f1Q3^!z?-!s^'!uN,BQ4B!#EO$S4CQ4CQ4BQ2?!sS-!uk&:S4DQ4DO4S4E!}P-1HQ3^O1fhf4O!#8Y$X!z2;012X!#7C5W!y;%FO1f3f0!#5z$9Q4FO1S4Gf4!s9%!#7D,!#k+&4G!u_-1!#7C%3N!u0$HQ4=O1S4!$&X$DS4If0Q4?f5f1!t/%HQ4@O1!x6-2fv!x6%3@Q3RO2Q3_Q!#Cm-4fxO3!tK,!x69}f6O2S4JO1S4K!w[<1!#uA$7!$I2%Sf1Q3b!ta$BO1S4LQ!#wu+!wJ,S4MQ!#l%5!x7-NQ2b!#C~$8O2f1!#Tj$!#L@,!#AX2b!s-%!vk&K!to/fZf7fjf7f0!#G`'S!xJ<0!xJ'!#3V2!#<R31O5g02g=S4O!#K|%!zS%JQ1KfW!$SI+!#<V%!s=$X!s=$3Qf0!s7&xO1O1S4PfD!#<;+PQ3WO3f`!$L9$Q1!#r,,3T!w@1!t@%MQ3!#r90!#rb6zf3O2S4QO!#rb9!s@1!sg6[!~5%!#t6;!s@22!#sJ4|!#W5&!se8J!tN0!#7917f{O2S4S!yA+!#K?318Q1@Q4!t@+MQ17!yT%!te1!#6|/1MQ3cO!#PC$@!{v2!#I_$|!#df2!#G1$8O2S4TO1S4U!|$>!#6b-!#=y1!}11!#=|,!sv?!vK,T!uK66fe!$JA$Q4S!#<B/{fH!s?%O4O6!v8&!}h$S4VO1f[f7!#4V'VO1f;!s6%!sz$Gi2Z1N!s1$Z!#V<D2!#t3&!#t9'!$[++Q1N!#Tw$!{|0N!#Ti$!#EU-2Hf2ft!w=/N!#TH$!#:o2Wf>!#E\0W!|G$g018YS4Xf3fuO2!#5J&1!s5$3Q2H!s>%O2Q2Hf4fv!#u5/1f5fw!#:><N!#RY%4Y!#E^:@Q1OQ1Pf8O2Q1Qf8Q!$\g%4Z!|`6!#R2$4[!{y3@Q1V!sC%!tc%Q16Q4[O1f8!$31&i2[2H!$\]$[!#Rb%1f6fxO3S4\!#FA3!tc'9!tc%9!tc+]!tc6!#QJ$4^!tc8!sC$!tc-^O1f9!tc'!#Fp1[!#7H04\!{#+4Y!vO$fe!#F/-!v@248!tM5!#Q<+4_!tS,3g!v8/!sq$!uN149!sq9!#Qe$4`!sq-oO1S4a!uI'!v[0:!v[%:!v[&!vX6!#R/$4b!vX8!sC$!vX-bO1f:!vX,!t6,;!t6%;!wk+c!t95!#Ra+4d!t<7!sF+!t?-dO1f<!uN-!v<+:!sf9Ef<!sf/3~O1f=!#9R'!t|'>!t|%>!t|+e!v76e!#T,$f!v78!sC$!tv-fO1f>!v7/!up4G!$N>&!u,7Hf?!su/!sX%!s;$O1f@!u6+!sR$If@!sR5!s;$O1fA!~02B!u`%B!u`+g!u`6ifAO2S4h!u`8!sC$!u`-hO1fB!u`/!tc$K!t8%!tc1L!$ME$fD!#4J%2fDp+01JO3S4i!#ll$!sb$!#6l-p+01OfGO!$jp&!vf4P!#mm&!tx/!tR$Qf2!tR5R!$BN$fJ!#u~%\3SC!#41$\i2]2GM!s2$]!s+$Z!#4I$!~`$4!t`0NfFO!$74%!u$$O2S4j!tm8O!uo$!tp:Pp+01MO2S4k!tv3Q!t5$O2O1S4lfIO3fC!v@$!uA/!t-$!sI%!$+0'1fKf0!#gW%5Q2[Q11Q4mfJf0O4!t<$p+01IO6!#J7%\!s+$]!#;a$!#5G$fEf0f>f6f2f1O!#5[$:Q1HQ4iO1S4neQ4n!#@f2E!u{+o!#9]+!ux'NfEO2S4pO1S4q!#@}7!z\+!xU$QfG!z\+rQ!#AD%!z9$nfFO2S4s!vJ/!s;%O1fG!zB'!#AQ,!z`%!tH$t!s4$@Q!sy%!#AZ4F!wn&!u65O!tD%uO1S4v!#@e>@Q!ti'f0!t],i2^1z!tb$^!#Au2!tZ7!#A{-!t<J!u[$u!uy46Q3}!vy,!zn$QfF!#8G64q!t%/S4!#YG$Vfm!x$%x!t5&4tfFO3S4yO2S4zO2f:Q3}Q4wQ4zf!t;$4xQ4y!}s$!wu&!$o|$p!}\'S4{!#R4$!s;&O!sG&fo!$I7+S4|Q4{Q1Vfpf!$tE'fmf0O1f0!#Yw8!$J1&4!$&G$7f0fFf3!#=\&!#Yx%4Q4o!#D},!zp%f0!#Dz$!y_$!ud&}O1fkfE!#Dz'}O1fJ!s6%i2_3NEa!s~$_!|M/!$W2B!|m%!$WXD`1!#tE$`!sQ=i2a2a!#F%$a!}f%!s+$!#Ok21!#\C>!s+$[!sd-!#^&$AO3!#uY&O!$u/%!#FU$1V!#F9$O2g02hfS4~p-0!s%%i2b1B!w=$bi2c1A!s1$cS50g02iUS51!sP+!xh'EQ!s;'!t2$EO4S52O4S53!$zJ$j<S54Q!s_112b!s_2g02jn!sI+g02kLS55O4S56O4S57O4S58g01NBS59g02kjS5:!sy6!sp$l]!s{%O2S5;Q52Q57Q!sT'!sK%Q5;!s+$6g02mJ!s=%!sF&55f0f1O2i2d1y!vf$d!zQ%g02mlO4O8O8S5<!vo&Zf3O2S5=!s2%2O2S5>O!$y=&!#R;$5?Q5>O2S5@g02nbS5A!ui+oK!s1'30=O3S5BQ5=Q5?f0Q5>Q5>g030oS5C!sL+1b!s1+2XO3S5DQ5>O4O9Q5=!#6D/[!$W,&6Q4RO1S5EO3S5F!w{&5?Q!s2'S5Gg033HS5H!tJ+!#44+!$Y+%17!u_%O1O3S5IQ5IQ!tc'Q5DQ5IO4O6O=i2e5lemm!{/%ef!zg$!z8+1!z8'!$PN$4~Q50Q!y<$Q54Q58Q59Q5<Q5@!s|$?!v_%!vp$JO2S5Kg034CS5L!tF'B!u=$>Q5Jf0O7Q5G!s%$!te/GO4O=!tZ+1O1!#<`-!tW&1!#9>%5K!tB$5Q11f1Q5EO3!v>%!#6{%^!sa,!#W|$!s[3!s{&{!#?u%1!sf43VQ3X!#mr5!#z4%E!#Jh'8O2S5MQ4_O2Q5M!#7R&a!#>f+Af9!wQ%!t0,!#]y&!#m?4!s~'!s[$S5NQ4`O2Q5N!u+,3xO!#?k,B!$q9&!t''!#xR=3sQ3tfd!#MF&!sF-!#b~?!#]Z8!tY$PO1fW!#SE&!vo$!yN$!s<$1O1O6O!#^j0!#jL'WfVO1eO:i2f3PVo!sy$fi2g3NX!s3%gi2h2FP!s2$hi2i2FN!s2$i!sh$!$K}$!#VP$@fBf0fAf=f<O9!up-I!s+$J!s+$Kfef1fafCfBO9!s8$Hi2j3En!%+y$j!#Pm&2m!yB&!#>O$!$HZ,2k!$HU<15Q12f>fhO3S5O!#Go$fi!#Gl%!#b|'AQ!$QH$!$Cq2n!$Hn&a!#yO$of2O2!$5~&!#G5$!$CQ;2nQ!$H+$!sv'!t1$!$I`+kO2!$-`+!$Cr$!$-W+2Z!$-W&feQ2xf!#XR+2x!s}$f6!$=HFk!$=H:Q2ZQ2z!$Gy/!s7%z!$Gk/zQ2Zf0!$H`1zQ2u!sO3uQ2zf3O4S5P!sR0!sO%zf3!sh3y!sh3yQ2zf2O4S5Q!sR0!sO%zf2!tR8!t=J!#l$$pfjO2S5RO1S5S!tN2!s7$fH!ua1!sL&zfH!tK_!u9%!uMRf3!$7b2!s$2!~U%K!}%6?f0f>f:f9!|]&:Q1HQ5OO1S5TeQ5TQ12g0358fmQ1>fhO1fjfgf@f0fcf?f3O9!{i0Mf!$H{3jO!$T^3If0!#Sq$:Q12fgO2!sd&mf!$I<5!}a3S5U!$IJ,5U!|`$!$Jj$372fnQ1>fiO1fkfhfAf0fdf@f4!tu,!xJ$N!tu5k!tu9hO2S5V!$Q@%!~B$!tqHW!tq/W!tq'!#32/h!#R%0S5Xg038l!sL0ofiO2S5Y!sO/!sG&5!#ir'!#9$&!uX,!sW1S5Z!s{,5!#k\/!#J3%\!vO$0O4Q5Z!yx/!v-'!{f7!sB&!~N3!{k<!uG%pfCO2S5[O1S5\!s{3\Q2zf>O4f>!$?f+!tY32z!#gS$!s>4_Q2`Q2v!$^u%Q!$^f&!s+$F!s+$!{F%9!{F$XO1S5]eQ5]!y-0o!%$I&!vZ,^g039GS5_!w>'\!sD/`!se0qfDO2S5a!w%5!wb-[!x;619Q5aO1S5b!wb4]fC!wb'`!wb8bQ2v!ve0b!wb/f?!vf:v!vf?!}O%oO2S5c!vpJ^O1S5deQ5d!#zf,2f0fnO3O1S5e!#^Z2r!#\]4S5f!#X_22fpO2S5g!to,!s@,FO2S5h!ys,sf2!}RCQ4I!#V:0!#V1:!t5+3fGO2Q2v!t2&t!#E=$!t2@!uH-!v?$6Q5hQ2G!t>85c!t#&u!$MJ$!sq=!$0O'2v!z@/i!#>U%5c!sB$>!$hV+]Q2P!$hL55j!tc$ES5k!xY$!yB+!xT&i2k2H!#Rv$k!#8`,iO1ef1n01126!tm'!#Dz$Q5g!#Uf,2fpf1!#Uc$!uN$S!w[%S5l!$9T&i2l2H!#C5$l!s+$!#TY$7Q12Q5eQ5f!vD,5l!vk11!$I~1Q!$Is+qfQfpfofRfjQ3LfQQ!$In2eO1S5m!$Ie$5n!$Ie,f!$:M0!yq$qO2S5o!z37!x|22O2S5pO1S5q!y&?S5r!$3?&S5!$7U&5rQ3WO3S5t!{\5rO2S5u!tO7oO2Q1X!#3x%u!tO%v!zPC8Q1@Q!$Ih$V!$Ih/5w!$Ih/rO3S5x!$Ih-!s8$y!{p%!tc$zO2S5{Q2If4fsO2S5|Q!$Ih0tO3S5}!{N01!u?57fLO2S5~!#3r%s!#>C'yf7O2S60!$3x36!$>034O3S6!$:#,!t'-wO2S63!tE7t!#?_'MO2S64!vh&z!tE%5!vhB!$J^&Z!sU%6!#Oj,!uv%6fuO3S67!$>7>2If8fxO2S68!tp58fu!tp+NO!%$m&{f8O2S69!tmC!$J$%[!sU%:!$J$B67O1S6;!tl&6!$LP%6<!y'-8fMO3S6=!xQ,!s8$!ty%!va$>O2S6?Q2If9fNO2S6@!y$0:fOO3S6A!y$3!uX$x!xf+~f<O2S6BO1S6C!uM3{O3S6D!vf6<f|O2S6E!vf5<!$[p$<Q!$O~,!t0$FO1S6G!#8t@!$IQ%_!sX%H!xT4;fPO3S6I!#P1%Q!#;:1|O3O1S6J!#4,&!ua$zO2S6K!t&$S6L!uB6>f~O2S6M!uB5>!$eK$=!uB,Bf!w<$N!x~AS6O!%br'a!sX%P!uB'!s+$V!x}$!$5A'2fQf{!u2%Q!u20yO2S6R!s3&!v2$SO3S6T!#PeF>!$g/;6UQ40Q6K!#@M-!v@$!#gu$S6!$Xh$2f=fzO3S6W!w5&{!#8$+39!#7x$6X!vo61p+01AO2S6Y!vr51f}!|v+VO2S6Z!v|,Df1O2S6[!||B6!#TM%c!sU%\!vy,!$dA-!t0${O2S6]Q6]O3S6!#n~3!|$/!#?j5}!ty$!to1}O2O1S6_!toJ}O2S6`!#o7'!$U?%1P]S6a!tS86ZQ!t'3!su%!sl-!$Ap+!uZ$UO2S6bQ6b!tC%b!$eQ$?Q18Q6bO2f^f|fYO2O4Q2If|f|O2g039bS6c!#3r&|O2O6!sD$!}f$O2!#??,!s9%fH!$Rb+f>!%$N&!#551Vf<f0f5!$bQ%!#5C+IO1S6d!u&&6C!#3]%efnf=f<!$LX06G!~c'!#3@,fO!$pn2!#`o$=O2S6gO!#5&&!|v$h!sc+!sF&i!t'-O!sP&?O2S6jO3Q6P!$W]8!sG$k!t$+@O2S6l!t$+D!s7%m!#7T,A!~{$O3S6n!#7$+!s;,oQ2I!s5'2O2S6pQ2IfB!t;$O2S6q!#7`/C!t3$O3S6r!y73!#=h5E!sl+sQ2!$ih,IfEO2S6t!#@2B!uX$FO2S6u!yW%h!s_%vO2!#6v'!um$EO3S6w!#}[2Ip+01F!{|%x!s@$=Q1>f0O!~d$Gp!$%V$Q10Q1Yp!#tb%!#DQ$EQ1V!%ff%6y!#f4%!#Wo$!%A<+!tN$1Q!%H2$!#|}&!sX$z!#Nk%!sN-!%Gx+0!t^%{!s7%p!#wQ&!sY2!uL$P!t^%Df6!#3T$|!#Fg/!s}&JQ1Kf5O1O1S6}!s5%!sb$!%;~'!sO'N!$Ev$S6~!wg'Hf0f8O2S7!#Fg'J!$&b%R!s>%!y{&!ts$O2S7!%;,'p!#}g$S73Q7!#Kg3!sh&!%:}F9Q17f8!v2&74!yP,0!u:%2S75!ym50fe!tW/M!#>o&p+01!%N>$76!#Z/B!#[j'!|p/f9!tY'7!tY2QO2S7!#By5!sC$N!#9+'f!#B|&p+01T!#[_F!tV-!#>k'!v^$!$#p$!$-r3V!xy$79O1S7!$6V1!#SS0<!#M|$!sI/S7;!#MG5!#4m+!uS'!%Gk%:fQ!$&C$m3NXT!sT$!%$E$!%v`$i!s+$Hi2n2EF!s2$ni2o3MS!%3$$oi2p3EM!#i[$pi2q3ESC!s3$qi2r3E!$2+%ri2s1!#?`$si2t3st'pB212!%2&$5S7<!}l%Q6x!}m%Fp+01IO3S7=!}p,J!xd%!#?J$EQ!}j+L!}j/S7?!}m9M!}71S7@!y-,!}_%!~1/S7A!}Y,!$&E$!}P1S7B!sc'!}G-O!}G%S7C!}J,!}A0Q4l!$DX$!}?/Q!s<$S7D!{U,!%Ly$4jQ7D!}08Q!}0=S7E!uP,!|}4O!#cv8dO2Q73!z@,!%uD$7F!{@IS7G!tA-!|e'!~48p!~&&2QQ1AQ!}yKS7H!|L5Q!|L:U!$:/5!{{7S7I!$;:+Q!#4_1!so%RO2S7JO!#rS0AQ79!#=1'SO2S7K!#=1'Wf!%0[0!uv&!#AR&>!#T3&112US7L!s/$Q!s+$!#Dl1!tR'TfQO2S7MO!#7M,!s8$N!t_/!t~&!x$$O2S7O!~@,p+0!|5%!tx$!#QM0!we+!%Rw%=!t@$O2O2S7Q!#a]/!t1'W!sH&S7RO!%FE+!st$f0!u]$S7!u@%Df1Q2ofh!#tB+o!t6%!#JYEV!#JY;7TQ6bQ2Z!#rt/ZQ6b!$3P&!y5$UfjO3fJf0O1!#cI,kS7U!#cR,Q!#FN%!$h0%!#E2%Pf;fDf@f?!#o~%m!s+$h!s+$!#zY$!$^}$n!s+$o!s+$p!s+$!%:H$r!s+$s!#55%+0!#Dw&ifgfffefdfTfMfKfJfGO!#x^$!#E~+wO1S7V!#C\,!#B9%!$dy,!s8+6sO2Q!$;}&D!$Q4/2fGp!#Ae$!#CD42L!x:,MfIO2S7WO1S7X!#Bt7JO2S7Y!y2%l!sT%Z!#Bt,Hp+01FO3S7[!#Bt2Mp+01J!#<U$\!#Bt3Kp+01NO3S7]!#8,+O!#3y$^!#8,2!&'Y/S7_!#8,27F!#7]-`!#7|276!sE/a!#7|+T!#7|7!$sB&!#7|-T!#7|&c!#7|5!#B64V!#B6$d!}g,!}1$!#@]/PO2S7fQ7d!#8+7V!#8+>g!#8+=!}P$h!#8/6iO2Q7N!#3^+!$h/$7i!#6~Jj!#8/5!tD'U!#9J7p!#4;$Q2!#Qv,X!#AdLS7k!#8A4V!#8A9Z!#Ag$lO1S7m!#8GEn!|$-a!#S5':fUO2S7o!z'&!#A>5!s+$!%+c$o!s+$!$xB$q!s+$r!s+$s!#@h-!#@e%7\!{^%Jp+01MO3S7p!{^,!#Jn$7q!{^3P!{^1rQ!#@e7Q!#@e2s!{g4!|-0t!{g,S!{g8u!{g6S!{g'v!#@e:16Q7OO1S7w!#@m4UQ7wO2S7x!{e,RO2S7yO2Q72Q7x!{j8U!{j?z!{j>S!zL45VQ7f!#H+-!zCN{!{^6!|p478Q2oQ1AQ!|^M|!{C5U!{C:Y!#@^K}!#@^+RQ!#@^4YfVO2S7~!#@^4l!#@^'WO2S8!#XP+[f2O2S8!#a`,3!sp$O3O1S8!#@x,5c!sg&ZO2S83!|_%?f4O2S84!{+&!%VH$!$'@$!#A'?X!}?$85O1Q7y!#@v4Y!xU&O1!}q'p+01Zp!#5W$!ty+p!#AI&X!vQ$!#kV/v!t|&YO2S8!#lJ%>!y3$O2!$61+!t?'\!s@&S87O!$6@/83O!%=q&88f!#8-,!s~$9fs!#A4'89Q86O3S8:!#A7F[!$6Q;83!t3,!w1$;!#AA-8;Q83!#AA/!v4$ZO3fT!#AD2!#AA$S8<!#AD/X!s+$!#AJ0Tf;fHfDfCf?!$W6%!#ALcHp+01DfmfkfjfifhfXfQfOfNfK!#AL27[O1!#bP+7XQ7YO3Q7Zf9fhfIf8O2S8=O4i2u2n!vC%uf!$|ZI!ug%f!%+<=!sT4!%,e<!wm+!%F@'Si2v4NEm!v#%vf!%,LM!sf%!s+$V!$PgNQ1AQ27!%-+1!%78E1eO1S8>!%781!#{i2!#{`8n!#Xg'GO2S8?Q1AQ5p!#n_A8@!#~U&!|-'@!%7b4!#{O8HO2!$%u%!#{FC5wQ5xQ5{Q!#zK'!#z?Fs!uG+L!#[0$!#z358A!t92!%8Q6!#z#8M!t,+tO2S8BQ19Q!#yvH!#ym'Yf1Q!#ya@!#yX8!#]Z+u!#_5$69O1S8C!tIAqO3Q!#yI5!%9A-!#yA'8A!%9A%!#y>,tO3S8D!#y>-t!#y>&!ux$EO2S8FQ2If9fuO2S8GQ!#y>0vO3S8!$/h01Q2;!wa$BO1S8I!wd3J!%8u$!v33!#x}7RO2Q6R!v+$FO1S8!%w{@40O3Q!#xh'Y!#xh,wO3S8L!#tY%xQ12Q!#xW'7!#xM$!t^4!#xA7TO2Q6]!t^$!#x5B8M!#x5$!#x+'Y!s+$!#x+3x!#x+$!tK'<Q6S!#T73!#w;$7!#w;/7!#w;+!sp&=fS!}[&2fT!#E@,b!#?8%!uW2!#v~7VO2Q3D!uW$!#vhB3DO3Q!#v_'!z0%!#r#&2=!#VN%!#vROV!tM-!#=s$DfVO2S8NO1S8O!t\E1Dfc!sX%P!#vU0Q!#vP93DQ!s~3!sp%!sg-!#:~'39Q39!t4%bfU!#vF'39O2f^!&/2%4Q2IfU!sD$!#vA+U!#vA&Up!#vA3!s9%fF!%@V+!#vA5!%@j&!#vA78LO1S8!#~Z&8I!|m$fm!#v>48!{P&!#v219Q6gO1Q6hO3Q!#uh-8MQ!#u^59Q6kO1Q6lO3Q6mQ6nQ6pQ!#tR'!#tCHf[O2S8R!#Ac+CO2S8S!t'$!#tAB6uO3Q!#t-%!#sw'6xQ7<Q!#h^$7>Q7?Q7@Q7AQ7BQ7CQ7EQ7GQ7HQ!#b2:AQ!#a~27:Q7KO3Q7Li2w2N1!{I$w!{O61AQ7MO1Q!#a%-9Q!#`r+!#`c$!#`?$!sB&R!#E}$!#_q,7Np+01M!#<^'7N!#_t6!#_E$7y!~c0y!#_E3p!#nz$Q!#_6/w!#_6/w!z#&!#_6~!#_6>!#_-0f[!#_'/!s5$8R!#_$%f\!#^}2f]O!#^z5!ya+GO2S8T!w/$WO1S8!%6&2!#Ex%!#^h-f^O3S8V!yb&!#^Q$!#^;$7^Q7_Q7`Q7aQ7bQ7cQ7gQ7jQ7kQ!#WM-7e!#LZ$!#WDo!#W,$7qQ7rQ7sQ7tQ7uQ7vQ7zQ7{Q7|Q!#P`&fj!{11!#PQ17mQ80O3Q81Q!#Oz-!vO+WO2Q83O3Q!#Oq7!{Z:85O!$]`&!{Z'!#Q}&k!#Ob3fl!#O_,fmp!#O\7!t^+VO2Q!#O\'fn!#OY-!t3'\!s=$1Q88f2Q89fiO6Q8:Q!#MD%w!#MD5!{X'!#MD~!#MDC8V!#MD-8U!#MD+Q8=!%Rq%!#M6~!#M6$w!#M6GYi2x4NEm!u}%x!#M6S!%T<8!#M6A9!#M6$8!%T<9!$sA$!%T<8oO2S8W!#e36EO2Q2x!yS%frf0O2S8X!$-vB8Q1EQ!%TJ'8>!#Z~,!%%y-!tQ'!tH9l!#IH'EO2S8Y!|G$!tII!#53,!#Bv$pO2S8Z!#C86FO2!$S5-1!#^}BS8[!uD,S8\!%U<:o!#7<-!s5%8WO2Q8Z!#76/2fqO3S8]Q!%UH;!tz+4fIO2S8^!v3&pO!$DU&v!#\y$_!v9C!u+'!t7Ep!wA+I!#P5$!t'MO2f1Q5yQ!%UK25yO!%SE-4fI!v?/!s5%8^!#:U$5fJ!#:U16fKO3!vB5!#Pp$17fz!#X{$`!tt3!uk9Q8EQ!$LT$!sX?!#;&,7fLO3S8a!#ri+31O1S8b!#r]/!#KR$!#it$f|f!$6J+6yQ1Vf~f!$6>C@!|n%cO!$6>5!$60-Af!$609B!#in5!sf'!#ik,B!$5s2!#rQ=D!vy%!#rQ,AO2S8e!#K1$8!#rD8Df!$5TE!#iU3BO2S8f!~j7W!zO+~O2S8g!#:k+E!vQ%h!#hkHQ1!#rH;CO2S8i!tK6p!#K;%!tN%XO2S8j!#dn+Ff!$5;]D!#h:$k!#j85Hf1O2S8l!#j;E!{~,8e!{W:2I!$>f$AO2Q86!u4,GfDO!$_I>!#s4r8bO1fwfz!|5+{!|54}!|5A!|U&!|/<!|K4D!|?+!{~EA!{~<!#rh&!vU%C!y&&S8mO1S8n!#rw4CQ8nO2S8o!|E,!sV$pO2Q39Q8o!|E8!'4\$8q!|HTAO!$4i7!#Uf4!t-$r!|;\!}T9~O2Q80Q1AQ!}>P!{q0C!#s$9G!#s$I!#IC%XQ12Q8k!{y,!wE+BO2S8s!|-=1!sK&Q83!u@$l!{}DX!#B/&!u?'X!u?,!#;0+Y!wf%!#;3,!s8,I!s2'2!#;?$Z!tR'!#;B-[!s|&!uJ6EO2S8t!tg,S8u!uM/!$\A']O2S8v!~U,K!s8%wO1S8x!#;FE\p!$Ld%8yQ3}Q!t4,F!tJ/z!wV%!sB&8!$kZ-8{!u13FO2S8|!sI/}!se&8u!#Kw%8|Q18Q!$kc%TS8~!$kc6!%zo'L!sr-90f!#fO&!$kw&8{!s|&2FQ!spA8!%g$,!sm3!#K,%!#KZ+y!#KZ$!v0+!w%+Lf^!zv1!v;1x!t|/1Q!us8!$nL8b!t83Mf_!t81!ur491Q2bQ8}fKf0!%qV'9!#MIB!#Ls7XfCf;f?!#_'%!#Od_fufqf[fYfXfWfVfFf?f=f<f9!#O^3aO1Q8DQ8FQ!#j]'8H!{t,6C!~348J!{,2!#i3%!#CA$BO1S92!#CA0!$YT%3S9!$Rn,Af0O2S94!#:>-p!#7M&!#:A&S95!#:D28rO!$,m+96!#:A3h!sE/!#:D,F!#:D5S9!#}%%!#:G/F!$-4%99!#CJGHf8O2S9:Q8tO2Q8sQ9:!#9v7H!#C=<S9;!#9v=FO2S9<!w;'!#8j-[O2Q!#bz$!zl%I!vr%=!#8vHS9>!#C9=GO!$6[:DO2Q2E!|2,J!#C+LS9?!#:<4HO3O1S9!%a\6L!$-AJ9A!#7h,!sd'K!'$H&!{$+8{!#BTs92O1f{f~O3S9B!{E,!#K4$9C!{E3B!{E1D!#Bc4!{k,!{/-E!{N4!{m0F!{N,E!{N8G!{N6E!{N'H!#BrCG!xf&O1S9I!#Bo4GQ9IO2S9J!#9y+DO2S9KO2Q8eQ9J!{w8G!{w?L!{w>E!#Bo8Z!}5%!#I\,!zVNM!{q6!}'48i!$bH%!|qMN!{V5G!#Bl9K!{SLO!#mB+!yW$!|J,2f1f^!t-%!{u4M!$ZS2Q9!%J2&u!s+$!#BR2p!#jU&!u$0!#AS$f]!s:$!&5d-!}i&p!$dF&!#<t-PQ9!u:&Q8z!tg4!t2%2S9Q!#=k59PQ2bQ90fM!#<O-Q8z!#?Z&L!#=cB!t6'!#7,$O2S9R!#=i>!#=R&!s+$XfGf;fCf?O8!s6$!#=+`yfuf_f]f\f[fZfJfCfAf@f=!#=+/8Qfkf<O1i2y2n!%1H$y!#ePO!#?[R!sTJQ1AQ1]O1!&1|&!vv$]O1S9Sf5f!&27:9S!{60!%2[%mQ4If0Q8[f6!&1{+8\!#IR/2fq!#IO$8]Q5oO2Q5z!#I1/4fsO!&1{=!~w+6fK!#V_'r!#`f'xf6O2S9T!}~3S9!&$P?D!'Hj$!|=$Sf1Q5}Q4LQ4MQ!&1h'Zf!&1hG5}!~b/9!&yJ/fUf7!v#-7fL!v#&aQ5~O2Q6>!v#09fN!v#73A!ua&}!'FE$S9V!uPA~f<!uP-6A!sy,3A!x31OQ11Q!#Cl$!#CY$94Q95Q96Q97Q98Q99Q9;Q9>Q9?Q9A!#:7%KfH!#<km!#<Z$9CQ9DQ9EQ9FQ9GQ9HQ9LQ9MQ9NQ!#5{&f\!#5x&!tT$Lf1!#Pp:\!#5A'f!|%'Gf<fA!#H^g!~XA!%/M2A!y30V!y30j!&Ns$!s^-!#qO?!#o12!s`0!&8Q;!%gd;!$=k-1O5Q4Of!$$=-JQ1KfR!&8L8S!&8L2sO1O1S9W!%C{&18Q9!&/'$f[!&8L55!%nl/!t@'MQ5p!#;{/!&$j6uf3O2S9X!#<L1!si+!s@1!sg4j!s^;!s@2!&8C5w!&8C>9!&4v/!#qm%1MQ60O1S9Y!s4$!tY2!ub1!&6b/3}!sQ1n!tE89!$5r'O3f8f7fC!&5s$f!#;P$4!uM$nO1fV!&5^-!s+$!&5YeSf!&5Y4Tf2!&5Y5o!#E=0ftfoO2S9Z!#7p%q!#Zu$vQ9Z!#E33!%@v$!#7~2[f9!$D$/9[!$D$+1Q16Q5vO!%f-&1!%v<&4O2Q1Qf4!&/]928!w&3@Q1V!%@B$!sL$1f0f4!%wD/^!v',!zT$Q1CO3S9\!#46+3fsO3O1S9]f]f5f4f!zQ'!tc'5!tc%5!%{t&9^!{Y6wf4O2S9_!to8!sC$!to%Q16Q9_O1f5O3S9`O!&3M'!t=+6!t=%6!&2Y<xf5O2S9a!t:8!sC$!t:-aO1f6O!&3h47!t5%7!t5=Y!'_1&!t24!s@$!t2,17fy!sR%f7!&,x,!&6b18C!sp6!%@G$9b!ss,69O1S9cf9O3S9d!ti:|f9O2S9e!tl8|!&5S09eO1S9f!&5V$Q1@Q!&5:6f]!']G&!su,S9!&1'$V!sC%S9h!ui0}!&qa%9if;O!&3H:f~f;O2S9j!tx7p!%3B'9!&,n,6F!&5R/!%m<%!&4e/6gO1S9lf>!zh2?!xB%?!zh+m!u`6a!&5#:!s@%!t4-NO1f?O!&392C!&5J6D!&4v$S9nfAO3Q3}Q!&4`7d!'01$!w+1o!tM&!sC$S9p!t&3E!'0f%9qfBO3S9rO2S9sO2f9Q3}Q9oQ9sfCfAf=f5!tI%9pQ9!$dv$!s~$ef!&%V+Gf1O2S9t!#cH&!s;$!#]B$1Vfff!&%V+9uQ9tQ1Vfg!&%V,df!&%VE9!#OE$7f0fB!sb%212:f0!&%V$!sN$!&$^o!s+$`!#8{A!%xJ$Ri2z2H!#As$zQ9\Q9]Q1@Q!#5$42:!y88Wf4O2Q!#4e&!#S2-Q4Xf4fqO!&G%,4!#Jp$H!s>%O2Q2Hf5fr!#m%/1f6!#Jv$!tG$!#Gr&!#:#-zfuO2S9vQ3AO2Q8BQ9!&0}1S9w!sN%8O2S9!#lq23l!|2%!&ET7[f8!{q:!s@$Q!#4-$!#F?%!&Fy+7ftO3S9y!sr&9w!t4%2OQ11f!$jZ,1N!$%q%!%N6$!#9g&:fz!t8+!'~`6^!'j4&!td4^!&BD09j!'~X4!{?'!~t-1!~t%1!#88,!#50$!#5#'9if1!sm'i2{3OLD!ui${!y?$A!uE,{fvO2!%RD%!uE'9fy!tq+!tA'x!tA%x!tA@x!u09Nf|fwO2!xp$?Q18!}S%!tP'}fxO2!'SS01!&>+&@fz!sB&!wI/a!sg$!#_M+!%EN$!yx&f2Q8gO2Q6]f!#@P3z!s}&B!#^w<!xp'z!$Lb$!s4$f3!$L[$!v?+@p!#uz$!vB1p!$&i&Q!s0$!vH/o!s+$!#5^&9q!sQ%!xUC~!w:%~!#=g<c!#7K$!yo6c!&Er,9nf~!t;'S9{!xw'!&B@$!%84$|2A!#^[$|f1!wK3Af{O!&D3&!wL-b!wL3}!#EG/CQ!$#5&1!$]=1S9|Q!$#+<!wE%|!w8&!t;%;!$Pa$1HQ6o!w:5A!w:+A!vH=e!%lX2!vH+e!&GW6F!sU%!xV'!wn5!$8;,!yh$!$8>/!s8+I!s2'!#|1%5p!$1B$!#V}/6p!#z^$!t~&!#61&8SQ36!#5R18Y!#>^0p!#fK&!uu$E!uu=ifF!uu:!s@$!uu3J!sU%!t,%!uu,!#61+2f!#=_$O3S9!$F3'S!tn%!$p5EG!$p5;6uQ9!$]a/9KQ6u!$Q|/!%/`%3!#fB+!#lK,8|!$LN-6S!#Ki$!}p+!sU$K!}p7J!ve+J!#BK'~!vh6n!&7V&!vh4nf3!vh5O!sU%!t0%!~OBp+01I!tU+I!tU':0!tU6m!%D/4!tU&!s@$!tU3N!sU%!t0%!x?/!~f+!&N$,8tQ8t!vb+3{Q8|!vb-p!%Mt,!tC%!to9p!#gR$!tr9!sC&!tu,9RO1S:!to4!vF+fr!sY$!+Ct$!vS3H!vS+H!{i<p+01Mf<O2S:!tb8!sF+!tb,:!vP&H!t_'!uc;!w$%=O2S:3!t&;N!#Ig0:3!wT0Q1@Q!z,9!sK%!z0:!sC&!z34!s[+p!z6/f0!vT0K!vT+K!vT@Qf@O2S:4!uP;Q!&XU0:4!tE%L!uP,!sz5RfAO2S:5!sz;R!&X:0:5!sz%MO!&\/1p!%N_&!&Td$!#5W<!yU$M!vf:!sC'!vf3S!s[+!t6%!vf-!uH4T!+$-&!uE7UfD!t+5!s;$!t%%PO!#P'/VfE!sU5!s;$!sU%Q!{i5R!u{+R!u{=v!sc%!u{9!sC'!tF3W!s[+!t6%!u{-!t{$X!&V;$!s[1Y!#~x$!v7$O3f~!so+T!ue&!tC$!&A%&Z!sE$O2S:6!s8/T!u=$:6!t'3[p!%9r$O!s:3XO!uI$!#38$!ux&!t2'!sG'S:7!s8/U!t2%7!t2,87O1S:8!t%,\p!%+F$!t%,!wC3W!wC+W!wC={p!%,|%!wC7!sC'!tU&:8!s}%!w2-!u>']p!%+o$!s5/W!tA%!s7$^!uQ$!wX5_!u<+S:9!s=2\!s=%:!uV+!&Wf,!t=+!uV$Z!uV=~!t/+!uV/S:;!uY&!sF'S:<!u\'9!t'%3S:=O2S:>O2f>Q3}Q:;Q:>f!uQ$Yfdf_!#U[$:<Q:=!#U['p!$+R&!s2&af1O2S:?!wh'!s;$`!sG-A!#Ua,:@Q:?!s>&Bf2O2S:A!#9^%~!#UgF:@!#Ug&!u8$g03;HS:B!vP,[O2S:C!vS&[!vS$!ta'!vo'!sE+\!sE%:B!sH&bp+01_!sW+cp+01]O2S:D!u4'E!sP/\O2S:F!sS/`!u^'Q:FQ:EQ:D!sD&dp+01a!#XJ'5p!$6k$!yA3!sM$^!|n1!sa'O1O3!#A|$GO!&d{&e!u#&f2!#q6$!s;$f!t]$O2f1i2}2H!#oo$}i2~2H!#i]$~i302H3pB2130i312!+2~$3!#}H$}f4!+#[%!$#;%f?O5!#Yp&!#hA%::!u,$5Q11!wO%[O!%7;$^!&eU$p!zo$::p!|j$4Q:9!$Jn&1O6!#ZZ$i322G!tF%2i332G!tL$33!$d6G!&Qh$>!#ZlG?!#[:g!tF%!#Ts$[fGf0f1f6O8!v4%!s<%!s+$!#u_'9}!xM&8Q36Q8YO3f5!$wV%!#Go%GO3S:GQ2W!#Wo$Gp+01H!'XO78?f1O6f0!#HW'!vw$HO!']w&3!#}I3:Q1HQ:GO1eO2!tl-!&^q@3!$gX5{!sd-!#y'$|!s+$a!u^%!#44$Nf~fyO!$4H'!#Qe1`!#Qe2{!#Qe/!sZ%Q3DO2Q6!'1u'!#Qo1:H!#Rq'!#V?B:H!%+h%!tN%!t,&!#VR$!#KS&?p!#U]%1Q9{!#Pl0\!s\/18Q2^!xF%Q2`Q6jf1!$0p'9{f!%1T0!vI6!#N'&!w-&401f0fCf3f2O!}A%|!s+$D!sf%f9f1!%#/'!ye3y!w5+9xQ3l!ye08fxO3S:!&%Z&y!#tf/}f;O2S:J!%EW/N!$%i$!#Nb2!&&,$Q1@Q!&x]7`!#N@;`!#N@6A!&[/%>!#Tv8P!#Lu;1Nf|f:O2Q6R!u%+:JQ6K!t{/{!%0p&!#ZV,=O2Q1Qf=!#O#'K!u<6!%{C$!u<7!s@$!u<,3:!#mT$S:L!u65fdf<f{!#u73<!tP%<!#=D63!#ql6!'kl$!tB%92!&~#&!s`%!u553!#gr7!{4$!u2$!tx%!'eL$!#np48m!sd;!$\h':!&_4&8n!&|c$O!#Jf9!$a-&S:N!s{;!sI,O!vs,:NO1S:PfAO3!tw'!t'5F!tb$O!#IL;!$Bs&!vV'IfD!#I>0Hp!$Wm%:Q!zT3!sA'O1S:RfEO!+-t&!s^$Jp!$Iv&!s[1Kp!#SZ&fHO3fA!#|i+!sF%Lp!#O^&S:S!#;b+J!&z63:SfI!&z6&!u<$CO6O1i343SCgpB013!#;$%!#:-50!#:-&!#:T'!#;He!#:z39!#:z+!#9?'I!#9?a212{Q16Q27O1S:TfS!$yB,!&qK>5n!#HM$!$&G%1V!$%V$!&j9=!sU%!+a@$:U!s2%!~h$VO!&#f&!$/x$:WQ:VO2S:XQ!&n+&Q5BQ:UQ:Wf0Q:VQ:V!&jI/:VO4O9Q:U!y2,!$%z$kO3S:Y!#C~&WQ!s2'S:ZQ5H!sx+!s\%:T!yK$hO1O3S:[Q:[!t31[!&m=$!u~$e!vF%!uy+!&m4%tf!&m4@:XQ1EQ:W!ub%!us$\O2S:]Q!&m/-!uv$Q:\f0O7Q:ZQ:Z!tW1Z!&m/,S!&m/3tf!&m/-:]!t=$!{Y$!v/%!ux%!yI&!&m/,!$4_$!s[3!s{&v!&m/;5sQ5t!%Jw56!#Px+!#tc%:^!s2%7!vA$:^!#3$&c!t2&{!&m/;!%IT5!s~$!sX$S:_Q9bO2Q:!'9v&9f!sx&|!&l|M6;Q6<Q6=Q6?Q!&BZ'6AQ!&Ag%!&oG+=O2S:`Q9kO2Q:!':F&9l!#<J->!u>;!&@y/6JQ!&@P%EQ:A!#N7'>!v=%A!wF,!&4j$!t,'C!wQ%!t,3!s+$!%Fj&6QQ6TQ6VQ!&>+0!&=v%!uB'!%Cr$:a!s5+!z{%:a!#6a2E!#e-&!s7,W!#6O$b!tU50127Q6^fg!%BH&!#X#2CfUO2S:cQ:MO2Q:c!}5'PQ16Q8NO!#WS4:aQ:O!th9p!#m`%1Q!tZ,!t<0!ty$S:d!s5+~!u[%d!sq3F!t|$!u^1Ff!#Y41!#Vs-!sC$!s2'p!#;\%!$&`+Y!#:I':R!sx,HfZ!sx/fl!u<,f}!vG+:Q!#;s-!#p8$!#;u4I!tC'1Q6xO!#[$8!&7w&S:e!s8/!ty%:e!sy3Jp!$YI&!s:2G!u+/!t00Jf\O2S:f!#==-D!t,%f!t,3!$[$%!t,&8w!vy;!#=j&!s5/E!v|-!#=j&!t-,9QO1Q7\O!#ZK-!st'Mf_O2S:g!s5'!uF'2S:hQ:g!wl'!tv-Nf`!uf0:BQ!se+Np!'8l%:i!sD%S:j!t$/J!tt+!sl$!sh'hQ:jQ:i!sA&OfaO2S:k!t-,!s>&p!'7^&!s5$!#q;&S:l!t:'m!sP/IO2S:nQ4!sn'1EQ:kQ:nO2Q:mQ:l!sR&!'<l&!z2&4frO!#X-3!#ij$!wa$4lO3f3fsO!#W]&RfdO2f3ft!s8+!#g'&f<f1!sr5Tp!#e%+!s:+ff!vq%!%_t$!sn&!&''&!'nz$!s;&!t0%O2!x3$!s3$WfiO2S:o!s5&X!s\&!ul'!sJ%!tC&S:p!sM'fj!wF,of4pB0131Q:pf5!s1%!#OP%:i352H5pB213!s+$2}!s+$!%g;$~!s>$0p!#Y}-3!#Y}16O5Q:g!#EP2!y@'O!&|3'1!$cE-!xr$!y{%012^f6f0O1Q:1f1foO1O6i362Gp!tF$6O4i372B!#Z3$7i382B!#Z3$8!#DoBi392A!s^%9i3:2A!s^%:!%f3H!&J<O6dQ6efd!%Rf&!sT-v!$OrN!t40!%@]M!s+$SQ1gfR!$Gy%26fR!'&WBQO1eO!%Nr$mi3;3Ppv!x_$;i3<3Nnx!s3$!%Ff$h!s+$ii3=4NE!sM&!#Bf$Hi3>4N!'%v%3>f!%CC>!#HP1i3?6NEfree!sv$?!s<$H!s+$!$Tr$!&y`%!wvH!'%J%!#[G&!#]D'AQ17f[!#:k$!#[Q,!&qF'19Q2@!sA/S:q!sA&2!#Rx,!|~'!s?%!$Yu,!sm-BO1S:r!sZ3fIfY!&q8%:q!&q86:rQ80!$$q-!sj,f0O4fS!&q8880O!&q8=8j!$eM-3f?f^f]!$e1,!&q=-!vY%@!$&b-!#[]&!ww&@!s+$!#[W$!'/t%!$Q1G!'18$p!s+$!+V&$r!s+$t!s+$si3@3GMg!xl$@i3A3MEM!s3$Ai3B2GO!s2$Bi3C2H!s2%Ci3D2CA!z%$Di3E2CF!s2$E!t\%i3F7ch_freei3G9ch_activen1!ts-13F13G!u{%i3H2C!z0$3Hi3I2L!|2$3Ii3J3LNN!s3$Ji3K2LP!s2$Ki3L2L!s>%Lf3f!$b6$4i3M7cl_nexti3N7cl_previ3O!s<$onei3P7cl_self!tZ-4113M13N13O13P!t`'Q1L!t_$!%vs$Ki3R2SC!t@$Ri3S2HB!s2$Si3T1K!s1$T!sO$!#Sa$5i3U1!#67$Ui3V1!#Tk$Vi3W1c!s1$Wi3X2L!sj%Xi3Y2st!s2$Yi3Z<CEIL_RANGE__!tR$Zo").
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
