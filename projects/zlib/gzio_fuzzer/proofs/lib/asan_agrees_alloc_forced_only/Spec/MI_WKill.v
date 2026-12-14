(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WKill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WKill () := KReplay.lz_vm "#%'LC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4Spec6M!s>$4aptrI47Corelib7Numbers7BinNums1Z00!tCu1M!t@,4Init5Logic2eq!t<w8m_maplen!t%pI_Inv2MRK!vZ?1C:!tAl8MI_WKill4KILL;kill_nested!vk:x00!s@83and!sA49Datatypes6option!sH>4prod00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!z:>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!ztu7s_slotsK!wnC1K!wnA1!{]u5hostsC!tF;3fstC56Stdlib6ZArith6BinInt1Z2le!vKu:m_last_idx!udu6sstar!uH?t!uHu;m_sizeclass!#3i?2!sD=8positive!sKI1!sKG3!x'vget_stride!w&<3mul!#;CuUNIT!uGvsize_!x%$!zLu4gend!vF=add!#4:udec_hdrK!#9_:1K!#9_;1C!sA8not!#;b{7hosts_K!v#n7MI_Geom8!t%%okI!zKughdr!#A6ws_groupsK!u&z1I!{Lt8!u$$_ok00!y=|<K!#<P$_some!t4|5gslot!~fu8ish_nes!|U~g_!#=~$!#3s;div!sC=sub!#>`<snd!#?}ugbase!s~vknown!u`<4la!uDw7byte_of!w$=pow!#6[76eq_i!tap!#5U&;!#5U$!w-z!{9$hdr0!#9^9q01C4!v'&9micromega;ZifyClasses7rew_if!vR=4of_N!skB5mkrel!vx87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_div!sP&!sW'!uK;>pow_po!t#'!#O[74True00!sj<:pow!sf&!#Jn<list01I!u/5:ZM!vh,!t#$!y#$!#PR>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A1!#RbC2!t3E3!wj<8B!ul&!sH6!{?-CZ!sT$Checker_sou!xG?bool00K!sFA1!t@A=!t@0C!{7<4fi!#9wv6cnt_of!#Egt2IB!#6\78!#:V$_r!#H't6shadow!#H,y!t'%!u+u7cellval!u,w9cell_read!#]k&!|[&;from_!s2%!#CG;2i!#Puv!wk&K!vg}!#eg|8K!xu&!#49D5!#68H!#7&E4!#=f;7div_mul!#8eE7!#>o75False!z8r!#FW$g_alig!#Gw<6modulo!ywu4rd16!s}vaadd!#`3?!#^tu3rd8!}U<4negb!#JW<eqb!t_u5guard!w{x32!uB=lt!uBv9get!#Y'$!tG=op!#ldu6g_meta!#:Duoptr_!xgym_mem!s~u<get!v+$_rec!xo>e!uJv7testbi!#lGu7m_avail!t$xfreed!#byuarea!#?kv7area!#E:w7s_areas!u&w_check!}Zvc_secre!z4v3ctx!#KSA2!#9D<andb!#Bsm5STree5stree02!zmu2ev0!#Dsu2ev06!s}u<undef_reason03!#H\&7tactics<f_equal_help!#[zBmod!#[z0!#ZjA!#S>6!#Zj:2!#F4C5Psatz06!sOK4!#F_=3Pol!#VaE!sp&!#V@<3nat!sEC1!u|N!#HcE6!#7#umeta!#HZwis_par!$$Ovslot_start'!u-u4one5!s}vtbit!|s+5Lists4List2I!#Rj,!s>%7ListDef3map!tXu3bl!#9Xu4cptr!t{u5b!#u:x6x_pe!#o/w>!z\-_eq!#n/7!#jQ$!$$N89False_!#_^w9g_presen!#ETvs_meta!$,nu8ia!t%v!s>$6NSLOTS!zvvm!#}2za!#ET$!#cOuregion!#aHws_!t'%!y4v;i!z7%k!|@s!s>$4PGSZ!x5vfrontier!u$u5s_ctx!s~u8a_nslot!}<v4o!#92r!{7%a_nex!$-D|4K_c!#Pnu;c_init_don!$Efu>c_mmap!$JW$!z>w@c_free!#YU$hea!}Kv<c!#X7$!#]gyB!t,/!vG%!t3uG!t30are!t8|Bc!t2&!sK$shift!xdx!u?,!xdy!t10t!#]~wB!w[4!#5Du8c_active!#3Awunmap_seq!t+u9c_bounce!v3v5c_seq!#@ct8brkstate!#@ev5c_br!#Mbu7c_usag!y7o8MI_Arith@!$Oh+!x<$d!t3rWFree:guard_tru!$S><8eqb_sp!$_M-!#Y817reflect!#WDv5g_top!z-u5rkind!z'w6r_kindK!u%{!#y?u;round_up_pg!}4vr_le!#~%=leb_!$``o!#U8&9!$[X$_!}Wt!|J$=!|J$17_arith!|M=lt!|MB8BoolSpec!$=\7!#cs75!sOK7!}Hu4g_sc!#Hz{2GO!$nJ8or!#d'xn_list!$0]H5!#aN'4Bool!s'$=andb_true!$JT?6ltb_lt!$0ZE3!sj<?mul_add_distr_!$1OF:!sJ<!$DF$2!sjF1!uK=eqb_!#@Po7MI_Read=!#xd%_!#Z=$!$WF{K!#Dk%!$5Z;!#~C&!zR77and_ind!$SH8or!#aRuKit=!$'M&_refl!#65v!$TP$mem!#T@~MR!yMv9u16_byt!#Fxo!t'+rd8_!$Zf$!t'u8!t#$_a!#n9+!$UM'div?!#w~$plus_full".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zsum_perm l l' : Permutation l l' -> zsum l = zsum l'.
Proof. induction 1; unfold zsum in *; cbn in *; lia. Qed.

Lemma round_up_ge_k x : x <= round_up_pg x.
Proof. unfold round_up_pg. pose proof (proj2 (Z.land_nonneg (-x) (PGSZ - 1)) ltac:(right; unfold PGSZ; lia)). lia. Qed.

Definition gterm (st : mstate) (sc : Z) (bh : aptr * ghdr) : Z :=
  match g_meta (snd bh) with
  | Some m => if m_sizeclass (MR st m) =? sc then cnt_of (MR st m) else 0
  | None => 0
  end.
Lemma gcnt_unfold st sc : gcnt st sc = zsum (map (gterm st sc) (map_to_list (s_groups st))).
Proof. reflexivity. Qed.

Lemma gcnt_delete st st' p h sc :
  s_groups st !! p = Some h -> s_groups st' = delete p (s_groups st) -> s_metas st' = s_metas st ->
  gcnt st sc = gterm st sc (p, h) + gcnt st' sc.
Proof.
  intros Hp HG HM. rewrite !gcnt_unfold, HG.
  rewrite <- (zsum_perm _ _ (Permutation_map (gterm st sc) (map_to_list_delete (s_groups st) p h Hp))). cbn. f_equal.
  f_equal. apply map_ext. intros [b hb]. unfold gterm. cbn. unfold MR, get_meta_rec. rewrite HM. reflexivity.
Qed.

Section KILL.
Variables (X : extras) (st st1 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (g p : aptr) (ai i : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! p = Some (mkGhdr (Some g) ai).
Hypothesis HF : x_fresh X = Some g.
Hypothesis NL : m_next (MR st g) = None.
Hypothesis HO : x_orph X = None.
Hypothesis Hi : 0 <= i <= m_last_idx (MR st g).
Hypothesis HP : x_pend X = Some (fst p, sstart (MR st g) i).
Hypothesis ALL : forall j, 0 <= j <= m_last_idx (MR st g) -> j <> i ->
  tbit (m_avail (MR st g)) j = true \/ tbit (m_freed (MR st g)) j = true.
Let sc := m_sizeclass (MR st g).
Let cnt := m_last_idx (MR st g) + 1.

Hypothesis S1 : exists U, st1 = upd_ctx (fun c => set_usage_map U c) st.
Hypothesis U1 : forall sc', 0 <= sc' < 48 -> usage st1 sc' = if sc' =? sc then usage st sc - cnt else usage st sc'.
Hypothesis U2 : forall sc0 v, c_usage (s_ctx st1) !! sc0 = Some v -> 0 <= sc0 < 48.
Let st' := del_slots p (get_stride (MR st g)) cnt (del_group p st1).
Let nested := m_maplen (MR st g) =? 0.
Let X' := mkX (x_idle X) (g :: x_zomb X) (if nested then Some p else None) (if nested then None else Some (fst p)) None.

Let IR := proj1 INV. Let IA := proj1 (proj2 INV). Let IM := proj1 (proj2 (proj2 INV)). Let IL := proj1 (proj2 (proj2 (proj2 INV))).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))). Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let ISH := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma g_hosts : hosts st p g. Proof. exists ai. exact Hg. Qed.
Lemma GO : group_ok X st LS g p ai. Proof. exact (ig_ok _ _ _ IG _ _ _ Hg). Qed.
Lemma stride_pos : 0 < get_stride (MR st g).
Proof. pose proof (stride_ge _ _ _ IG _ _ g_hosts) as [H _]. unfold UNIT in H. lia. Qed.
Lemma gbase_p : gbase (MR st g) = p. Proof. exact (hosts_gbase _ _ _ IM _ _ g_hosts). Qed.
Lemma slot_g j : slot_start' (MR st g) j = (fst p, snd p + UNIT + get_stride (MR st g) * j).
Proof. rewrite slot_start'_sstart. unfold sstart. rewrite gbase_p. reflexivity. Qed.

Lemma K_metas : s_metas st' = s_metas st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_MR x : MR st' x = MR st x. Proof. unfold MR, get_meta_rec. rewrite K_metas. reflexivity. Qed.
Lemma K_regions : s_regions st' = s_regions st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_shadow : s_shadow st' = s_shadow st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_areas : s_areas st' = s_areas st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_tick : s_tick st' = s_tick st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_next_rid : s_next_rid st' = s_next_rid st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_secret : s_secret st' = s_secret st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_reserved : s_reserved st' = s_reserved st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_groups : s_groups st' = delete p (s_groups st). Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_ctx : s_ctx st' = s_ctx st1. Proof. reflexivity. Qed.

Lemma K_c (P : mctx -> Prop) : (forall c U, P c -> P (set_usage_map U c)) -> P (s_ctx st) -> P (s_ctx st').
Proof. intros HPU H0. rewrite K_ctx. destruct S1 as [U ->]. cbn. apply HPU. exact H0. Qed.
Lemma K_cf :
  c_secret (s_ctx st') = c_secret (s_ctx st) /\ c_init_done (s_ctx st') = c_init_done (s_ctx st)
  /\ c_mmap_counter (s_ctx st') = c_mmap_counter (s_ctx st) /\ c_free_meta_head (s_ctx st') = c_free_meta_head (s_ctx st)
  /\ c_avail_meta (s_ctx st') = c_avail_meta (s_ctx st) /\ c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx st)
  /\ c_avail_meta_area_count (s_ctx st') = c_avail_meta_area_count (s_ctx st) /\ c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx st)
  /\ c_meta_area_head (s_ctx st') = c_meta_area_head (s_ctx st) /\ c_meta_area_tail (s_ctx st') = c_meta_area_tail (s_ctx st)
  /\ c_avail_meta_areas (s_ctx st') = c_avail_meta_areas (s_ctx st) /\ c_active (s_ctx st') = c_active (s_ctx st)
  /\ c_unmap_seq (s_ctx st') = c_unmap_seq (s_ctx st) /\ c_bounces (s_ctx st') = c_bounces (s_ctx st)
  /\ c_seq (s_ctx st') = c_seq (s_ctx st) /\ c_brk (s_ctx st') = c_brk (s_ctx st) /\ c_usage (s_ctx st') = c_usage (s_ctx st1).
Proof. destruct S1 as [U E]. rewrite K_ctx, E. cbn. repeat split; reflexivity. Qed.
Lemma K_usage sc' : usage st' sc' = usage st1 sc'.
Proof. reflexivity. Qed.

Lemma K_get_head h : get_head st' h = get_head st h.
Proof. destruct S1 as [U ->]. destruct h; reflexivity. Qed.
Lemma K_frontier rid r : frontier st' rid r = frontier st rid r.
Proof. unfold frontier. rewrite K_ctx. destruct S1 as [U ->]. reflexivity. Qed.

Definition gslot (s : aptr) : Prop := exists j, 0 <= j < cnt /\ s = slot_start' (MR st g) j.
Lemma K_slots s : s_slots st' !! s = s_slots st !! s /\ ~ gslot s \/ s_slots st' !! s = None /\ gslot s.
Proof.
  pose proof stride_pos as SP. pose proof (g_li _ _ _ _ _ _ GO) as LI.
  unfold st'. rewrite lookup_del_slots; [| unfold cnt; lia| exact SP].
  replace (s_slots (del_group p st1)) with (s_slots st) by (destruct S1 as [U ->]; reflexivity).
  set (d := snd s - snd p - UNIT).
  destruct ((fst s =? fst p)%N && (0 <=? d) && (d mod get_stride (MR st g) =? 0) && (d / get_stride (MR st g) <? cnt)) eqn:E.
  - right. split; [reflexivity|]. apply Bool.andb_true_iff in E as [E E4]. apply Bool.andb_true_iff in E as [E E3]. apply Bool.andb_true_iff in E as [E1 E2].
    apply N.eqb_eq in E1. apply Z.leb_le in E2. apply Z.eqb_eq in E3. apply Z.ltb_lt in E4.
    exists (d / get_stride (MR st g)). split; [split; [apply Z.div_pos; lia| exact E4]|].
    rewrite slot_g. pose proof (Z.div_mod d (get_stride (MR st g)) ltac:(lia)) as DM. rewrite E3, Z.add_0_r in DM.
    destruct s as [sr so]. cbn in E1, d |- *. subst sr. f_equal. unfold d in DM. lia.
  - left. split; [reflexivity|]. intros (j & Hj & Es). rewrite slot_g in Es. subst s. cbn in d.
    assert (Ed : d = get_stride (MR st g) * j) by (unfold d; lia).
    rewrite N.eqb_refl in E. cbn in E.
    assert (E2 : (0 <=? d) = true) by (apply Z.leb_le; rewrite Ed; nia). rewrite E2 in E. cbn in E.
    assert (E3 : (d mod get_stride (MR st g) =? 0) = true) by (apply Z.eqb_eq; rewrite Ed, Z.mul_comm; apply Z_mod_mult).
    rewrite E3 in E. cbn in E.
    assert (E4 : (d / get_stride (MR st g) <? cnt) = true) by (apply Z.ltb_lt; rewrite Ed, Z.mul_comm, Z_div_mult by lia; lia).
    rewrite E4 in E. discriminate.
Qed.
Lemma K_slots_other s : ~ gslot s -> s_slots st' !! s = s_slots st !! s.
Proof. intros NG. destruct (K_slots s) as [[E _]|[_ G]]; [exact E| tauto]. Qed.

Lemma K_slots_some s v : s_slots st' !! s = Some v -> s_slots st !! s = Some v /\ ~ gslot s.
Proof. intros H. destruct (K_slots s) as [[E NG]|[E G]]; [rewrite <- E; auto| congruence]. Qed.

Lemma none_of {A} (o : option A) : (o <> None -> False) -> o = None.
Proof. destruct o; [intros H; exfalso; apply H; discriminate| reflexivity]. Qed.

Lemma g_slot_free j : 0 <= j <= m_last_idx (MR st g) ->
  ~ In (fst p, sstart (MR st g) j) (map bslot BL) /\ s_groups st !! (fst p, sstart (MR st g) j) = None
  /\ (x_pend X = Some (fst p, sstart (MR st g) j) -> j = i).
Proof.
  intros Hj. pose proof (is_part _ _ _ IS _ _ _ j Hg Hj) as P. cbn zeta in P. rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts) in P. unfold one5 in P.
  destruct P as (_ & nAB & nAC & nAD & nAE & nBC & nBD & nBE & nCD & nCE & nDE).
  assert (PJ : x_pend X = Some (fst p, sstart (MR st g) j) -> j = i).
  { intros HPj. rewrite HP in HPj. inversion HPj.
    destruct (Z.lt_total j i) as [LT|[E|LT]]; [| exact E|]; exfalso.
    - pose proof (sstart_lt _ _ _ IG _ _ j i g_hosts LT). pose proof stride_pos. lia.
    - pose proof (sstart_lt _ _ _ IG _ _ i j g_hosts LT). pose proof stride_pos. lia. }
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite HP in *. split; [intros C; apply nCE; auto|]. split; [| auto]. apply none_of. intros Hh. apply nDE. auto.
  - destruct (ALL j Hj NE) as [A|B].
    + split; [intros C; exact (nAC (conj A C))|]. split; [| exact PJ]. apply none_of. intros Hh. exact (nAD (conj A Hh)).
    + split; [intros C; exact (nBC (conj B C))|]. split; [| exact PJ]. apply none_of. intros Hh. exact (nBD (conj B Hh)).
Qed.
Lemma g_slot_free' j : 0 <= j <= m_last_idx (MR st g) ->
  ~ In (slot_start' (MR st g) j) (map bslot BL) /\ s_groups st !! (slot_start' (MR st g) j) = None.
Proof. intros Hj. rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts). destruct (g_slot_free j Hj) as (A & B & _). auto. Qed.

Lemma gslot_range s : gslot s -> exists j, 0 <= j <= m_last_idx (MR st g) /\ s = slot_start' (MR st g) j.
Proof. intros (j & Hj & E). exists j. unfold cnt in Hj. split; [lia| exact E]. Qed.

Lemma other_slot_not_g m b j : hosts st b m -> m <> g -> 0 <= j <= m_last_idx (MR st m) -> ~ gslot (slot_start' (MR st m) j).
Proof.
  intros Hm NE Hj G. destruct (gslot_range _ G) as (j' & Hj' & E).
  destruct (slot_key_inj _ _ _ IS _ _ _ _ _ _ Hm g_hosts Hj Hj' E) as [Em _]. exact (NE Em).
Qed.
Lemma entry_not_g s m j : s_slots st !! s = Some (m, j) -> m <> g -> ~ gslot s.
Proof.
  intros Hs NE. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hj & ->). exact (other_slot_not_g m b j Hb NE Hj).
Qed.

Lemma entry_g_gslot s j : s_slots st !! s = Some (g, j) -> gslot s.
Proof.
  intros Hs. destruct (is_valid _ _ _ IS _ _ _ Hs) as (_ & Hj & ->). exists j. unfold cnt. split; [lia| reflexivity].
Qed.

Lemma hosts_K b m : hosts st' b m <-> hosts st b m /\ b <> p.
Proof.
  unfold hosts. rewrite K_groups. split.
  - intros [a H]. apply lookup_delete_Some in H as [NE H]. split; [exists a; exact H| congruence].
  - intros [[a H] NE]. exists a. rewrite lookup_delete_ne by congruence. exact H.
Qed.

Lemma live_K m : live_group st m -> m <> g -> live_group st' m.
Proof.
  intros [b Hb] NE. exists b. apply hosts_K. split; [exact Hb|]. intros ->. exact (NE (hosts_fun _ _ _ _ Hb g_hosts)).
Qed.
Lemma g_unlisted_K h : ~ In g (LS h).
Proof. exact (lists_notin st LS (old_lists _ _ _ _ _ INV) g NL h). Qed.

Lemma p_not_gslot : ~ gslot p.
Proof.
  intros (j & Hj & E). rewrite slot_g in E. pose proof stride_pos.
  assert (snd p = snd p + UNIT + get_stride (MR st g) * j) by (rewrite E at 1; reflexivity). unfold UNIT in *. nia.
Qed.
Lemma slots_pos s m j : s_slots st !! s = Some (m, j) -> 0 < snd s.
Proof.
  intros Hs. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hj & ->). rewrite (slot_start'_eq _ _ _ IM _ _ _ Hb). cbn.
  pose proof (sstart0 _ _ _ IM _ _ Hb). pose proof (sstart_mono _ _ _ IG _ _ 0 j Hb ltac:(lia)).
  destruct (hosts_ok _ _ _ IG _ _ Hb) as (a & _ & GOm). pose proof (g_align _ _ _ _ _ _ GOm) as [A _]. unfold UNIT in *. lia.
Qed.

Lemma top_region_empty b h : m_maplen (MR st g) <> 0 -> s_groups st !! b = Some h -> fst b = fst p -> b = p.
Proof.
  intros Hml Hb Hf. destruct (im_hdr _ _ _ IM _ _ Hb) as (m & Em & Hmem & _).
  assert (Hm : hosts st b m) by (destruct h as [hm ha]; cbn in Em; subst hm; exists ha; exact Hb).
  destruct (aptr_eq_dec m g) as [->|NE]; [exact (hosts_inj _ _ _ IM _ _ _ Hm g_hosts)|]. exfalso.
  destruct (Z.eq_dec (m_maplen (MR st m)) 0) as [Hml'|Hml'].
  - destruct (@top_chain _ _ _ _ IM IG IS m b Hm Hml') as (t & j & c & bt & Ha & Ht & Htop & Hft).
    assert (t = g) by (apply (@top_unique _ _ _ IG t g bt p Ht g_hosts Htop Hml); congruence). subst t.
    destruct (@anc_hostslot _ _ _ _ IM IG IS m g j c Ha) as (bp & Hp & Hsl).
    pose proof (hosts_inj _ _ _ IM _ _ _ Hp g_hosts). subst bp.
    destruct (@anc_facts _ _ _ _ IM IG IS m g j c Ha) as (bm' & bp' & _ & _ & _ & Hj & _).
    destruct (g_slot_free j Hj) as (_ & N & _). exact (Hsl N).
  - apply NE. apply (@top_unique _ _ _ IG m g b p Hm g_hosts Hml' Hml Hf).
Qed.

Lemma gcnt_K sc' : gcnt st sc' = (if sc =? sc' then cnt else 0) + gcnt st' sc'.
Proof.
  rewrite (gcnt_delete st st' p _ sc' Hg K_groups K_metas). unfold gterm. cbn. fold sc. fold cnt. reflexivity.
Qed.

Theorem INVL_kill : INVL X' st' L BL LS.
Proof.
  pose proof GO as GOg. pose proof g_hosts as Hgh.
  assert (NGm : forall b m, hosts st b m -> m <> g -> b <> p).
  { intros b m Hm NE ->. exact (NE (hosts_fun _ _ _ _ Hm g_hosts)). }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  -   destruct IR; constructor; rewrite ?K_regions, ?K_next_rid, ?K_reserved; try assumption.
    + eapply Permutation_trans; [exact ir_metas|]. erewrite map_ext; [apply Permutation_refl|]. intros [rid r]; cbn. rewrite K_frontier. reflexivity.
    + intros rid r H1 H2. rewrite K_frontier. exact (ir_metalen rid r H1 H2).
    + intros rid r H1 H2. rewrite K_frontier. exact (ir_brkfront rid r H1 H2).
    + apply (K_c (fun c => 0 <= c_meta_alloc_shift c /\ (c_meta_alloc_shift c = 0 \/ exists rid r, s_regions st !! rid = Some r /\ r_kind r = RKMeta /\ r_len r = 2 ^ c_meta_alloc_shift c * PGSZ))); [intros c U H; exact H| exact ir_shift].
    + apply (K_c (fun c => match c_brk c with
                           | BrkUntried => ld_brk L = BPUntried /\ forall rid r, s_regions st !! rid = Some r -> r_kind r <> RKBrk
                           | BrkDead => ld_brk L = BPDead
                           | BrkLive rid off => ld_brk L = BPLive /\ exists r, s_regions st !! rid = Some r /\ r_kind r = RKBrk /\ r_len r = off end));
        [intros c U H; exact H| exact ir_brk].
    + apply (K_c (fun c => 0 <= c_avail_meta_area_count c /\
        (0 < c_avail_meta_area_count c -> c_avail_meta_areas c <> None) /\
        (forall rid off, c_avail_meta_areas c = Some (rid, off) -> exists r, s_regions st !! rid = Some r /\ is_metakind r /\ PGSZ <= off /\ off mod PGSZ = 0
           /\ off + c_avail_meta_area_count c * PGSZ = r_len r /\ (0 < c_avail_meta_area_count c -> r_kind r = RKMeta))));
        [intros c U H; exact H| exact ir_cursor].
    + intros rid Ho. unfold X' in Ho. cbn in Ho. unfold nested in Ho. destruct (Z.eqb_spec (m_maplen (MR st g)) 0) as [E|NE]; [discriminate|].
      inversion Ho. subst rid. destruct (g_top _ _ _ _ _ _ GOg NE) as (H0 & r & Hr & Hk & _). exists r. split; [exact Hr|]. split; [exact Hk|].
      intros b Hb. rewrite K_groups. destruct (aptr_eq_dec b p) as [->|NEb]; [apply lookup_delete_eq|]. rewrite lookup_delete_ne by congruence.
      destruct (s_groups st !! b) eqn:Eb; [| reflexivity]. exfalso. exact (NEb (top_region_empty b _ NE Eb Hb)).
  -   destruct K_cf as (cf1 & cf2 & cf3 & cf4 & cf5 & cf6 & cf7 & cf8 & cf9 & cf10 & cf11 & cf12 & cf13 & cf14 & cf15 & cf16 & cf17).
    destruct IA; constructor; rewrite ?K_regions, ?K_areas, ?K_secret, ?K_metas, ?cf1, ?cf2, ?cf3, ?cf4, ?cf5, ?cf6, ?cf7, ?cf8, ?cf9, ?cf10, ?cf11, ?cf12, ?cf13, ?cf14, ?cf15, ?cf16, ?cf17; try assumption.
    + intros a ar Ha. destruct (ia_areas a ar Ha) as ((r & ? & ? & ? & ? & ?) & ? & ? & ?). split; [| auto]. exists r. rewrite K_frontier. auto.
    + intros sc' Hsc'. rewrite K_usage, (U1 sc' Hsc').
      pose proof (gcnt_K sc') as GK. rewrite <- (ia_usage sc' Hsc') in GK. rewrite Z.eqb_sym in GK.
      destruct (Z.eqb_spec sc' sc) as [E|NE]; [rewrite <- E; lia| lia].
  -   destruct IM as [M1 M2 M3 M4 M5] eqn:EIM; constructor; rewrite ?K_MR.
    + intros m Hm. rewrite !K_MR. apply M1. rewrite <- (K_MR m). exact Hm.
    + intros m b Hm. rewrite K_MR in Hm. destruct (aptr_eq_dec m g) as [->|NE]; [right; left; reflexivity|].
      destruct (M2 m b Hm) as [H|H]; [left| right; right; exact H]. apply hosts_K. split; [exact H|]. exact (NGm b m H NE).
    + intros b h Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NE Hb]. destruct (M3 b h Hb) as (m & ? & ? & ?). exists m. rewrite !K_MR. auto.
    + intros m Hm. rewrite K_metas. exact (M4 m Hm).
    + intros z Hz. rewrite !K_MR, K_groups. cbn in Hz. destruct Hz as [<-|Hz].
      * split; [intros [h Hh]; exact (g_unlisted_K h Hh)|]. split; [exact NL|].
        split; [exact (proj2 (il_link _ _ IL g) NL)|].
        exists p. split; [exact (hosts_mem _ _ _ IM _ _ g_hosts)| apply lookup_delete_eq].
      * destruct (M5 z Hz) as (A1 & A2 & A3 & b & A4 & A5). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        exists b. split; [exact A4|]. destruct (aptr_eq_dec b p) as [->|NE]; [apply lookup_delete_eq| rewrite lookup_delete_ne by congruence; exact A5].
  -   destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9] eqn:EIL; constructor; try assumption.
    + intros h. rewrite K_get_head. apply L1.
    + intros h. apply (dll_ext_metas st st' K_metas). apply L2.
    + intros m. rewrite !K_MR. apply L5.
    + intros m Hm. rewrite !K_MR. apply L6. exact Hm.
    + intros sc0 m Hm. destruct (L7 sc0 m Hm) as (A1 & A2 & A3). rewrite K_MR. split; [exact A1|]. split; [| exact A3].
      apply live_K; [exact A2|]. intros ->. exact (g_unlisted_K _ Hm).
  -   destruct IG as [G1 G2 G3 G4 G5] eqn:EIG. constructor.
    + intros m b aim Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NEb Hb]. pose proof (G1 m b aim Hb) as GOm.
      assert (NEm : m <> g) by (intros ->; apply NEb; symmetry; exact (hosts_inj _ _ _ IM _ _ _ (ex_intro _ aim Hb) g_hosts)).
      assert (NF : x_fresh X <> Some m) by (rewrite HF; congruence).
      destruct GOm; constructor; rewrite ?K_MR, ?K_metas, ?K_regions; try assumption.
      * intros _. exact (g_partial NF).
      * intros _. exact (g_unlisted NF).
      * intros _. exact (g_rest NF).
      * intros _. exact (g_under NF).
      * intros Hml. destruct (g_nest Hml) as (pm & i' & Hs & REST). exists pm, i'. rewrite !K_MR. split; [| exact REST].
        rewrite K_slots_other; [exact Hs|]. apply (entry_not_g _ _ _ Hs). intros ->.
        destruct (is_valid _ _ _ IS _ _ _ Hs) as (_ & Hi' & Eb).
        destruct (g_slot_free' i' Hi') as [_ N]. rewrite <- Eb, Hb in N. discriminate.
    + intros b aim Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [_ Hb]. exact (G2 b aim Hb).
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2. rewrite K_groups in H1, H2. apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
      rewrite !K_MR. eapply G3; eassumption.
    + intros rid r Hr Hk Ho. rewrite K_regions in Hr. destruct (G4 rid r Hr Hk ltac:(rewrite HO; discriminate)) as (m & Hm & Hml). exists m. rewrite K_MR. split; [| exact Hml].
      apply hosts_K. split; [exact Hm|]. intros E.
      assert (Em : m = g) by (apply (hosts_fun st p); [rewrite <- E; exact Hm| exact g_hosts]). subst m.
      unfold X' in Ho. cbn in Ho. unfold nested in Ho. rewrite (proj2 (Z.eqb_neq _ _) Hml) in Ho. apply Ho. rewrite <- E. reflexivity.
    + intros b h Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [_ Hb]. rewrite K_regions. exact (G5 b h Hb).
  -   destruct IS as [S1' S2 S3 S4 S5 S6] eqn:EIS. constructor.
    + intros s m j Hs. destruct (K_slots_some _ _ Hs) as [Hs0 NG]. destruct (S1' s m j Hs0) as (Hl & Hj & Es). rewrite !K_MR.
      assert (NEm : m <> g) by (intros ->; exact (NG (entry_g_gslot _ _ Hs0))).
      split; [exact (live_K m Hl NEm)|]. auto.
    + intros b m j Hb Hj. rewrite K_MR in Hj |- *. apply hosts_K in Hb as [Hb NEb].
      assert (NEm : m <> g) by (intros ->; exact (NEb (hosts_inj _ _ _ IM _ _ _ Hb g_hosts))).
      rewrite K_slots_other; [exact (S2 b m j Hb Hj)|]. exact (other_slot_not_g m b j Hb NEm Hj).
    + intros b m aim j Hb Hj. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NEb Hb]. rewrite K_MR in Hj. rewrite !K_MR, K_groups. unfold X'. cbn [x_pend].
      assert (Hbm : hosts st b m) by (exists aim; exact Hb).
      assert (NEm : m <> g) by (intros ->; apply NEb; symmetry; exact (hosts_inj _ _ _ IM _ _ _ Hbm g_hosts)).
      pose proof (S3 b m aim j Hb Hj) as P. cbn zeta in P |- *.
      set (s := slot_start' (MR st m) j) in *.
      assert (OP : ~ (x_pend X = Some s)).
      { rewrite HP. intros E. apply (other_slot_not_g m b j Hbm NEm Hj). exists i. split; [unfold cnt; lia|].
        rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts). apply (inj Some) in E. rewrite E. reflexivity. }
      unfold one5 in P |- *.
      destruct P as (P0 & nAB & nAC & nAD & nAE & nBC & nBD & nBE & nCD & nCE & nDE).
      destruct (aptr_eq_dec s p) as [Esp|NEsp].
      * assert (Hn : nested = true).
        { unfold nested. apply Z.eqb_eq. destruct (Z.eq_dec (m_maplen (MR st g)) 0) as [E|NE]; [exact E|]. exfalso.
          destruct (g_top _ _ _ _ _ _ GOg NE) as [H0 _]. pose proof (slots_pos s m j (S2 b m j Hbm Hj)) as SP. rewrite Esp in SP. lia. }
        rewrite Hn. rewrite Esp in *. rewrite lookup_delete_eq.
        assert (D : s_groups st !! p <> None) by (rewrite Hg; discriminate).
        assert (nA : ~ tbit (m_avail (MR st m)) j = true) by (intros A; exact (nAD (conj A D))).
        assert (nB : ~ tbit (m_freed (MR st m)) j = true) by (intros B; exact (nBD (conj B D))).
        assert (nC : ~ In p (map bslot BL)) by (intros C; exact (nCD (conj C D))).
        clear - nA nB nC. assert (NN : ~ (@None ghdr <> None)) by (intros H; apply H; reflexivity). tauto.
      * rewrite lookup_delete_ne by congruence.
        assert (NP' : ~ ((if nested then Some p else None) = Some s)) by (destruct nested; [intros E; inversion E; congruence| discriminate]).
        revert P0 nAB nAC nAD nAE nBC nBD nBE nCD nCE nDE OP NP'. clear.
        generalize (tbit (m_avail (MR st m)) j = true) (tbit (m_freed (MR st m)) j = true) (In s (map bslot BL)) (s_groups st !! s <> None).
        generalize ((if nested then Some p else None) = Some s) (x_pend X = Some s). intros. tauto.
    + intros s Hs. unfold X' in Hs. cbn [x_pend] in Hs. unfold nested in Hs. destruct (Z.eqb_spec (m_maplen (MR st g)) 0) as [Hml|Hml]; [| discriminate]. inversion Hs. subst s.
      destruct (g_nest _ _ _ _ _ _ GOg Hml) as (pm & ip & Hs0 & _). rewrite K_slots_other; [rewrite Hs0; discriminate| exact p_not_gslot].
    + exact S5.
    + intros k Hk. destruct (S6 k Hk) as (m & j & Hs & REST). exists m, j. rewrite K_MR. split; [| exact REST].
      rewrite K_slots_other; [exact Hs|]. intros G. destruct (gslot_range _ G) as (j' & Hj' & E).
      destruct (g_slot_free' j' Hj') as [NB _]. apply NB. rewrite <- E. apply in_map_iff. exists k. auto.
  -   destruct ISH as [D1 D2 D3 D4 D5 D6] eqn:EISH.
    assert (KN : forall q v, known st q v -> known st' q v).
    { intros q v. unfold known, SHd, get_shadow. rewrite K_shadow. exact (fun H => H). }
    assert (UN : forall q, unknown st q -> unknown st' q).
    { intros q. unfold unknown, SHd, get_shadow. rewrite K_shadow. exact (fun H => H). }
    constructor.
    + intros rid sh Hsh. rewrite K_shadow in Hsh. rewrite K_regions. exact (D1 rid sh Hsh).
    + intros rid sh Hsh. rewrite K_shadow in Hsh. rewrite K_tick. exact (D2 rid sh Hsh).
    + intros b m j Hb Hj. apply hosts_K in Hb as [Hb _]. rewrite K_MR in Hj |- *. apply KN. exact (D3 b m j Hb Hj).
    + intros b m o Hb Ho. apply hosts_K in Hb as [Hb _]. apply UN. exact (D4 b m o Hb Ho).
    + intros b m pm j Hb Hml Hs. apply hosts_K in Hb as [Hb _]. rewrite K_MR in Hml. destruct (K_slots_some _ _ Hs) as [Hs0 _]. rewrite !K_MR.
      destruct (D5 b m pm j Hb Hml Hs0) as ((v3 & K3 & E3 & R3) & K2 & K1 & Q). cbn zeta.
      split; [exists v3; auto|]. auto.
    + intros k m j Hk Hs. destruct (K_slots_some _ _ Hs) as [Hs0 _]. rewrite !K_MR. pose proof (D6 k m j Hk Hs0) as B. cbn zeta in B |- *.
      destruct B as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact A5|]. split.
      * intros Hres. destruct (A6 Hres) as (B1 & B2 & B3 & B4 & B5 & B6). repeat split; auto.
      * split; [intros Hres; apply KN; apply A7; exact Hres|]. intros a Ha. apply UN. apply A8. exact Ha.
Qed.

Lemma kill_top : m_maplen (MR st g) <> 0 ->
  exists r, snd p = 0 /\ s_regions st' !! (fst p) = Some r /\ r_kind r = RKGroup
    /\ m_maplen (MR st g) * 4096 = round_up_pg (r_len r) /\ 0 < m_maplen (MR st g) * 4096.
Proof.
  intros Hml. destruct (g_top _ _ _ _ _ _ GO Hml) as (H0 & r & Hr & Hk & E & _). exists r. rewrite K_regions.
  pose proof (ir_shape _ _ _ IR _ _ Hr) as (_ & _ & L0 & _). pose proof (round_up_ge_k (r_len r)). repeat split; auto. lia.
Qed.

Lemma kill_nested : m_maplen (MR st g) = 0 ->
  exists pm ip bpm, s_slots st' !! p = Some (pm, ip) /\ hosts st' bpm pm /\ fst bpm = fst p
    /\ 0 <= ip <= m_last_idx (MR st pm) /\ p = (fst bpm, sstart (MR st pm) ip)
    /\ m_sizeclass (MR st g) < m_sizeclass (MR st pm) < 48
    /\ get_stride (MR st pm) = UNIT * size_class (m_sizeclass (MR st pm))
    /\ gend (MR st g) <= sstart (MR st pm) ip + get_stride (MR st pm).
Proof.
  intros Hml. destruct (g_nest _ _ _ _ _ _ GO Hml) as (pm & ip & Hs & Hf & He & Hsc & Hstr).
  destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bpm Hpm] & Hip & Ep).
  exists pm, ip, bpm.
  assert (NE : pm <> g) by (intros ->; lia).
  split; [rewrite K_slots_other; [exact Hs| exact p_not_gslot]|].
  split; [apply hosts_K; split; [exact Hpm|]; intros ->; exact (NE (hosts_fun _ _ _ _ Hpm g_hosts))|].
  rewrite (slot_start'_eq _ _ _ IM _ _ _ Hpm) in Ep.
  split; [rewrite Ep; reflexivity|]. repeat split; auto; lia.
Qed.

Lemma dec_hdr_eq {T} (k : aptr -> Z -> M T) bail :
  m_maplen (MR st g) = 0 ->
  exists pm ip bpm, dec_hdr st' p k bail = k pm ip
    /\ s_slots st' !! p = Some (pm, ip) /\ hosts st' bpm pm /\ fst bpm = fst p
    /\ 0 <= ip <= m_last_idx (MR st pm) /\ p = (fst bpm, sstart (MR st pm) ip)
    /\ m_sizeclass (MR st g) < m_sizeclass (MR st pm) < 48.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MI_WKill ()) [] "#0gdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p200g0000S10g001GS11g001eS12f2O1pB1000!s+%Q12f1O1g0039S13Q!sP$3SS14g004nS15p,2stp,1gO2S16O1S17g006CS18O3S19g006af0!sj$8FS1:Q10!s%$:Q11!s%$!s8&g008`S1;Q13g009;S1<g009]S1=!sG$1O2S1>O1S1?g00:=S1@!s>$>g00:QS1A!sj%:eg00;CS1Bg00;aS1C!u'%<:S1DO4S1Eg00<SQ1BQ1Cg00=4S1F!tV$Dg00=RS1GO6S1HQ1>O4S1Ig00>0S1J!t:$EQ!s?+Kp,1pg00>IS1Lp,3st'O1O6S1Mg00?cS1N!ti%@ES1O!u7%f2f1O4O2O3S1PQ1;g00@eS1Q!sd%f0f!s@$RQ!uz$Q!u7$B=S1!tz%1f0O3S1TQ!s6'p,1pO3S1UO3S1V!s[$;g00BZS1WQ18f!vN$XQ1Wf1g00C6S1YQ!wu&f2O2S1ZO1O!s/$[!t@'0p,1pQ1O!t/%Q1Tg00DSS1\Q1Z!sv%]O4O3S1^!t=+ElS1_g00FHS1`Q!xo%aQ1`Q1ZO1S1bO2Q1_Q1bg00GfS1cg00HDS1dQ!s%'g00HiS1eg00INS1fO1O1S1gO1S1hO1!s4%i!tv%j!tv'1g00J3S1k!t4&lg00KPS1mg00KmS1ng00MDS1oQ1b!u[$3Q1Wg00NaS1p!ts&qg00P8S1rQ1]Q1lO2!s$3i203bpmpB0120O2i212ip!s4$!v$$si222!sE&2S1tO2!{0'tQ!{K=!u8'2f8!{x$PUS1uf8!xp%p,1pf7f6O5f7!yB$!u/$;Q!yC$Q!y/&!xX%!wy%^Q1j!u#,S1vO2!t}'!tw'!tn%O2f!tL%s!ta=?Q1MQ!zt$Q!zo+3!zo'!sK$!zg,3!s8&!z5&Q!y~&Q!yy-3O2S1w!yy%!yv<Q1\Q1w!yq%xO4!s|&;!yI$!y\%wO1S1y!y\&yQ!xy%!xv+Q1k!sI&zQ1mQ1nQ1oQ1y!xb+Q1qQ1rQ1xQ1z!xP5!vJ1!w|H<O1Q1uf<!ww-;f:O5f;!ww,!wLB!w@I5!w@:5!w@E5O2S1{!w@G{!w@%|!w@8{O1S1}!w@&}!w@8!sI$~!w@-}!w@4|Q1~!w@=!v%H6f2!v%86!v%3WQ18f2O2S20Q1Wf2!v3/6O2S21!v3F21!si%2!v3721O1S23!v3%23!v37!sI%4!v3,23!v3322Q24!v3;!zEH@!zE%@!zE-?f>O5f?!zEL!w9@8f4!w988!w984O2S25Q1Wf4!w9/8O2S26!w9G6!si%7!w986O1S28!w9&8!w98!sI$9!w9-8!w947Q29!w95!uz?9f5!uz61f9!s8&3!u:$!#=3&1O3S2:Q1UO3S2;!v=05O2S2<Q1Wf5!v=/9O2S2=!v=@2:!v=$=!si%>!v=8=O1S2?!v=&?!v=8!sI$@!v=-?!v=4>Q2@!v;5!zHFD!zH%D!zH-CfBO5fC!zHL!wF:;f7!wF64f<!wF84O3S2A!wF$!wC0!zC$BQ1Wf8!wC/<O2S2C!wCAA!wC$C!si%D!wC8CO1S2E!wC&E!wC8!sI$F!wC-E!wC4DQ2FO!zX7!uk'5f=!uk85O3S2G!uk59O2Q1Wf9!uh/=O2S2H!uhAG!uh$H!zY%I!uh8HO1S2J!uh&J!uh8!sI$K!uh-J!uh4IQ2KO!z'UH!z'%H!z'-GfFO5fG!z'L!vq'7f?!vq88O3S2L!vq5!yG$MQ1Wf<!vt/@O2S2N!vtAL!vt$N!si%O!vt8NO1S2P!vt&P!vt8!sI$Q!vt-P!vt4OQ2Q!y\6!uW19O3S2R!uW5=!yJ%=!uT/AO2S2S!uTAR!uT$S!yv%T!uT8SO1S2U!uT&U!uT8!sI$V!uT-U!uT4TQ2V!yHTL!yH%L!yH-KfJO5fK!#4MN!v]-;O3!vZ5!xt$WQ1Wf@!v]/DO2S2X!#;G@!s~'<O3!vg$X!ss%Y!vg8XO1S2Z!vg&Z!vg8!sI$[!vg-Z!vg4YQ2[!y;4!uA'A!xu%A!u>/EO2S2\!u>I=!u>&\!yS%]!u>8\O1S2^!u>&^!u>8!sI$_!u>-^!u>4]Q2_!x}RP!x}%P!x}-OfNO5fO!x}L!vG'CO2S2`Q1WfC!vJ/GO2!vGI@!vG%!s^'HO2S2a!yI%b!vS8aO1S2c!vS&c!vS8!sI$d!vS-c!vS4bQ2dO!~~4!ts;A!ts1IO2S2e!x~%f!ts8eO1S2g!ts&g!ts8!sI$h!ts-g!ts4fQ2h!xFPT!xF%T!xF-SfRO5fS!~EO!u|;CO3S2i!v#/KO2!xX$!#MN6!sI&LO2S2jO1S2k!v,&k!v,8!sI$l!v,-k!v,31\Q2jfHO2Q2lO!}j2!tD3MO2S2mO1S2n!tD&n!tD8!sI$o!tD-n!tD7mfIO2Q2o!wPNX!wP%X!wP-WfVO5fW!|pO!uM3OO2O1S2p!uJ&p!#QD7!sR&PO2S2qO1S2r!#QP,`Q2qO1!u[7qfLO2Q2r!{x1!sy0QO2S2sO1S2t!sy1s!sy9sfMO2Q2t!vTL\!vT%\!vT-[fZO5S2uf[!{%O!u,0SO2S2vO1!u&1v!u&8!sZ'TO2S2wfPO2!y>$!#Z_%g00QoS2x!u@E_!u@%_!u@-^f]O5f^!u=FfUQ2x!t%<^!t%%^!t%-]f\O5f]fW!#^k,!#Jm9W!#YG9W!s8&!#YG=WO2S2y!#7}@!#R#$y!tV$!~t'!#5l'yO1S2z!z{&z!z{&!s$/!v,1fQQ!w1,!ut']!ut%]!ut-\f[O5f\fVfR!utCVfR!ut8V!ut3WQ18fRO2Q1WfR!u{/VO2S2!#\DF2{!t]$!u{4{O1S2|!u{&|!u{<fMg00RIS2}!|&-!{m$UfQ!u]CUfQ!#k#%2~!u`0MfUO3S3!vn+!#CX,MO3S31!#Th$3!#AC0QO2S33Q1WfQ!v%/UO2S34O1O2S35O2S36!v/:31Q1\Q34!u/$4O3S37!v2034O1S38O2S39Q1_Q3!#X,$S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2fEQ30!y4-!#W@+0!xM,2st!|~$3g00RdS3@!tm%f2p,1pO3O!}%$1000S3A!sZ/!sk%!sU+1!sU,!t7,!s~$S3B!#s$%3B!sg/3f2!sg/3!t>3g00S=!t5$2f1n20010!s#$12!s-%0i231!#jt$3i241b!s1$4!uf&3ApB1123!s+$4f0fO!~6$!um0O!~1$!tP+O!u9/!sL,PfX!sL/P!sL'!z3&`!||%`!||-_f^O5f_fYfUO2O3!#P[%2stfRfZ!sr/S!sr'g00T^p,1X!sM$p,2LSp,2IGfTf\f1O7!#6F,!yU%<g00V:S3CO1Q!#u4$3CQ1A!us$EQ1HQ3CO4S3DQ!#t=-!s:%EfUg00WSS3F!t<$O1O6Q1NQ3Cg00XnS3G!|:$0f]O2f0!}#$3g00ZGS3H!tq1f]fUf0O6O2i252ai!wG$5!#:g%!t|0Q!tw13DQ3EfVQ!tP4Q!tK+^!tK,Q!tF4^fV!tF%!t@%!wP&e!wP%e!wP-dfcO5fdf^fZ!wP'!tcBX!tc?`!tc?`fX!tc%!t/AY!t/?aO!#;A$!t/8afYf!sZ$!ud$i!ud%i!ud-hfgO5fhfbf^!ud'!tU<[!tU?cO2f3!tU;df\f4O6g00[d!#4s'0Q11fefaO4S3IfY!#6z/!#|k%Q1IQ!#{R$Q1L!tI+S3J!#7A%3IO2O3S3KQ3@g00]J!|'$1O1S3L!vs,?Q!sW+!tF+ffb!#:Q%3L!sK<gfc!sK%!#b#'!sJ5hfd!so+f1i262_H!yy$6i271!s1%7!#4A$n21!#4?$1012!#4H%i281apB2128Q3Kg00^i!vV'BLp,3ISHp,1pp,1gfffbg00`Dfjf0O:g00aeS3Mg00bBS3NQ3Ng00b_S3!#8o%!#3/$S3PQ!s8'g00c<S3Q!#9b'fO2O1O3O2Q1n!s'+!{T%!}E,g00dTS3R!sY$!#<~,UQ3NQ3PQ1cQ1eQ!#|J%3SO2S3TO4S3Uf0O3S3V!wM'1g00elS3Wf0!sZ'!s%+!sc&XO1S3YO1S3ZO1S3[O2S3\fd!y1&WQ18f0O2S3]Q1_!sl&d!s%:!sx&^O1S3_O1S3`!#~-$O1S3aO1S3bO2O2S3cO2O2i292v3!wr$9O2S3dQ1;Q!uhA!t1,eO2S3fO4S3gg00fJS3hf0Q18!#?5&!snAf!#>$$iO4S3jQ!sa%!s='!sf&!ud%g00gdQ3eQ1cQ3`O1S3kO2S3!#Ns'S3mO2i2:1q!ye$:g00hAS3n!}y$!xa,gO2O1!#=t&!#6r,!wn-Q3\feO3Q!v:%!v4'!uA/3gQ3hQ3M!u>$!uA$!yy'!xb%o!yh/S3p!v+6!uc$Q3p!ud3!xT$Q3!#NK%3pQ!uX,!tZ&8f0f_g00h]S3q!#;G4Mf_fgf<O7O6!t>$d!u/J_!{n1S3r!u+=r!u+:r!u+&r!u+0!t>9`!}-C!wY3f!wY53m!#8$%q!#8$$q!#8$,pfoO5fpfj!~D$3f1!t&?h!x]6!sT=i!sT2!w$4f4!vZ;f4!vY325Q1_f4!vP-!uJ&u!uJ%u!uJ-tfsO5ftfnfjO2O3!#C{$!#=8'!tt2k!tt+!tT0U!#CY'!sO%Wf1Q3[O2fl!s=&XQ1_f1Q!#3#$!{^6f8!uS<8!uS4BQ1_f8!uS5y!uS%y!uS-xfwO5fxfrfn!uS0!u0-3!u024!u0$S3sfo!vk2!u3-!sT+5!u^%p!sQ&<Q1_f5!sQ&!u\5<!u\<<!u\4MQ1_f<!u\5}!u\%}!u\-|f{O5f|fvfr!x11!tt'7!tt%r!v_2!tt:?!tt<?!}Z8f!#zk$f?!t{0!s|3@!s|<@!ur4WQ1_f@!su+!up%p+01B!us$!s0$!uv,p+01Ap+01@O5!s2$fzfv!}V$0!tR2B!tR<C!tR4`Q1_fC!tR-!sY3D!v'9D!v'%D!s`&!u2,F!u2+F!u21Ep+01D!u2%Ef~fz!u23!t=$F!t=9G!t=%G!t=&g00j<!s]$!#@|,fy!vP$f}fVg00kWS3t!y/$!#6A6y!#7Y2u!u:&1fHQ3uO3S3veQ3vQ!sj%1rQ1Y!$<O$3w!#<k-x!s]'p,3cntQ3xO3S3yeS3zQ3y!sd'a!sL,2scQ1aO3S3{eS3|Q3{g00l1S3!#VU$!#UV,|O3S3~!#r3%!#A;%lXS40Q3~O1S41Q40Q1UO1S42O3S43g00m6S44!#>j&3Q!y_$4!|0&O1!s?$Bg00m[!|C&40f1!sI$f0O1!t6&B!#Ss$g00n8!#ET$O3i2;1ypB012;i2<1x!s1$<S45Q3~Q41!u^&41O2Q1UQ42!s7'2O2S46O<fpO4Q!tp$nYS47!u,&8!#;C%!sM%9Q47!ut,~O3S4:O1!sI'0Q4:O1S4;!xk$o<S4<!xE5!|+%3S4=!xF'4>!xS&!sl%>!s1+!sD%?!#<m&M!ss9BO3S4@!ss+A!s-$!#V1&!#V7'omQ3eQ3kO2S4BQ1_!sx$e!t9+!s?%C!s?'l!sf1S4D!sN'eO2S4Eg010US4Fg0111!t#%f1O3pB!#Ik$=2Ha!wE$=S4GQ4EQ4F!sf'!t$/!sF$H!#<v$g011US4Ig0125S4JO1g012aS4KQ!s3&3AS4L!sP%3_S4MQ1!$8|$4Nf1g014=S4O!yY$O4S4Pg014[S4Q!s8$g0159S4Rg015]S4S!s;'6HS4Tg016gS4UQ4Ug017GS4Vg017gS4WQ!sQ&Q4TQ!sG$Q!sB$8KS4X!sB;oS4Y!tt%9ZS4Z!uT$8O2S4[g01:=S4\g01:dS4]!sA$fO2S4^O4g01;GS4_O7S4`Q!t,9Q!t$$Q4^Q4\Q!sf&!#Hw%2S4aO4Q!sf%bO7S4cg01;gS4dQ4UO1Q!uC9Q!t:Hg01<IS4e!s7$aQ!uK&!#3g'4fO3S4g!tM&O7O8g01<l!s|,VO2S4hg01=Nf0f2Q3tg01>@S4ig01>`S4jO2S4kQ13Q!s9$?@f0f2O2Q4jO3dg01?l!ve%f1O3O4S4li2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!zR$Ai2B4__x!#Cd$!#45$!#B?$]Q1Wf0f!uJ$mO2S4nQ1!#iK,rf2!ul/o!|t012!#_E$Bf0!#cu,p+01LO2S4pO!}b$HfsO3i2C7__arith!tm$Ci2D6__sat4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G5cstr0!s5$Gi2H4cstr!s4$Hi2I3Hf!sA%Ii2J6heq_sc!s6$Ji2K7heq_cn!v8%Ki2L5heq_!#Ml$L!#:k+}!~y$f}g01@K!uE/BO2S4qO1O2O2eO8!#;a'!#xI4yO3Q3NQ1\Q4qf}O2g01AdS4rO2O4Q18O3!#Vb$g01C9S4sQ1A!s_$CQ1Fg01CWS4tO4S4ug01E2S4v!t6$O1Q4uQ13g01FMS4wg01GiS4xg01IES4yQ4tQ4tg01I`S4zQ4t!~G$J<S4{Q1@Q1B!sG$uQ1J!t;+Q!t6%|!u0,2O3S4}Q!tA+O6O5!#=-+2O3!uC$KVS4~f1!#:3&4wQ4xQ!tP'Q!tK&Q!tF2!t5/3O3f!t&23O3O2Q4~f2O1!#Dm&i2M1g!zk$M!t6P2:!u8;1!t4'0O1O3f0!#Ze$!sT$3st'!vQ$M2O6!xK'!#iQ&R!#i<-!#8i%50ei2N1v!sj$N!#Qy$!xG%Q5!|#%N!s+$8Q4s!s>$!y>4{O!$%_-!#B`$2S5!#;p%2S52O4S5!yD%3!s`$mQ1n!#;V,o!uP,|O3S54!#Am-O2!sV$k!t-/EO2S55O1S56p+01AO2S57O3i2O1!$Vd$O!t{%f{!tC<1rQ1rQ3o!#<d$58Q57O2Q!tI457O!#Yo$!uu%!#yE05!#ZO$59O!#R~$!t6+m!sG'5!sG%:!tt+;!t>&<!tU054!s=&=Q1mf0!sT&!t^/O3i2P1z!tY$PQ!#D#%|Q3{Q!#C[4}O3S5>!#C[,Q40Q5>O1S5?Q42O3S5@Q!#CI>45Q5>Q5?!#B@%5?!#BQ'46O<fqO4Q5@Q48Q!#B-0!#AP&5A!#B1-5AO1O2Q!#B%:AO3S5B!#A4&5C!#B%-5CO2Q!#AvCCO3S5D!w~1!$e]/4BQ4DQ4GQ!#@:&!s%&4IQ4JO1Q!#@1%Q4L!s<$!s+%MQ11f4O2f2Q!#?}+5Ef!sA'3O2S5FO4Q!#@1%!#<u?g01NTS5G!vl$!s+$4^Q4aO3S5H!#>G&!#bE%2S5IO3g01O7S5Jg01O^S5K!s_$!s+$!#=\%!s+%!s`$3^O2S5LQ5IO3Q!t2/5IQ4^O3!t7$O3Q5LO3!sK$!#>#%Q4hQ4l!#<p$!#<d$!#<[$!#<S$!#<K$i2Q4__x!{i%Qi2R4__x4!s4$R!vj0!{b-!#<p%5Mf2O2!{M/f3f!~+'mf2!#u\$O2!#k_$f2!#Su%!#<v'!s+$Q!s+$Rf0!x`0EO3Q1np+01I!|w&!~z-MO2S5NO!ww$!#=5$!#='$!#<y$!#<o$!#<f$!#<^$!#<W$!#<M$!#<B$Q1k!~9$S5Of_!#n\%!~6'59!#5+%!z+%!#3R/O!#5f+S5P!zM&mQ5O!#5_'QO2Q5P!~1+Q3n!wn$<!v`1nQ3Mf0!#5S;FO2S5R!#?v$B!vT%!~s$!#4N-5:O2S5S!s~5!#4M0R!#4M$T!sq&!#6s1!#47$!t155;!s~03kf0O2S5U!t&&3kQ5TO2!sb3!#4b74:!#4U/;!#4M%V!#4MB4:Q4;!#Og&;!#4M0rO4S5WQ5V!#4P8AO3S5XO1S5Y!#4S,X!}1%ZQ4<Q!#NA%S5[!sG'A!#46FDO3S5\!#46<S5]!#495!#433P!#3XG!#3M&ZQ11!#Oc$5^Q5HO3Q5J!~c1^!~c$S5_!~f%!~ZMQ!~823kQ5M!{9&U!$3:$!#G^0p+01J!}G5NO2!$64$!}DZ!zs%5;!u]$!s'$g01PA!s8%!ym0!xd/5YQ5ZQ5[Q!w<2!w64!#8'$Q!#Px+Pb!w=9!wT@^Q5JQ4[!#MZ&6!w#;!vm&3kQ18O3g01QFS5`!#bE&!v@YO3!#4S/!~E$5<!#3F,5S!{_%2O3eQ56f`O6!#4h+5=!#A11f0O!#Kn$7Q3QQ51O1Q!#o/8{!{\$fX!#o2$!#BC65!#5E,!t^'5QO3e!sU9!|\'Q53O3!s`:p,1pfg!t?1fJ!sD&g01Qc!ty2+01Ef|fTfOO7!#M5'!ud&3!#=2$S=S5a!#Bc&!w_$O2!sQ,!#7~'}O3S5b!s^'Q5aQ5b!sY,!s<$2!{W%!#b|&N!#b|0Mp+01L!#b|$!s2$Gp+01C!#c&%!#3r%=O2S5c!t2-B!t2-4s!t2&Q!zi$S]!s2$!t4%g01U4S5dp,1pg01VKS5e!#xW,5fO2S5g!uh%ViS5hp+01!#J0%Q!s]%Q5!#{6-5iO2S5j!tV$!sS$S!sS43^O1S5kO2S5lQ11Q4i!tn&U!tn$X?S5mg01X]S5n!#yl&1S5og01Y:S5!v4$TQ!#zO%!su'q!tL%rQ5nf!un$2g01ZRS5s!sU$!tS5_!#7c$!#F'$!sz$U!sz$eQ!sr'ug01[iS5v!s>&!s%A3ZO1S5w!#}$&!#}-%5x!s1'!#;6$y!$,_$!ug&V!ug$\FS5z!to13Ng01]bS5{!zk&0!#{%$!{:$O2S5|Q1<Q10!sn&W!sn$^?S5}f0O!uF'W!u--!x@,~!s,$60g01_XS61g01a3S62g01bKS63!#OT%0O2S64O1S65!$/4$!ti,Q!td+2!td-S66!s,%7!tM0hO1S68g01cjS69Q3sQ1YQ!t#%:O2S6;!t{3g!tn%<Q!xs$dGS6=g01eaS6>!s^&?Q3s!y%$6@!sc0dQ3X!sc%AQ5mQ!s^$g;S6B!s^&C!s^+D!s^/3YO1S6EQ1<g01hUS6F!zP$@Q10Q6F!$8\/6FO4S6G!$8\/!s:%Hg01inS6I!%0G$1kHS6J!#S_&O6Q5ng01lbS6K!sG&n<S6Lg01oW!sL+1S6MO2S6Ng020mS6Oi2S2arn10112S00021012800S6P!u7+3kQ4iQ4iQ5vQ1`!u`&Q!$@d$6Rg021MS6SQ6!$qc$oQ6QO1S6T!v%$f2O2Q5vf2Q1mQ6TQ1r!wf$!#oM'!#q/$5nQ6QQ1cQ5wO1S6UO2S6Vn!$?,&20000S6W!x52!|m$1S6X!tl'mQ5nQ14!to&Y!~4'6ZQ69f!#G:$M!tU$Y!~8'!s%'3a!|^-6[!#8-'!#_{'6\O2Q4j!ta3]!|p$f0!ua$!#3e$5!s,Mg021kS6^g023DS6_!#C6%Vg024[S6`g0262S6aO1!s@&U!#i~$O5S6b!wy%<!wy$112300Q6^Q!sk+UQ6`Q!sa-T!sa,ci2T2gh!sg2T00p+01SO5i2U8offset3!#cQ$UO4S6dp+01RO5!#3c/UO1Q!#3^'66O2!#39/VO1Q!#34/VQ60Q61Q!~N?4!#44/O2!sa,8Q69Q3Wf3!#}T$6eQ!~=%f!sI,<!}K%Q6?Q6e!xk%g!sD,!}i&Q6C!sD+h!sD,EQ!{Y+V!{Y,6RQ!{A+6T!s^$S6if4!{<%4!{<,6e!{</S6j!u3$!{+3!t=,!zt'!z\%4Q!yx8!w&$f0!tE&k!x7$!yU%!s,IQ6c!y>BT!y>2S!y>,l!y85!tl-101i2V2b!#S{$VO4i2W2b!#Mk$WO4i2X!y[&16!s:$XO4S6m!#>d+!#?}+RO1!#Hr$Qp+01Kp+01GO2S6n!#Na%3S6o!#?G/!#>4%Q!#:n'Q5g!}b/p!#>X+!#?,'!#>l6!#>X3Q5o!wg&TQ5rQ5nQ1rQ3hfS!#px$6qQ1mQ3bf!xO$rO2S6s!s@$Q!|+F!{Q5Q6s!{R0!|Jd!t|&U!tb%!ty%4O2S6tO2S6u!|g?!|R0!|B1!|2N6iQ6u!|$$Q6uQ!{i71!{i<!sX$!{j4100Q!{^m!{8D!{2'!{+,Y2b!s<%YS6vO4S6wQ!zLBj!z<6!z$1T!z$/S!z$0R!x&-!s6&!#;q-S6x!sG%!#EI$!{0+!#E8,TQ5uQ!#D21!zG$|!yvG7!y+0;!y+0@!y+0D!y+=!#=@'!xR$!#;k$U!#;k,!x9zp!}9%!#:Q&p!we$!}H1T!}HCx!#ED/y!}K2U!vS3U!}KLT!xG2T!xG3z!}U9U!}U0U!}U0U!}U0U!wO0U!}U:z!}U&z!}UBU!}U4z!}U9!vu$!#:A%p!#?#$!s,M!x65!#:>2S!#:>1R!#:>+{!~+QS6|O4S6}!}vC!}b1S!}b/R!}b0Q!xA2Q!xA3~!}b/R!}b6S!}b6T!}b5!z5:7!y909Q3WfN!#AQ$70!#AQ$7!sW-!#AQ,70O2O1S7!yz-!#AQ,!sD'3!ynL!#A:$70O2S74!#Ig57!$Mr-2S75O!#AQ=U!#3:+Tf0!s|&6p!ypj{!#3=8Q!#3=0P!#3=1S!#3=B~!#=_<T!x'3T!#3:H!#?S&!#?f%!yp077!#338T!xx,M!xx&8!xx&9!sI,!xx/!#M8$7:!sD,!xx/!sD&;!sD,!xx-T!xx=8O2S7<Q77!#3s$77!xz-8!xz1=!#43>T!#43277!#43<Sf0!tH&>p!#8X%!s,L!y/5!#462R!#461Q!#46'7?!#46HS7@O4S7A!#4-3!#3r'RO1!#Q{&!$LZ%!yJ'Q!#4#/P!#Ee$7B!y8,!$W{-7C!vy%D!#4,-Q!#4,5R!#4,5S!#4,4!{$:7!z3/!yv1!yf1!yVN7<!#3E+!y170!y116]Q!x[l!x57S7Ep!~m%!~|/O!~|2R!~|B7D!~|=S!vz3S!~|36y!~?-S!~?,L!~?&F!~?$!sF,!~</F!yY-S!~91!sA2!w^-S!~6=FO2Q6x!#?$%x!~3-F!#Zp3!~0:S!#?=3x!~0=Rf0!tB$p!#7H%!s,L!x;5!~,3Q!~,2P!~,'!~&CS7G!}w'1fPQ1!#Q~0Q7EQ!#Qn'P!$3_:p!$GC%7H!$3e1JO2S7Ip!#|:%7JO4S7KQ!$2H%0Q5df0!#Xz/Q!yo+S7L!vF%C!tK&!$3/%!t9$!sh,!tY4!tk9CO3S7MQ1rQ58!t9$!#}~/KO2S7NO1S7Op!#TZ$O2O4S7PO3!$#U-Q!s7$7LO2!|E%!th'8Q1=!tB'!%$B'!s~%3Q2!$|a74}Q1\Q5Np+01I!%#m&!$z:&p+01N!$wQ-4p!$xE-!$pb85!$pb=!x~$O2f!%?-$!$pe4!yV$f!#t\%!$?K;7!$?K'!vY-RO2S7Q!u$%2Q!$?X/!#r10!#rI%!#pz&!s>+9O3!#r81!xCHf:!wb%!$+<-:!sq+!xO3UO2S7!$'O%Q!xL'S!xL3S!uW%!zK+[!#5<-4f:O3i2Z3A16pB112Zi2[2A!$<f$[i2\2K4!s2$\i2]4GOpm!s4$]i2^4Hg!s4&^i2_3NEb!s3$_i2`3H!s@&`i2a2Ep!s2$ai2b2Hf!s2$bi2c4Hpm'!s4$c!{d&!z&0!v;+f1f0!zX%N!$Tk&!v`5!%qT%3!$+<+!%>N9!sX,3f!z_&!xh0PO2S7Tp!$HE%7U!{&/!sb,4f3!#Qo&!{7,!sE,5f4O!{DF!sW,6f5O4!{QBSO2fb!{Q>T!su,7f6O4fc!{^?!sS,8f!%`I$!{k%7R!yd&!{\>!sb,9f8O4!{i9!sK,:f9!vd%!{v'g027!$2y$!vR-;O3S7VQ7V!{f&1rf:!{^:XO2S7W!{^%TO2S7X!$5`$!{I+^!#6n,YO2f:!$]:&!$=$&7VO2!$2o7f=!$@E0f=O1!$2r$7Z!$2rAf=!sV'!$2u%!s3$O!$2y/:O4Q7Z!$2v'f?O!$@7+f?O1O2g0280S7[f?Q1nf6O3!$2V+5af@!}n&!$??A11g028aS7\Q4Jg029AS7]g029mS7^!sD%:V!s-%;?!w~$!$>;&g02;`S7_!sC%<IS7`g02<hS7a!#F2$bO3S7cQ!sH$Q7aO2S7d!x@$=GS7eO2!$/F&O3S7f!$@h1!$@L$!$@m,5O2f3!$@m+!$@[-R!$/jU!$4@$a!$?}%5~O!w~$g!$4@,IQ5LO3S7h!$45'!$X+&!$Wj?e!s+4!$At$Q7hO3!$AN$g02>!yJ$7gO2!$A$'JQ4^!$1I&8!$5JF!s+$Q!s+$Ri2d4__x!#FR$dQ!xO1!z`&1mf1f4!|3$f2f3O2S7i!z}+!|W+1!$A-%f3f4O2!|;-f2f5O2O!sF$O!$NS,!$A>:!s+$df0fgp+01]!}N2!x|$j!}0$fCfL!$1|%Ci2e7__sat17!s7$ei2f!s7&8!s7$fi2g!s7&9!s7$g!$3vA8!#<@L!#3g,f:O4S7k!#<P3Q!s:%nO2Q7X!#<3$l!#<32lO3Q7YO2O4!sT$e!wZ$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!$cS$!%;U$ci2h2bo!s2$hi2i2br!s2$i!$hV$i2j1nn200112O!%/1$12j12Pfyfufmf^f]fUfTf!%/[$:Q3QQ7I!$5y:p+01Bp+01Jf^!$5|'0Q5dQ7K!#60/P!#60,m!$Ar&!$5C%m!s^-p,1pQ!sH-!#F<+C!#F<&!#MF'!#fO:f0!#f,Rf!#e@3!#^p0!#^`0!#^PM74fT!#Q~$TQ!#^,E!#xX-T!#xX8Q!#^BNS7n!s0&!#^EPRp+01Lp+01HO2S7o!#I$+:!~|-!#?Z7p+01DQ3!$te%O1O6S7p!#?T5L!%<F+!t&$5!xJA7p!x@Qp!#MR$O2Q!uyVQ7oO3fz!u^DF!u^0!u[6N!%>{,4s!sp,!sO4O!$P9$S7q!zy%!sM%!v/'W!v/2XO1f0!v-0Y!v-3Y!v-6J!{K-Y!#V?+R!#V?%r!#V?-Y!#V?0r!#U|,Y!#V?0!sA2!{w-Y!#V?<rO2fX!|#%X!#V=,r!#V=@!|<,Y!|<3X!$%n<Xf0!t?$!vh%5!s,M!#V#/X!#V#1W!#V#9!#V_2W!s^2V!#af+s!}39Vp+01Pp!#J@&tO3i2k1!#7v$k!#Vo$p+01K!z]'!y9+!v9%W!xh'2Q!$;g&p!#K>&u!z;%!x}%!~9$v!x`+W!y$%!$m4$7uO1!s@/!xz+>!sA$!$=y%!sE+!x~+B!sE8EQ1<Q!$:I16GQ6HQ6I!tj%1Q!$9x/6NQ6O!v<%!$9B/7w!s{+!$9B17uO1S7xQ1iO2Q!$9:-7xO1S7yf0O2fV!z0%VQ1mQ7yQ1r!%=C/!#8R%nQ7xQ6UO2!z78WQ!$8u4!tJ%z!#f$&69fV!$8r+7zQ!$8V5!zi:!xi%f0!$8RUQ7t!#\],g02>VS7{!#At-OO2S7|Q7{!yLAf0O1Q!y-5p+01LQ1Yf0!y0;f0!#MH$L!y2;!sG:EQ!xE<!tZ$!xA4!s>%O1S7}!su&!xH1}Q1r!t}&!xK5!s{&!xOO!tT%!xK7!sB&!xOIQ7tp!xD]!$M1,V!v\+V!wb,K!}m$|!#M[$~!sF,!}p/|!wF%K!wF-V!}s1!sH9!}vCO!}vK8!$1k+!}v3|O1S8!x[681O1S82!td&fU!xW%UQ1mQ82!xW&K!#o[,83!xZ,8!xV>V!~#7!tS$4!xZ-U!xZ,84!~#NU!v5$!u'&S8!x=$!$-^AS86!s0+7!xX-!}c/f0!y#-S88!y&186Q88g02?o!#Hx-BLp,2ISp!$T<&Of^!tf$fZfvO:g02AIS89Q7|!t|&Q10g02BgS8:Q!%$~%2D>S8;!yY$T!}y+Q4jO3S8<!sK%Q8;!yW$!sF4=g02EUS8>Q10f0g02Elg02FHg02G^g02I5!tr$O4S8?O3S8@!#^,&!#f-80!#][/4d!sK$O3O1S8A!s]&10O1g02JMS8Bp,1X!#;:&f0O2S8CO3S8DO5i2l1spB212lQ!%M{$89Q!#`#'!s6$:!uQ->!#6H-QO2S8E!u`%M!u`+F!v$0!sF5GQ8@Q8AQ8D!#sM%8f!#m&9HO3Q7UO4S8Hg02Kf!#N79P!sR$!u$$fdO8O6Q8:Q8<Q8=Q!w5$Q8HQ8?!#aw+!#aZ88H!vq;!vn-Q!vi1Q8HO2O3O5!#o@>I!#d&$8E!u}&O4!vt67Q!vE%N!vE&!yd1!sC3!v_5p,1pft!uq&FQ8G!uq%p,1p!ur$S8I!uu@!#wK$!uv,S8J!yl1K!u|=p,1pO2O3S8L!v$&!#IV8,1gO2p,2aiO2O2S8M!sO+!th0f0!tH/!#Cu%!u/-8M!sF,S8N!zt$!sA,!tJ+<Q3Cp-0f0Q4FQ5`!#7+$k!#7+$!s#$i2m1!#V^$mg02MH!s|'f0O6Q5`g02MdS8OQ5`!#V,$n2H!$f6$n!s[$7Q3@Q8NO1eQ8Jp,2HgO6Q8K!#49+Z!#91'Z!#9S/!|O-SO2S8PO1S8Qp!#@$$O1S8R!s],!#9hBS!#9hI!sx+!#9e1!tK%S!#9e5SO1S8T!td&fY!#9e$YQ1mQ8T!#9e%O!#?>68S!#9b<Z!#9b5!tP%U!#9b,Y!#9b,U!#9bMY!v/$!u$&p+01X!#9J$!s,,S8V!s0+W!wl-!#9Q'[!$MP&Zp+01!ut$P!#TH'3S8X!xL18VQ8Xg02NC!#m<4!s'$Kfbf]O7!{F,7{!}0+7{!$]=/7{O4S8Y!$]=/!s:%!tZ$Sg02O_S8[!#4P/7{!#4P&!sy'8YQ!sW%TQ!sR/!tI'3t!s1'!#[c$!tc6!sh+U!sh/!%v5$<!#G\&!s[<W!s[4!ur0f1!u,1!w?'`!|:+`!{[EY!{[Q`!{[3!}7-YO2S8\O1S8]!{j6]O1S8^!v&$!#{E$Q5vf_!zW$^!{j&U!{j8]!{j=`!{j7!tP$_!{j-_!{j-_!{jN_p!{o'UO2S8`p+01^!{f%!s,,Q8`O3S8ai2o2PrpB112oi2p2E!#yB$pf1!xUDX!yt1NQ7{f0!#v0$!{Q1!s@$1O2!xe/g02Q9!|<'IAp+01Zf2f1O5!&1}/6FQ6F!%vN56F!ta+!y/'f2!y#$!t^-6Ff1O2S8bO3S8c!sc$!%hP,2RTS8d!#9|$!$tQ$!v\$]g02SmS8f!%-3$S8gO3O2O2i2q1k!~b$q!%aa%S!%fB&O2!u&B!tK%!t4/^Q!s~'!sy9!{|,c!{|+c!{|E\!{|Qc!{|>\O2S8hO1S8i!{|6iO1S8j!xt$!#{p$Q5vfb!zi$j!{|&X!{|8i!{|=c!{|7!tP$k!{|-b!{|-k!{|Nb!uK$!u$&S8lp+01a!{u%!s,,Q8l!$wD$!x7L`!x7<!z}S3!z}08bO3!t:3aQ8ff3!|r%!t@5!yI,g!yI+g!yIE`!yIQg!yI>`O2S8mO1S8n!yI6nO1S8o!wL$O2ff!yI%f!x6$o!yI&\!yI8n!yI=g!yI7!tP$p!yI-f!yI-p!yINf!uK$!u$&S8qp+01e!yB%!s,,Q8q!yI$!xVL5!xVDcQ8ff5!xV5!t/J6!#5^5!#k=$!t62dQ8ff6!t63!y^,k!y^+k!y^Ed!y^Qk!y^>dO2S8rO1S8s!y^6sO1S8!z-'fj!y^%j!xK$t!y^&`!y^8s!y^=k!y^7!tP$u!y^-j!y^-u!y^Nj!uK$!u$&S8vp+01i!yW%!s,,Q8v!&0o3!xL78!xL64!xL7fQ8ff8!xL,!s}A9!s}65!s}'1!%sP+!#;x$!t4,gQ8ff9!%8/$O!%k;,o!yR+o!yREh!yRQo!yR>hO2S8wO1S8!#iv58xO1S8y!wU$O2fn!yR%n!x?$y!yR&d!yR8!#i|=o!yR7!tP$!#i|-n!yR-!#i|Nn!uK$!u$&S8{p+01m!yK%!s,,Q8{!&4],!xM7;!xM67!xM-!%vj&!xM3jQ8ff<!yw%!yY&!%vl+!sS3kQ8ff=!yM'!xx&23!xx'23!xxEl!xxP23!xx>lO2S8|O1S8}!xx6}O1S8~!yH&fr!xx%r!we$~!xx&h!xx8}!xx<23!xx7|O1S90!xx-r!xx,90!xxM2!|e$l!u$&S91p+021!xq$!s,-Q91!xx%!%`h&7O2Q1_f7!ws4nQ8ff@f8O2O3g02UE!#H[+fA!x4$5!sl$:g02V`S92Q9!#3I,92!yz&B!s=$!%`Z+Q92O4S93!%_Y/!s:%4!$G`+BO3S95g02X;S96!zW09!#HE$97!zZ$g02YWS98!#n5$!%~>&!$I3-!sq$9g02[5S9:O!$I;&!uv$9:Q9!&qX$Q1rQ99Q9:O2g02\LS9;!tD$Q95f0!#5v$!s$%i2r1!$2A$r!#61+1Q6Kf=O1Q6Lg02]gS9<!u&'1S9!&s8,1g02_?S9>!sT$8dO!$5P$3g02`ZS9?g02b1S9@f>O1Q8C!#MA-!}l71!}l04d!sK$O3O1S9A!%ad&s2a!$Hg$s!zc&!w{$Q!wv@93Q94Q2iQ!wB/!w8&Q!w3?CO3S9BQ!w-7B!w-,!sG&!w%'2i!w%1!v|8>O1Q!vh0Q9>!vD%!vc+Q9?Q9@f?!vY'!uz'!ut,!#3{+8!#3{'8!#3{C21!#3{P8!#3{<21O2S9CO1S9D!#3{49DO1S9E!#7[$2fw!#3{$w!~h$E!#3{%m!#3{69D!#3{<8!#3{5!tP%F!#3{,w!#3{,F!#3{M7!uK$!u$&S9Gp+026!#3t$!s,,Q9G!#3{$!z5H!~c+EO3S9H!zBT!s]$I!zB8I!zB,I!zB19H!zB;!u&QFO3S9J!u&T!s]$K!u&8K!u&,K!u&2J!u&7!|D0B!|D7B!|D7C!|DG<!|D+<!|DE5!|DQ<!|D>5O2S9LO1S9M!|D6MO1S9N!|l&f{!|D%{!{1$N!|D%21!|D8M!|D=<!|D7!tP$O!|D-{!|D-O!|DN;!uK$!u$&S9Pp+02:!|=%!s,,Q9PO!&8A+!z@LHO3S9Q!z@T!s]$R!z@8R!z@,R!z@2Q!z@1!tqJIO3S9SQ!#=o4!v+$T!t{+1!t{;!sg$U!t{8U!t{,U!t{2S!%u@$!ty1!|5$F!|57F!|57G!|5G@!|5+@!|5E9!|5Q@!|5>9O2S9VO1S9W!|56WO1S9X!|]&p!%hF%5v!s0$!{$$X!|;&5!|;8W!|;=@!|;7!tV$Y!|;,!t6%!|>,Y!|>N?!uT$!u1&S9Zp+02>!|7%!s,,Q9ZO!&AY0!zEBKO3!zB63O2S9[!zB+4!zB;LO3S9\!zB8\!zB,\!zB1!tJ+LO3f4!zL198f5!t;;MO3S9]!t;8]!t;,]!t;131f5!t1'!{U0J!{U7J!{U7K!{UGD!{U+D!{UE=!{UQD!{U>=O2S9^O1S9_!{U6_O1S9`!{}&p!&#,$!{U&D!z?$`!{U&9!{U8_!{U=D!{U7!tV$a!{U1D!{U-a!{UNC!uT$!u1&S9bp+02B!{N%!s,,Q9b!#8m-8f7!yS;PO3S9c!yS8c!yS,c!zh:PO3!$p#$!y]1!t//QO3S9d!t/8d!t/,d!t/:!sd$ef9!#\t0!zg$N!zg7N!zg7O!zgGH!zg+H!zgEA!zgQH!zg>AO2S9fO1S9g!zg6gO1S9h!{7&p!$JJ$!zg&H!yQ$h!zg&=!zg8g!zg=H!zg7!tV$i!zg1H!zg-i!zgNG!uT$!u1&S9jp+02F!z`%!s,,Q9j!#7>1!yT1SO3!yQ7!sF+TO3S9k!y^,k!y^:TO3f<!y[-!sl1UO3S9l!sl,l!sl:UO3f=!#]b'!zG'R!zG7R!zG7S!zGGL!zG+L!zGEE!zGQL!zG>EO2S9mO1S9!#q759nO1S9o!zo&p!$=2%!zG%L!y1$!#q=%2A!zG8!#q=<2L!zG7!tV$p!zG1L!zG-!#q@M2K!uT$!u1&S9qp+02J!z@%!s,,Q9q!zG/!y61W!xb%W!$gP-fX!zY'!y=4XO3f@!y=4U!y=7U!y=7V!y=?!sx-V!sx7V!sx7W!sx;!z5,P!z5+P!z5EI!z5QP!z5>IO2S9rO1S9!#qf59sO1S9!z]'p!$5d$!z5&P!xw$!#ql%2E!z58!#ql<2P!z57!tV$u!z51P!z5-!#qoM2O!uT$!u1&S9vp+02N!z-%!s,,Q9v!#kC'!xB$X!xB7Y!xB7Z!xB=!sa-Z!sa7[!sa9!x{,T!x{+T!x{EM!x{QT!x{>MO2S9wO1S9!#q759xO1S9y!yK&p!$~Q$!x{&T!we$!#q=%2I!x{8!#q=<2T!x{7!tV$z!x{1T!x{-!#q@M2S!uT$!u1&S9{p+02!%@N$!s,-Q9!#q@+!x'$\!x'7^!x'9g02cJ!~}-LQ9<!wZ+1S9|!ym$S9}!sJ+g02dhS9~!sO0Q!s6&!#ho%!zG-g02fFS:0!sU1!s6&!sU39?g02ggS:1!sU21!sU=iJS:2!sU22!t[=jiS:3!sU23!sU=lNS:4!sU24!sU=n8S:5!sU25!u2=o]S:6!sU26!sU<31@S:7!sU27!sU=2cS:8!sU28!u29AQ11Q1DQ1GQ10O4g034HS:9!sc29!scE1O4S::g035cS:;!sf2;!sf8!sU$7AS:<!sU2<!w-<38]S:=!sU2=!sU7g03:5g03;RS:>!sW2>!sW3!tZ&<jS:?!sR2!s6+1!sS%!#3%&!s$9S:@!#6O$9}Q:!#p|$2p+02Y!#5w'Y!#5wDR!#5wPY!#5w=RO2S:AO1S:B!#5w4:BO1S:Cp+02N!#5w$Y!#5w'YQ1mQ:C!#5w%N!#5w6:B!#5w<Y!#5w5!tV%D!#5w0!$MR,:D!#5wMX!uT$!u1&S:Ep+02!$r_$!s,-Q:EO3f0!wS&!$Lx&2\!wS+\!vY>UO2S:FO1S:G!vY6GO1S:Hp+02Q!vY%\!vY+\!uC$H!vY&Q!vY8G!vY=\!vY7!tV$I!vY1\!vY-I!vYN[!uT$!u1,2Z!vO%ZO5S:J!vB-!z|+]!$Pt%2\p+02Vp!yo'K!$Pw&g03>D!v3$!}3$WQ18Q:!&s{$Q!v]&!#?N%W!tm'Q!&B+22VO2S:LO1S:MO1S:N!#Gi$:!z:$5xO1S:OO!%:@,s!tk,!vX&]!vX7!sw$!%X~%:Q!v[+]!v[-P!v[JS:RQ:K!va$O5S:S!tO-!vI+^!vI']p+02Wp+02S!$T?,:T!u/1:KQ:TQ3t!s90O2Q:Sg03?iS:U!uO+!tK,g03AHQ!uK&g03AjS:V!#5x$!s<&3Q:Q!z$%14!w%/WO2S:WO!$o{$Q4iQ!s^+!sN1XO2S:X!sN%!$`h&!vw'f1!vc+a!vc,!sf1ZO2S:YO!$po9S:Z!vz4Q4j!'/Q$!t\6YO2S:[!t\&S:\Q!&kW&!x[,4jO1Q!s};!$^r%f0!$`G$:\O1g03BM!$XR32Zp!#3\%!$;M$ef0O8!#9t'!#O1'!sK$O3!v;&!#wzO!x~%3!#p`713g03CeS:]g03E?S:^f0!tx$FXS:_O3S:`!tZ,!w94[O2S:a!w9&S:bg03H2S:cg03IPS:d!$vx%:eO!%HC$pQ!sT$:!'--%!#zD+!#J/-!uh/S!uh]TO3S:f!uk8!uJ@\O2S:g!uJ+hQ!u4/gO1Q:h!u43!y/&!z^%c!z^&:h!~;7!#Gb,!u^/U!u^]WO3S:i!u^U_O2S:j!u^+k!u^0!{@$k!u^5!tlTX!z6:!ti@`O2S:l!ti+m!ti0lO1Q:m!ti1!wG0g!wG'm!wG<!u8OZO3S:n!u;UbO2S:o!u;+p!u;0oO1Q:p!u;'!t[M[!vm3!#yb%13Q:]Q:^f1O1Q:_!s;+!tg7cO2S:q!tg+rQ:cQ:df!#EA%!tp'qO1Q:!'hW'!v}-k!#6~:dO2S:sO!%$o<!$B`,!u^C]O3S:t!ua1[!ua24!uaEfO2S:u!ua+v!ua&4!ua1uO1Q:v!wQ0!t0%5!t0EgO2S:w!t0+x!t0&5!t01wO1Q:x!vi4o!vi;h!#BP$!vfB!ts%7!tsEjO2S:y!ts+z!ts&8!ts1yO1Q:z!zN/!sq6kO2S:{!sq+|!sq&9!sq1{O1Q:|!ud123!ud;l!udH!t\7m!s`,!tV%;!tV0!sP-nO2S:}O!sj'!s1$6[!uc%!$V/,!t{$!%L$$!$yW%!'s2%S:~!#D2%1Wf!$m,'!sU%!sG$!sU$!sI%S;0Q:~!sF,3!''C'!sF%g03Jh!'bV%0!'bV6!#C>$!s+$jS;!%S%&;!#Y;$!&a\$jS;2!#Cz$7!vu:30O2S;3!wq';4!v{2Q!'OS'!sK$1!&Y$$!%kB731O2S;5O!';[&!s1%!#B:,;6O!%]o$4!sB%!t@%7!$f&&f!~2$h!%O;;2h!t~$p+02E!%O>$!tX$!#i?,!{{%!%g`/!u+%!t^%3!t^1O2Q;4!uX&!#<V0iO!y_%!t-&f0!sx/!ug-!uK$8O1S;9!t2'8!t24!ug&8!ya+!ud$Pf0!+&r$!u=-!'9s%Q!vF$;7O2g03KH!v'5G!}d$!tO$p+02G!&_I+nQ;9!z2%!#t'$;9!u0&!&_D/n!u=23O2O1S;:!s`0:!s`,Q1Wp+02;!yY;4!}P=!#n?$!t@45O2!ys$!t=+!sE16!sw$!tN+g03Le!sI27O2S;;O1!u6$!&#y$p+02>!wK$;O1!w:$;O1!&}L@!zt%3S;<!&}O1;<O1S;=!%d4$;>!&p$B;<Q;=!%d1%;=O!%d,-p+02eO4S;?Q;>!&p'733O3S;@O1S;A!vL$8!tP$@O!|^$BQ7[!z[/3!%g|$p+01dO3S;C!%dZ-!sO05!{p&!#QN&S;D!sr21PO3S;EQ9:O2S;!'>l&;EO!&~J&!s?%G!t-81R!#s<%O!&q#0;H!%ey2!&ll3MQ11f!uT$I!%d'`!'=&$!%bL&S;J!%cb';J!%bZB!~@&!&vG%;K!s3&1O!'9U/f0!z72AO2S;LO1S;Mf;O2S;N!%a#$!%`t$!%`i$!%`^$i2t!%`o$2!%-i$t!%`o@!zh0!yD/;AQ;BQ;CQ;DQ;FQ!v~5!s%%!%hH34Nf1Q5FO4S;O!w,a_!%gt+4aQ5IO3S;P!%gtO!si%!%gn$;P!&u|,[O3S;Q!&uy'!%gWN!uq,!#3M%U!%g@$2O2S;R!~++!&{s$!z+$SQ1rQ7i!s9%!#Yn$;TO2!%g#<f0p+03=Q;Mp+02Hp+01m!'$o/!x_0!xT~!|T6!|JE!{u-!%lYE;Q!wT$Q4\!'-s&^!'EK+3^O1S;UO2O3S;V!wsJ!s|$K!#:~%;!&JC%3Nf1Q!sp$!|v0Q!|V=!vu~!&z6A!vUB[Q4\!&yu+!&ys<W!&;9&!&yb/!uZTS;WQ;W!#3,_!'%->!~w:c!yZ,c!}TI!t:'!'I>-!}K%XO!'I1;!#6Q$Y!|}$!#Ba%!vJ_!#6Kb!|{4!#6@`!%vE/[Q5^!'8C'4^Q4gO3S;Z!}1&!'8S'!}1$6[!}%%[!%wbU5^Q!s|'!sf+!#6^Y!#Ex,3kO2Q1mf0Q1rf!#Fj4f2!#MG'!$3&$kQ1mf1Q!'Nw$Q1mf3!#G,'!#6r:Q14!x~$Q;YQ;Mf?!#6p`O>!uE$6i2u3S!&f-%u!'|'&!#Ml,!s/&!s[$7i2v2G!'+6$v!s+%!zN&7!sf$vi2w3_H!#IA$w!ss?0!ss$x3_H!%Gd$x!sS+1!sS;y3_H!s3%y!sSC!uP%!sL7!%fA$!sy'z2B!s2%z!sx=i2{2a!uu%{Q!#i:16O!#i:>i2|2NM!t-$|f0O1n10212412r00!%gl$m1112j!t&$4i2}2!'SK%}O6O6!#p0'!#uF-:!$]W$S;\!#u2+:Np!#r<$p+01]!#u&']!sB%!#u&%!&b21!#u&%!$]X6S;]Q:Sp!#pA$Q!#o4&3kQ!s>,g03NG!tZ'g03NiS;^Q1_!s9'!{J$iQ:MO2Q;\O3!#wP%!#o,$i!#o,$!sW%1`Q:XO1S;_!s_/;_O2!w1/f1!#wp/1`Q:YO1S;`O1S;ap!#t7$p!&#[$!ut&aQ1mQ;a!ut&V!ut7;`!#wx6!#o;&!tj%[O1S;b!tj%!#Rn$1k!tK$Q!#B='1m!#K=%b!~_&p!#ql$!%f`&p+01!+ft&;aO2S;cp+026O6!sg3a!sg$Q!sF%VO2O3!#NdC2UO3S;d!#Nd2dO1S;e!#Nd%f!#NdCdQ;e!#Nd&e!#Nd3IO4Q;f!#Na+:iO!'M$,:iO1S;gO2!#MZ12XO3S;h!uQ&H!&4&0!sO0Y!#NN1!so/fsO3S;i!$IW%!#NE$iO2Q!#N:6fuO3S;j!#N:5!#J79\Q4JQ7]Q7^!s5$bg03OM!$-2$P6Q!'?q%Q7dO3S;kO3Q7eO2!s\4cQ!sB,!&4]'O3!#;hj!#K&-!#J<+a!'Lk%S;l!#;GP^Q5JQ!#Kj'!#JtcQ;S!#@P$m!z='f1Q7i!#JWA2a!$#04eO2O1!%\0$lf:!#Jja!tX$!}I$!#38,a!t-&!}R%g03P_!#\121gp,1pp,2aig03R6O7g03SRS;!#C9$!$%]&1!}|$o!+I4&iO2S;pO2S;q!sG$7Q3bO2S;rO2S;s!#g4,aQ6!}e$t!s:,3w!#\8%;Q3@Q19O1Q3@g03Sl!ta+!#[Y$O2S;uO2S;vO2Q;nQ;sQ;vQ;of0Q!t2%;qQ;r!s7&q!s7$oQ;p!s:%!wT%f0!s:,!#3^CaO3S;w!#3^2wO1S;x!#3^%y!#3^CwQ;x!#3^&x!#3^3UO4Q;y!#[A72cO3S;z!#3n-;zO1!#3k4d!#[;'T!#3h=e!#3h54=!#3[$5c!#3S/4@!#3FE!#Q%T4`!}W,`!#P-F3]Q1X!#Yg2af<O2!|$_!#At$!#AT$i2~2G!#A4$~!#C0An!sFD0O1Q;v!z5$tQ;u!zF&!s1$!z%8:t!yq2:tO1S;{!yq&|!yqC:tQ;{!yq'{!yq4QO4Q;|!yq9_O3S;}!yq0}!yq7`!yq+P!yq>a!yq65P!#:N-5P!#:N15b!yyF!#]L,!#aCa!#8B$!#MM%UO2O4S;~!#9&1!zQH!#8-$0Q6!x#$!z[6;!z['i30!#`p$64pB2130i31!s7&5!s7$1i32!s7&6!s7$2i33!s7&7!s7$3!{/F6i343G63pB0134!zbG!sD-21100!#Id$!sy$kQ;!&`p%!#9&+!#:>,]!#:>$S<0!#@A$!'jB&4i!#Eq2!s[-^!s['!yA$Z!&8o$Q5vf0Q1mQ<1!#Et%Z!#Et3!#uD$012:f7!|O:i!|O/;g!|G%<2!|GDiQ;g!|G'g!|G4KO4Q<2!|G9YO3S<3!|G/<3!|G7Z!|G+J!|G>[!|G6!#CC%!#Co&j!#Co:w!#k$7!#Cl5!#C32!&Pw$`!s%'a!wd%4!u<%!sI-<4!#D#%!#C`3!#gr2!#^W$f!s632Q4N!&Q:c!#_/%!'j6$XO2S<5!#Ct3!s}:W!t<U<5g03UFS<6!#mP+!#3`C<6!#d:&iO2S<7!#n0&<8!ts/!+'t;<8O7O8!#^}O1XQ1;Q1_!$#?%<9!%O^$!tN%!yS$;Q20!sG$!$E[%!y:/!#_G2aQ1`Q:wO1f:p+02G!#YIa!$G2'!~-%Q<0!{4%<0Q!$FH$!#R1%!$%e+S!$%e/!s=&f!s6'!s3$1!s3$S<;O2S<<!{R&1;Q<!sT'!#Qk$!#S9'6S!$&24<=Q<<!sF,!$&25Um!$&2>i352b2pB013!%}e$Y!u@&<=pB1!s;$112Yf0!#TT0j!|o%>!~O%2S<?Q<?O2S<@Q5vQ<?Q1mQ<>!#5]%[!#5]0S<AQ!+li$4iQ<@!v0-Q<A!s4%;1Q;2!#6K$!t?&l!t?%Bp!$?1%<CQ<C!#6@9n!#?i2nO1S<D!#6H%E!#6HCnQ<D!#6H%<D!#6H3NO4S<FQ<E!#6K8\O3S<GO1S<H!#6N,GO!{:$I!#6Q2]!#6Q'MO3S<J!#6T;^!#6T1S<K!#SU/xO3S<L!#z^$<M!sj&<L!#6g:z!#zi8<N!'ljnHQ4\Q5HO!'l;TWQ5MQ5M!tl$!'l%02f!y$'y!y$%O!#G_`!#cl%n!tH'!}v'5v!}v/<9!}T'_!$4T/5v!}H6PQ<9!sF,!}H6VN!$4TJ!td&<P!ux$!$4Q%f0Q<C!|o$B!|o&!%i5/S<Q!#@}&r!sO-!$8K,1!#^D$!#@f5a!#T['2!+m[%!tV$!'um0!{c/<HQ<IQ<JQ<KQ<MQ!yV1p-0!yYF!#;/l4f!$%T/g03VnS<!t-8f4O6S<S!#}dKHQ<6!#m|&H!#o0,fO3!#}aQi364__p1pB0136!vA,!#9V/!y4$!wq$_Q;RQ1r!s+$m!#n=2!#;A4pB1136!$3K$<OQ:!&,c$2fQ<Of<!#Ysa<Qg03WRQ!#7'%!tY+3O6!|T'O4!s0'i372SBpB2137p+01df1!&fh%~i382Eq!sA$8i392H!s2%9!v>$7!%Dx$!#gT$b!&q69Q:f!#812fO1S<T!#81%U!#81CfQ<T!#81&T!#813HO4Q<U!#8-8VO3S<V!#GS/V!#GS6W!#8$'G!#GS1;h!#dD<rO3S<W!#GS-<W!#7j:t!#GSC!yt&!#W|U!#D~?7!|u0!#F1Y!}N:3O6S<XQ<8O7S<Y!t&'g03X;!sV6!tu5g03X_S<ZQ!#Ri%g03Y?!s`5<ZO5O6!#ExH!}\,WQ1i!#8L$;f2Q!#Ek$!#86$nf2Q6U!#87/!}S3!}M%!,+F&:sO1S<[O2Q<[!#Ey$D!}Ua!|L,n200212400001!#Rm-i3:2b0!|{$:!s[$4O6!}K%37!$i#+!$o8BUO!$o8HS<\Q:Jp!$h[$!#su%!t,$!s>,Q4s!t%$!%bJ&Q6G!vo&!tQAV!&@v%!$pZ:!#Sl'M!&FY%8ffgf_O2S<]!$|>%!t2@!&Uf$!%d0,!t7D2!t7%fg!t,Df0!t$Q!&P,$!%e}&NQ6FfcO2!s8,!t:0f0!swEkQ!#@y2n!#Kq/3Q!'/O%3S<^!#A,&!#lp$!&<6$!{X+!#A03_Q<^!sF,!#A05Yc!#A0JS<`!tv&<_!#A3-S<af0Q6KfdO1Q6!xN%1Q9=!#8:&1Q6Kfe!y6$!#wM%f;Q9|f2!#w<'!sb+O3e!#:L%7!wj3g!wj/f[O6Q6IQ<]O1g03ZCfgf_fCfWO4O6!{x$fVO6!{z-g03[dO6!|k%!#]e$;3cf!#>1$;!$#w11!$&h1{!sY'<3Hns!sY$<!sY?0127i3=3Hck!sS$=!sSE>3Hfr!sS$>i3?3Hpg!s3$?!#_O1!s`6@3Hal!sS$@!sSEA3Hm!tb%A!sSEB2H!ta%B!sRC!s+$r!u\7!$+1-!sF'1!w+:i3C3E!tm&Ci3D3Hka!s3$D!tNH=!uHEE2!sx&E!tzC!s+$S!sLH8!sL?212!,;]$!&m}$pi3F2m!vt%F!#B5$3Q!&AL<VQ!&Hn7!&AJ1!s>&!sF,S<b!&Hi/!s@+2Q<bQ8OQ8a!u&$1O2i3G3He!#Ct$G!tw/!#4]$k!#:L$12301!+_@$!uI$!+^j$k!s+$oQ8W!#9A$!&QM$8RQ!&M+%g03]ES<cQ!&QC'Q4iQ3tQ4if0O2S<d!#4G%<c!&Q}1TO2S<e!#z@$PO2f0O!#6Q$!sT9VO2S<f!sT%R!sT&!#5H%!$vL$4jO3S<gi3H1EpB113Hf1!ss0!'B&,S<h!#6s$8O!sk+Q4j!sl+ig03]fS<j!#D+$p,!#^K$kQ1Wp,1iQ3wO2S<lQ5`Q<kQ<lQ!sP+!uN'm!$W1$1TQ1YQ7W!#W+$n!sW$!sA'UQ1Y!&I;$<oO2S<p!sl$!,Se1!w8$O2O1S<qO2S<rQ1_Q<q!#`+%s!sw$r!$0&%!sY-!'D4%!sK$t!tl+f\O2S<uQ1_f\!#|A$<v!sh$!s9$]!s9&w!sV,dO2S<xQ1_fdQ3lO2S<y!sV$!s9$e!s9&zQ<jQ;n!w2->Q8m!w2%!&yL$O3S<{!sI1B!sI6|Q;nQ8I!s+$KQ8LO2S<}O2S<~O2O2S=0!#}k&;Q<{Q<|!uZ%!s9-8I!s95K!s95L!s92|!s_5|!s_5|!s_48I!sL&S=!s<2!sO$S=2!s9'K!s9+3O2S=4O2S=5!#PY$!s$'S=6Q5`Q!u[/!vo/7j!vL%]!vL'=7!{C1!sF48!t{1=7!u\4=7!u\4=7!u\4=8!s_58!s_58!s_'!uO59Q<j!uI6!zm-bO2S=:!u8%^!u8+!sU/BQ!sF5<!vq%=!tT-;!tz5;!tz5;!u[5<!s_5<!s_5<!u[9S=>!x&$!tX-!u_:cO2S=?!u?%_!u?+@!tK5@!tK5@!u+4!v=0!s|4A!s|5A!s|5A!uI;B!w|98r!t6%`!t6+C!t6&S=D!s~-C!t95C!u7@!t#5E!u75E!s|5E!u77S=F!wX$DQ!wXCeO2S=G!tI%a!tI+H!t65H!wEA!si4I!u45I!s|5I!u49J!|ADfO2S=K!tC%b!tC+L!#4@'M!t3-L!u1A!sl4N!u15N!u15N!u15S=O!w=$MQ!w=CgO2S=P!tG%c!tG&!ttA!sS2S=Q!tt5Q!tt5Q!tt7R!{B:w!t2%d!t_1S=S!tb9!sV3S=T!tb5T!tb5T!tb3S=U!vV$!t6:!vV-iO2!tB%e!tB+V!tB5V!tB5V!tB5W!u|7!t<0j!t<'f!t<+X!~L+Y!t+-X!t?5X!t?1S=Z!uY$Y!uYDk!tC'g!tC+[!t,5[!t,3\!uD98!'&s%h!ss+]!|2+^!sv-]!sv/S=_!t{$^!t{Dm!t{'i!{'2!sm%`!w%Dn!sg'j!z33aQ=5!tT$!s/$<jQ=1Q=4!s8$!s/$<jQ=2Q=3!s8$2Q=3g03^CS=b!}&:24O2S=c!t<$2!#Vu&S=d!#Bw2!sI3Q<~O2S=e!t6$dp+02;p,1gO!#Ws$2p!%xR$!#W1%=ff0!&wS$!sB-!t_;7!ur&23!t\+g!vF:28O2S=h!sU%4!sU+ifF!#zq,!t-$9V!sK%5!sK+j!sz0!sF5kf1f0O4O1i3I3H2!#V,$Ii3J2H9!s2$JS=lQ=gQ=iQ!+_3&S=m!s/'nf0f3O1Q=mf0fSO1Q5`!ug;:O2S=o!tN%6!tN+pQ8IfG!u>3!s]-<O2S=q!s]%8!s]+rQ8I!u0'!u%'K3H1!s3%KS=sQ!t%$!u&-t!s/'uf0f6O1Q=tQ=rQ8K!tM@>O2S=v!tM%:!tM+wQ8K!tM1S=x!tI%!sz%!tF-y!s/'zf0f8O1Q=yf0f[!vJ@?O2S={!tD%;!tD+|Q8LfH!xb4!#P#$2=!sN+}Q8L!v;3L3H1!$&P$LQ!so$!tp-!%/4%f0f;O1Q=~!yI1!t,3>0Q8I!tU3!zm0CO2S>!#wx%?!s]+2!wy4!t]&>0Q!wc'f0f\!w`%>2Q8K!t459!#MO$2A!s}+3!wQ4!s}'2Q!wB'f0f^!w?'b!w?3!u10F!}L'B!t/+4Q8LfI!ue>H!sZ'D!#4t+!wE3M3H15!s3$MS>5Q>4Q!w<'S>6f0fa!w?%8IQ8K!t;%!s1%!sm$S>7!uR0MQ8I!uR+S>8!#N5$!vK%!s1%!s]&9!tO,N3H17!s3$NS>:!sg$!tO+!#Nc%!sg&K!sg-<!{E+>=i3O3H18!s6$OQ8K!sg->f0fh!u8&OQ5`fBO2S>?i3P3H!$|E$3P!s+$O!s+$N!s+$Mi3Q3H1!#ly$Q!s9%!s+$L!s2/i3R3H1!$C?$R!s9'S3H13!s3$S!sX-K!s2/i3T3H1!tJ%T!sE-J!s2/i3U2X1!s2$Ui3V2X!sV%Vi3W3H1!#5V$WQ=eQ!#9N/BQ9L!x_%!#hY&S>@Q<~Q5`Q>@p+02<!#8r2>!#8r'>A!#8r2>!#8r1!#873>BQ=k!#4S$=p!tV0!#6M3>C!{q6WS>DQ!sk$!~R,>E!s/'FQ=jQ8I!#9B4!{H-;O2S>!#I[$27!t:+H!~/4S>!t@%KQ=j!~2+S>JQ=pQ8KfE!u9$r!}g9TQ=p!{;+Q>HQ8LfD!#5B3^!tS%9!tS+K!|{4!s+$LQ>H!z_+!vR1!#9B2>LQ8IfC!~?3!#8C3>M!#4o8SQ>L!#4o-W!#4o%MQ8K!s}5!vt-@O2S>N!t4%<!t4+O!v=9SQ>M!#4~-Y!#4~&]!#4~$>0!vO+>2!v29MQ>0Q!#8;,\!#3z-DQ!#3k+S>P!sW'!#3b&CQ!#3S+!s+$NS>QQ!#3@'CQ!#31+!s+$OS>RQ!~v$c!~v/6O2S>!}j%!~o6!s+$!~h/S!s24R!s2-!~H%!~;/W!s+$U!s+$V!tV$JQ<~Q=bQ8IQ<}Q5`Q8!&<f$!}W3?!}W,T!}W3?O1Q=jQ>C!#5w$>H!x?0!{~5U!wB6JS>V!sk%!}:-W!s/'XQ=sQ=u!{\$K!}@%>K!#?I4>Y!s/$T!{B$!#8M'Z!|a$L!|l&w!{v;=r!{v9!|a5[Q8I!}13BQ!#?u2!{s<[!{s/X!{s$!#A/%5`Q!{E%E!{|>BO2S>\!t:%>!tb+]!v+6^!s/$RQ>O!v+-_!#B:%!|&$_!tC&!{w$!vu%3!|&:S>!sN$!#:r+a!#>s&!|0'FQ!#<u2S>bQ>8f0f?!t?'d!t?%!|B%G!|B6cQ>;f0fB!t#&KQ>=!sA%Q!#<34!$_D%!|8&!|2%!|>5!|J;R!s24!|PG!#;e$!|P/WQ<}!|P$K!#Dc$Q8K!wa$!|P3@!|P,d!|P3@O1Q=pQ>U!#@i$=rQ>L!#:G8e!sN%!|3-f!s/'g!|,$!#EP%>K!#9s5h!s/$KS>i!|0$!#9v'j!{c$!#Hn$TS>kQ=z!sg$!y&&!#G~$!|B6S>lQ>!#@v-mQ!#8S$!z~$>O!{i:S>nQ>M!tN-o!#7V&tQ>OQ!zv&SS>pQ!zm9`Q!z</!y{$!yi&E!yi4!#7&+E!#7&3!yj%e!sm&!#6u~!#6u48L!y</!y%9>eQ>gQ>iQ>jQ!w\&lQ>mQ>nQ!vR0!vFHf!+,w$!}4&KfG!}e3QS>q!vh,F!}S6r!vk,F!#:o5s!vn%f!t='B!t=&!}c$8!}c&!vx%!w+5!v~/!w2r!,2s$013W!s0+!s:/C!s0&!#=j$Of0!'Qy$3W!um%!s6+O!vD%!s6+N!s+$M!s6+Q!s+$R!s6+M!s+$S!s6+R!s+$L!s6+S!s+$T!s6+L!s+$K!s6+T!s+$Jf>O5i3X2H!#Jx$Xi3Y2H!#Kp$YfLO5i3Z2H!u8%Zi3[2H!sd%[fSO5i3\2H4!s6$\i3]2H!$eS$]fyO5i3^2!%1q$3^i3_2!%1P$3_p!,pP%B0!'Pe'p,2HiO5!$JV$3!#=u'hQ6OO3Q4!$'6$Hn01!$:>$20100f0O!#JW$!$:t$4!s[&8RQ4jO3e!%/Y+1Z!'d8/8PO1S>tp!'Q2'>uQ8Wp!'M:$!$#L+<Q!s>,Q<cQ!sX+!th$!$#=->Q!$#-?>Q!#~w2<g!#~`5>!#~`/>v!#=y%OQ<iQ<j!#~#%!#~0-<mQ!#}i'!#}T$<rQ!#}&'!#|f$<uQ!#|R'!#|H$<xQ!#|4'!#|&$=0Q!#xK'!#v'$==Q!#sY'!#q?$=DQ!#o9'!#m4$=MQ!#k4'!#iG$=SQ!#gn'!#f[$=YQ!#eM'!#dO$=^Q!#cb'!#b|$!#bFTQ=bQ=dQ!#aH6!#a58=lQ=nf0fRO1Q=mQ=jQ!#M;%JQ>Jf0fT!#5;%HQ!#Ce%JQ>Zf0fV!#5D&Z!#3m$!#C`$!#]A3!#J_4!#D0<w!#It-Y!#8e%O!#_g'>]!#Z@;O!#:l'Q>0!#Ez+2!#Kr8RQ>0!#O1,]!#Et'!#Cy9D!#Y7&@!u;+x!#C,9Q>]!#FE+8IQ!#Kp%QQ>8Q!#KW$!#K>79O2S>y!}f$!#7A@R!#6u,!#7%-J!s24T!s2-!#Ar<!#V:$!#Uu9!#Ub8>DQ>F!#d|%>Ef0f4!#;5%iQ>j!y/'t!#J?%H!#@O&!wN7KQ>K!#PB-X!yi'\!sx&!yA$I!yi4!#HL1!yf;>!yf0[!yf&!y[$!sz$>x!yf<]!#JB-=!uG&xQ!#^:&>4!#Ie5z!sc'x!#Ie,{!#HL-c!#`i?G!y|'C!y|+|Q8LfJ!zX39!#|{$2E!uv@MQ>|!uv/!#II&IQ8KfJ!#JJ3!#?`+I!#CJ=I!#?],S>}!s/$!#CM%i!v~&?!yv$!#CMFL!s24!{D;K!s24!#?Y4!#ShY!#SU8>VQ>X!#5S%>WQ>HQ!#I3%J!{J/!#kn%!#5S%!y2'!#kB5>~!s/$TQ=w!y2,?!#Xu6!#j:$J!{Y4!#h|1!#J/:?1Q=}!#J/+?2!#Y=+!#iV$J!#Ps&!{_8S?3Q>2!#J8+?4Q>xQ!{@&RS?5Q>{!#QY%!#LT$!#K`9MS?6Q>3!tW-7Q>q!#QB$@!uh'e!~C&:!#Q%$CO!#Q%'}!z5'!yn-!#5~$?!#Q%AQ!s24!#65@T!s24!#6;N!#Q/?!#Jq=f0fUO1Q>fQ!#s-$!#Q'$w!w[9WS?8Q=r!w[-9!#`S+=wQ!yr&WS?:Q!yi8?1Q!xv/?3Q?4Q!x9%?6Q!w`'Q!#J|$!#Jc0Q!#:2_W!s24T!s2-!#NYe!vf,?8Q!v5/!v%I!#sV%5`!#8X%K!#8%&!#\#9x!#?K,3!#6D$!{j&!#?K93!#?K,5Q>6!#6{%H!#O`3!wF$c!#6e+G!#S19g!u-'C!#OA-;!#OAM!#N{4!wxf!#OG~!#OG~!#OG+!s0$X!s+$YfL!s6&Z!s+$[fS!s6&\!s+$]fy!s6&!#Xv$!#NoL>v!#NoU>u!#No+i3`1D!sJ$`i3a1!xX%a!s+/Q87!#Nb%VQ68Q7~Q!+/a%!$~;&p!+9b%Q7T!%z4E1JO3S?;!$m,1?;O1S?<!$m,$?=!$m,B?;Q?<!$m,%?<!$m,/f}O4Q?=!,k38LO3S?>O!$m&,?>!$m&51MO3Q1nf<!%5T<!+hL$!+_d9!$vNu<SQ4b!$l2-b!%OaL36S??!$to-f2Q4mO2Q;!%>A/!$tG-S?@!&$o%8p!'rE$Q<op!+6%&A!$ixA!$}[B7!#V%,!,F_'2!+7w$?AQ!+Fr'GO2S?BO2S?CQ87!z3$!#V/'!s^$!s>,Q4sQ9?Q?BQ9?!{M&61f0!+AQ$4!$e%'g03^_Q?BO1Q?Ag03`?!+1d9!+6{%cO!tz$O6Q15!$al$!s>$O2g03a\!s2%1!$c8%2p!+>+2!+IP6OO2S?DO1Q?BO!,RD1p!+>W&?DO1!sC/!#YB,?D!#WY$!$:}$!sH+!++#,!sH:EQ!+=e<?DO1S?E!&Y$4?EO1S?Fp!+=e5?FQ!+=S-?E!&Xk;!+=S7!tA%GQ!'AA+!+=S,?G!&:l;!t/2!+=BG!s,1Q85O3eQ3WfO!-RZ$G!x-3!,d-1Q5}Q7q!vj+!+HJ'5!+HF5Q3WfP!+TP$?H!+TP-!+HJ-?Q?H!wc-!+HD-C!sA4!+TP,!+H>,!+TP1?H!+G|1!+TP$?H!%En3!+TP9!+Gn,!+TP$V!+TP<Vf0!t?$p!+GES!,]U7!wU%!$cm$!+ZM-G!+ZM/f0O6i3b3Hg'pB013bi3c3ai!s3%!$nk%!$fc0!t5%!xH,RO!+Z50!,=t-p!,o^$Q!,=XOp!-7`$O!,<u/!,5hlS!x=%S!,5hF!x$/S!+bh:!,61~Q6nO3e!+g8'!+ae$6i3d5EbasepB213dQ7Dg03c:fPf8O2!}+/QO1Q7Gp!+A\&Jp!,/r%?IO3eQ7Ag03dWS?!s>$!,I$-8Q7@g03f4S?K!s=&7HQ3NQ7JQ4rO2S?LQ18!#>A'Q5lO3!#=\'!s4$f6!+AE+7HQ?LO4!'c[$!+iB%Q!,1@+!&A@+!,1I$5kO2S?M!+{r+Np!#:R&N!+{u$!#9k$O!#AJDDO3S?O!#AJ2OO1S?P!#AJ%Q!#AJCOQ?P!#AJ&P!#AJ0wO4S?RQ?Q!#AM8FO3S?SO1S?T!#AP,SO1O2S?U!#AS2G!#AS$6O3S?V!#AV;HO3S?W!%@Y0?X!%_nN!&#]E!&1>&5kO2!+v_$!&19'!%X\I!&FC$5k!&16$0!&16$!$za$Af0Q1\Q8!zQ$OO2!#Gr$!#A'T!t7+Q7J!t8%?L!-#Z+!yj-Q7K!u@'!sH$!+p}'!zH3!,-p,!z>$7M!z%,tQ1BQ7HO2!sd'O9O6O6Q6}Q!|N2jfJQ6|Q!|H+1UQ3TfJ!|<-j!|<0jO3S?Yf6Q3UfJfF!%u21!yu/?TQ?UQ?VQ!x_}i!x_'!&7813SO2!-2uI!xr3i!xr'!sj%!xr+3PO1S?Z!xk`?YQ3TO3!%wJ$BQ1UO2S?[!wa'w!wa26pQ7CQ6v!wb1iQ7C!wc,6p!wc/6pO3S?\f6Q3jQ7Cf9!wd~!wd=!wj2fO2O3S?]Q4f!wr3f!wjV!wm&fO2S?^!#@g+!wz%!#@v+!x#&Q!wxc\Q3iO3eQ!wm+!,[w1g!uZ$!,fo/!,nA-!,e{'!,g?,T!#:Y,!,Og,VO!,\[,U!,OZ'f3Q6rO2S?!+BQ$!,O8%U!sj'!,O8,V!,O85WO!,O83X!#@`2X!,O8/X!,f{/X!,f{/X!,f{/X!#@N/XQ!,f{-XQ!,Zg'W!,f{,V!#?;$!s,IQ!+p{3300!#Dl4!+q8%T!#Xw%!,Nf%S!,Nf1VO!,Nf@?_O2O!,Nf9W!vP3W!,ZdGf5Q6tO2S?`!t%0!#JK1f!s4,!,f\,W!,f\/!#IwD6iQ?`O2Q5vQ?`!,f\A!#I\2!sX$!,NE:V!,f\,!#I]e!,l>3!,q<C!s-$Y!s-%3:S?aO4!#:a2gQ7BQ?a!#5~0fQ7!#;g,5g!#:c/gO3S?bf6Q3gQ7Bf=!#5~~!#5~4?]!#:Q6e!#:QU?^!#:J%e!#5ImbQ3f!#5I/!#Ho/6mQ!#H^$!yc%!'/J$dQ!-7]%?cQ5nQ5aQ3P!-I7$?d!&PV$?eQ6mp+!,Y7$!#ZZ$QQ?cQ!s>,Q<`Q<af0Q!sY$Q!+c'17MQ?NO4S?f!#HW+5aQ3o!&BO%8!#A2'4!,3C3!&_$$!&ej,!-io'!|5$!sg1!-^Q67N!uS%gO2S?h!wE,!s}%1rQ5\!#WL%!-Pm%!t#7P!#IwDEO3S?i!#Iw2iO1S?j!#Iw%k!#IwCiQ?j!#Iw&j!#Iw0xO4Q?k!#It8GO3S?l!#dC/l!#dC&?WQ3k!#L|$C!#I^8IO3!ue$!#d66Q!#bO%!&JT@!#C}G!%Z$%!s5%fQ;PO3Q5^!,AM'!#?f05^O3Q;l!-P,O!s+$!&5:3!&iY$m!x[$!%m$%;R!xO&O2!#?{'!x^$;mO!-[:7!y/%P!yh&<eO1O!&js/1LO3O3!}p`1rQ5D!tv21mQ?gp!,ZH&!u$0Q5D!&Kt&Q!&[8$?g!#87$!,Zt$!-Zh&!{F&!s}3!u?%4!/I1$?m!{]+S?n!t5&S?o!vb,5a!v@'!{x-!|y%5aQ5\!sB&!sU&f0!sM-f2Q5aQ?!~I%g03gPQ5\Q!t5%3O6!}:,!uD2m!'d6'!-Of/!}r3D!}r'Q?h!vH1!tR$eQ7OffO6Q3Q!~g$!,AK<Cp+01Kf_!-PI,5aQ?N!sr/!#4h+!#50&?f!|J&!sH%p,1pfn!%_J'7!#7$4!-ND$!#;D%p!-ND%!#QU%5!#7C$!vV$!,Dx%!#^T1!&O13pB2139i3e2K!#w|$!z7%\i3f1!#uo$fi3g2K!#y+$g!su?!%G0$h2K!#tM$h!sREi2R!$EP$ii3j2E!s2%j!#`W6!s^1k2K!sR%k!sRC!s+$9!sL+!%J^H!vC3:i3l2N!#zo$l!s+%i3m2Hs!s2$!%HT$!,Hu%!ujEn4ai!0I]$3n!tf20!%IV7!,Ik%!x7B`!x=,2`Q2}Q2~Q3?!$+1$30Q3>!$?0$32Q3=fA!s1$6Q3<!s/$3Q35!#:=@fOO3S?p!#::2pO1S?q!#::%r!#::CpQ?q!#::&q!#::0CO4S?sQ?r!#:=+9eO1S?t!#:0+9e!#\{$u!%cp\!&$Q<X!&5_O!x,$!%a`';Q3]f1O2!&5e1!%a>+WfW!/gV-[O2S?vO1S?wO2fWfC!#8H/!&`DH!vK/?tQ?uQ??Q!#wW+fWO2Q?w!t'$4!t'GO4!xy$7Q3;f9!s1$9Q3:!tAA!%rQ~!%rQ7!&-$$!/2s'?xQ!%r4/?x!#{VN!%qD0_!-rA$!%q>%!&ei$!#{_:!%fY%`Q!x3%!0PT$Q?y!&;D$4!x:e!{G\!%jc+Q<!%ieQ;f1!u|$!'Nr&<:!{29_Q1aQ?y!ug$f;!zxIO4!s$5i3o4Hend!tT$oi3p4Hst!%Wf$p!#8PDq3Hsc!sS$q!#8QGa!#8Q6!sy1r3H!0Z-$3r!sSC!s+$b!sLHc!tGEs3Hs!#tr$s!#:#1!sy90!#:mB!s+$1!sLH2!sL?212mi3t3Hm!%a=$ti3u4bai!s4%u!sg$qi3v1!$4`$vo").
Qed.
End KILL.

Lemma fg_st1 X st L BL LS g p ai (INV : INVL X st L BL LS) (Hg : s_groups st !! p = Some (mkGhdr (Some g) ai)) :
  let sc := m_sizeclass (MR st g) in
  let cnt := m_last_idx (MR st g) + 1 in
  let st1 := if sc <? 48 then set_usage sc (usage st sc - cnt) st else st in
  (exists U, st1 = upd_ctx (fun c => set_usage_map U c) st)
  /\ (forall sc', 0 <= sc' < 48 -> usage st1 sc' = if sc' =? sc then usage st sc - cnt else usage st sc')
  /\ (forall sc0 v, c_usage (s_ctx st1) !! sc0 = Some v -> 0 <= sc0 < 48).
Proof.
  cbn zeta. pose proof (ia_usage_keys _ (proj1 (proj2 INV))) as UK.
  pose proof (g_sc _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ _ Hg)) as SC.
  destruct (Z.ltb_spec (m_sizeclass (MR st g)) 48) as [LT|GE].
  - split; [eexists; reflexivity|]. split.
    + intros sc' Hsc'. apply usage_set_usage.
    + intros sc0 v. cbn. destruct (Z.eq_dec sc0 (m_sizeclass (MR st g))) as [->|NE].
      * intros _. destruct SC as [[A _]|(A & _)]; lia.
      * rewrite lookup_insert_ne by congruence. apply UK.
  - split; [| split; [| exact UK]].
    + exists (c_usage (s_ctx st)). destruct st as [c ? ? ? ? ? ? ? ? ? ?]; destruct c; reflexivity.
    + intros sc' Hsc'. destruct (Z.eqb_spec sc' (m_sizeclass (MR st g))); [lia| reflexivity].
Qed.
