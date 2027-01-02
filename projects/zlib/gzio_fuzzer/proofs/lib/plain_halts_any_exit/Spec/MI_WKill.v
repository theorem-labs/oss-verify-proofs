(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WKill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WKill () := KReplay.lz_vm "#$vMC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4Spec6Malloc4aptrI47Corelib7Numbers7BinNums1Z00!t:l1M!t7,4Init5Logic2eq!t3n8m_maplen!sxgI_Inv2MRK!v??1C:!t8c8MI_WKill4KILL;kill_nested!vP:x00!s@83and!sA49Datatypes6option!sH>4prod00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!yn>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!zYl7s_slotsK!weC1K!weA1!{Bl5hostsC!t=;3fstC56Stdlib6ZArith6BinInt1Z2le!v9l:m_last_idx!uRl6sstar!u6?t!u6l;m_sizeclass!#33?2!sD=8positive!sKI1!sKG3!whmget_stride!vp<3mul!#:8lUNIT!u5msize_!wf$!ywl4gend!v'=add!#3Aldec_hdrK!#8]:1K!#8];1C!sA8not!#:Wr7hosts_K!ume7MI_Geom8!sx%okI!ymlghdr!#?Vns_groupsK!tpq1I!zek8!tn$_ok00!x_s<K!#:p$_some!t's5gslot!}dl8ish_nes!{\ug_!#<4$!~h<div!sC=sub!#<n<snd!#>&lgbase!sumknown!uN<4la!u2n7byte_of!ve=pow!#5>76eq_i!tXg!#4A&;!#4A$!vkq!z[$hdr0!#8/9q01C4!uq&9micromega;ZifyClasses7rew_if!v@=4of_N!skB5mkrel!vf87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tr<>pow_po!sN'!#LQ74True00!sj<:pow!t6'!ud59SatDivModCZ_div!sP&!s,&!#HF<list01I!sw5:ZM!vh,!tX$!xv$!#My>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A1!#P:C2!t3E3!wj<8B!ul&!sH6!{?-CZ!sT$Checker_sou!xG?bool00K!sFA1!t@A=!t@0C!{7<4fi!#9\m6cnt_of!#DJk2IB!#6J78!#:2$_r!#FTk6shadow!#FVp!sz%!trl7cellval!tsn9cell_read!#Z\&!{}&;from_!s2%!#B<;2i!#N_m!wG&K!vLt!#b=s8K!xH&!#3@D5!#5?H!#61E4!#=F;7div_mul!#7lE7!#>O75False!yli!#EC$g_alig!#FZ<6modulo!ySl4rd16!stmaadd!#\s?!#[\l3rd8!|n<4negb!#I$<eqb!tVl5guard!wWo32!u0=lt!u0m9get!#V@$!t>=op!#hSl6g_meta!#8vloptr_!x:pm_mem!sul<get!ui$_rec!xB>e!u8m7testbi!#h,l7m_avail!swofreed!#_=larea!#=pm7area!#Bjn7s_areas!tpn_check!|Xmc_secre!yMm3ctx!#HVA2!#7d<andb!#@]d5STree5stree02!z-l2ev0!#BKl2ev06!stl<undef_reason03!#Eq&7tactics<f_equal_help!#WIBmod!#WIO!#Ou6!#WI:2!#CdC5Psatz06!sOK4!#D7=3Pol!#S@E!sp&!#Rw<3nat!sEC1!u|N!#F;E6!#5}lmeta!#F%nis_par!#zgmslot_start'!ttl4one5!stmtbit!|F+5Lists4List2I!#OR,!s>%7ListDef3map!tOl3bl!#8Dl4cptr!til5b!#pBo6x_pe!#j[n>!yu-_eq!#id7!#f_$!#zT89False_!#[;n9g_presen!#C5ms_meta!$#Pl8ia!sxm!tq$6NSLOTS!z7mm!#wSqa!#C5$!#^`lregion!#\kns_!sz%!xVm;i!yP%k!{Gj!#3h$PGSZ!w`mfrontier!tnl5s_ctx!sul8a_nslot!|:m4o!#7Ii!zG%a_nex!$#ls4K_c!#MDl;c_init_don!$=;l>c_mmap!$Ai$!yWn@c_free!#U;$hea!|Im<c!#S~$!#Y%pB!s|/!v+%!t&lG!t&0are!t/sBc!t%&lloc_shift!x7o!u,,!x7p!t$0t!#Y@nB!w74!#4#l8c_active!~6ounmap_seq!s{l9c_bounce!upm5c_seq!#>;k8brkstate!#>=m5c_br!#I~l7c_usag!xYf8MI_Arith@!$F2+!wg$d!t&iWFree:guard_tru!$IE<8eqb_sp!$Tv-!#T[17reflect!#Rpm5g_top!yPl5rkind!yMn6r_kindK!tor!#r1l;round_up_pg!|;mr_le!#vO=leb_!$Uef!#Pv&9!$Px$_!|^k!{Z$=!{Z$17_arith!{]=lt!{]B8BoolSpec!$4n7!#^N75!sOK7!|Xl4g_sc!#E}r2GO!$bq8or!#^Uon_list!$$MH5!#\;'4Bool!s'$=andb_true!$AK?6ltb_lt!$$JE3!sj<?mul_add_distr_!$%?F:!sJ<!$;=$2!sjF1!uK=eqb_!#>^f7MI_Read=!#r'%_!#U{$!$MVrK!#BU%!$,8;!#w5&!z777and_ind!$Is8or!#\ZlKit=!#{s&_refl!#5Em!$Jr$mem!#PeuMR!xxm9u16_byt!#DYf!sz+rd8_!$P[$!szl8!sv$_a!#h6+!$KT'div?!#qN$plus_full".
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
  ltac2:(KReplay.run1z_chk (kr_t_MI_WKill ()) [] "#0g`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p200g0000S10g001>S11g001\S12f2O1pB1000!s+%Q12f1O1g002gS13Q!sP$3AS14g004SS15p,2stp,1gO2S16O1S17g005_S18O3S19g006=f0!sj$7YS1:Q10!s%$:Q11!s%$!s8&g0083S1;Q13g008NS1<g0090S1=!sG$1O2S1>O1S1?g009PS1@!s>$>g009dS1A!sj%:8g00:VS1Bg00;4S1C!u'%;MS1DO4S1Eg00;fQ1BQ1Cg00<GS1F!tV$Dg00<eS1GO6S1HQ1>O4S1Ig00=CS1J!t:$EQ!s?+Kp,1pg00=\S1Lp,3st'O1O6S1Mg00>mS1N!ti%?OS1O!u7%f2f1O4O2O3S1PQ1;g00?oS1Q!sd%f0f!s@$RQ!uz$Q!u7$A>S1S!tz$1f0O3S1TQ!s6'p,1pO3S1UO3S1V!s[$;g00A[S1WQ18f!vN$XQ1Wf1g00B7S1YQ!wu&f2O2S1ZO1O!s/$[!t@'0p,1pQ1O!t/%Q1Tg00CKS1\Q1Z!sv%]O4O3S1^!t=+D[S1_g00E7S1`Q!xo%aQ1`Q1ZO1S1bO2Q1_Q1bg00FLS1cg00FjS1dQ!s%'g00GOS1eg00H4S1fO1O1S1gO1S1hO1!s4%i!tv%j!tv'1g00HYS1k!t4&lg00ImS1mg00JJS1ng00KXS1oQ1b!u[$3Q1Wg00LlS1p!ts&qg00N:S1rQ1]Q1lO2!s$3i203bpmpB0120O2i212ip!s4$!v$$si222!sE&2S1tO2!{0'tQ!{K=!u8'2f8!{x$NWS1uf8!xp%p,1pf7f6O5f7!yB$!u/$;Q!yC$Q!y/&!xX%!wy%^Q1j!u#,S1vO2!t}'!tw'!tn%O2f!tL%s!ta=?Q1MQ!zt$Q!zo+3!zo'!sK$!zg,3!s8&!z5&Q!y~&Q!yy-3O2S1w!yy%!yv<Q1\Q1w!yq%xO4!s|&;!yI$!y\%wO1S1y!y\&yQ!xy%!xv+Q1k!sI&zQ1mQ1nQ1oQ1y!xb+Q1qQ1rQ1xQ1z!xP5!vJ1!w|H<O1Q1uf<!ww-;f:O5f;!ww,!wLB!w@I5!w@:5!w@E5O2S1{!w@G{!w@%|!w@8{O1S1}!w@&}!w@8!sI$~!w@-}!w@4|Q1~!w@=!v%H6f2!v%86!v%3WQ18f2O2S20Q1Wf2!v3/6O2S21!v3F21!si%2!v3721O1S23!v3%23!v37!sI%4!v3,23!v3322Q24!v3;!zEH@!zE%@!zE-?f>O5f?!zEL!w9@8f4!w988!w984O2S25Q1Wf4!w9/8O2S26!w9G6!si%7!w986O1S28!w9&8!w98!sI$9!w9-8!w947Q29!w95!uz?9f5!uz61f9!s8&3!u:$!#=3&1O3S2:Q1UO3S2;!v=05O2S2<Q1Wf5!v=/9O2S2=!v=@2:!v=$=!si%>!v=8=O1S2?!v=&?!v=8!sI$@!v=-?!v=4>Q2@!v;5!zHFD!zH%D!zH-CfBO5fC!zHL!wF:;f7!wF64f<!wF84O3S2A!wF$!wC0!zC$BQ1Wf8!wC/<O2S2C!wCAA!wC$C!si%D!wC8CO1S2E!wC&E!wC8!sI$F!wC-E!wC4DQ2FO!zX7!uk'5f=!uk85O3S2G!uk59O2Q1Wf9!uh/=O2S2H!uhAG!uh$H!zY%I!uh8HO1S2J!uh&J!uh8!sI$K!uh-J!uh4IQ2KO!z'UH!z'%H!z'-GfFO5fG!z'L!vq'7f?!vq88O3S2L!vq5!yG$MQ1Wf<!vt/@O2S2N!vtAL!vt$N!si%O!vt8NO1S2P!vt&P!vt8!sI$Q!vt-P!vt4OQ2Q!y\6!uW19O3S2R!uW5=!yJ%=!uT/AO2S2S!uTAR!uT$S!yv%T!uT8SO1S2U!uT&U!uT8!sI$V!uT-U!uT4TQ2V!yHTL!yH%L!yH-KfJO5fK!#4MN!v]-;O3!vZ5!xt$WQ1Wf@!v]/DO2S2X!#;G@!s~'<O3!vg$X!ss%Y!vg8XO1S2Z!vg&Z!vg8!sI$[!vg-Z!vg4YQ2[!y;4!uA'A!xu%A!u>/EO2S2\!u>I=!u>&\!yS%]!u>8\O1S2^!u>&^!u>8!sI$_!u>-^!u>4]Q2_!x}RP!x}%P!x}-OfNO5fO!x}L!vG'CO2S2`Q1WfC!vJ/GO2!vGI@!vG%!s^'HO2S2a!yI%b!vS8aO1S2c!vS&c!vS8!sI$d!vS-c!vS4bQ2dO!~~4!ts;A!ts1IO2S2e!x~%f!ts8eO1S2g!ts&g!ts8!sI$h!ts-g!ts4fQ2h!xFPT!xF%T!xF-SfRO5fS!~EO!u|;CO3S2i!v#/KO2!xX$!#MN6!sI&LO2S2jO1S2k!v,&k!v,8!sI$l!v,-k!v,31\Q2jfHO2Q2lO!}j2!tD3MO2S2mO1S2n!tD&n!tD8!sI$o!tD-n!tD7mfIO2Q2o!wPNX!wP%X!wP-WfVO5fW!|pO!uM3OO2O1S2p!uJ&p!#QD7!sR&PO2S2qO1S2r!#QP,`Q2qO1!u[7qfLO2Q2r!{x1!sy0QO2S2sO1S2t!sy1s!sy9sfMO2Q2t!vTL\!vT%\!vT-[fZO5S2uf[!{%O!u,0SO2S2vO1!u&1v!u&8!sZ'TO2S2wfPO2!y>$!#Z_%g00OhS2x!u@E_!u@%_!u@-^f]O5f^!u=FfUQ2x!t%<^!t%%^!t%-]f\O5f]fW!#^k,!#Jm9W!#YG9W!s8&!#YG=WO2S2y!#7}@!#R#$y!tV$!~t'!#5l'yO1S2z!z{&z!z{&!s$/!v,1fQQ!w1,!ut']!ut%]!ut-\f[O5f\fVfR!utCVfR!ut8V!ut3WQ18fRO2Q1WfR!u{/VO2S2!#\DF2{!t]$!u{4{O1S2|!u{&|!u{<fMg00PBS2}!|&-!{m$UfQ!u]CUfQ!#k#%2~!u`0MfUO3S3!vn+!#CX,MO3S31!#Th$3!#AC0QO2S33Q1WfQ!v%/UO2S34O1O2S35O2S36!v/:31Q1\Q34!u/$4O3S37!v2034O1S38O2S39Q1_Q3!#X,$S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2fEQ30!y4-!#W@+0!xM,2st!|~$3g00P]S3@!tm%f2p,1pO3O!}%$1000S3A!sZ/!sk%!sU+1!sU,!t7,!s~$S3B!#s$%3B!sg/3f2!sg/3!t>3g00Q6!t5$2f1n20010!s#$12!s-%0i231!#jt$3i241b!s1$4!uf&3ApB1123!s+$4f0fO!~6$!um0O!~1$!tP+O!u9/!sL,PfX!sL/P!sL'!z3&`!||%`!||-_f^O5f_fYfUO2O3!#P[%2stfRfZ!sr/S!sr'g00RNp,1X!sM$p,2LSp,2IGfTf\f1O7!#6F,!yU%<g00SaS3CO1Q!#u4$3CQ1A!us$EQ1HQ3CO4S3DQ!#t=-!s:%EfUg00U1S3F!t<$O1O6Q1NQ3Cg00VCS3G!|:$0f]O2f0!}#$3g00WSS3H!tq1f]fUf0O6O2i252ai!wG$5!#:g%!t|0Q!tw13DQ3EfVQ!tP4Q!tK+^!tK,Q!tF4^fV!tF%!t@%!wP&e!wP%e!wP-dfcO5fdf^fZ!wP'!tcBX!tc?`!tc?`fX!tc%!t/AY!t/?aO!#;A$!t/8afYf!sZ$!ud$i!ud%i!ud-hfgO5fhfbf^!ud'!tU<[!tU?cO2f3!tU;df\f4O6g00Xg!#4s'0Q11fefaO4S3IfY!#6z/!#|k%Q1IQ!#{R$Q1L!tI+S3J!#7A%3IO2O3S3KQ3@g00ZD!|'$1O1S3L!vs,?Q!sW+!tF+ffb!#:Q%3L!sK<gfc!sK%!#b#'!sJ5hfd!so+f1i262_H!yy$6i271!s1%7!#4A$n21!#4?$1012!#4H%i281apB2128Q3Kg00[Z!vV'BLp,3ISHp,1pp,1gfffbg00\lfjf0O:g00^DS3Mg00^aS3NQ3Ng00_>S3!#8o%!#3/$S3PQ!s8'g00_[S3Q!#9b'fO2O1O3O2Q1n!s'+!{T%!}E,g00`jS3R!sY$!#<~,UQ3NQ3PQ1cQ1eQ!#|J%3SO2S3TO4S3Uf0O3S3V!wM'1g00b9S3Wf0!sZ'!s%+!sc&XO1S3YO1S3ZO1S3[O2S3\fd!y1&WQ18f0O2S3]Q1_!sl&d!s%:!sx&^O1S3_O1S3`!#~-$O1S3aO1S3bO2O2S3cO2O2i292v3!wr$9O2S3dQ1;Q!uhA!t1,eO2S3fO4S3gg00bWS3hf0Q18!#?5&!snAf!#>$$iO4S3jQ!sa%!s='!sf&!ud%g00chQ3eQ1cQ3`O1S3kO2S3!#Ns'S3mO2i2:1q!ye$:g00dES3n!}y$!xa,gO2O1!#=t&!#6r,!wn-Q3\feO3Q!v:%!v4'!uA/3gQ3hQ3M!u>$!uA$!yy'!xb%o!yh/S3p!v+6!uc$Q3p!ud3!xT$Q3!#NK%3pQ!uX,!tZ&8f0f_g00daS3q!#;G4Mf_fgf<O7O6!t>$d!u/J_!{n1S3r!u+=r!u+:r!u+&r!u+0!t>9`!}-C!wY3f!wY53m!#8$%q!#8$$q!#8$,pfoO5fpfj!~D$3f1!t&?h!x]6!sT=i!sT2!w$4f4!vZ;f4!vY325Q1_f4!vP-!uJ&u!uJ%u!uJ-tfsO5ftfnfjO2O3!#C{$!#=8'!tt2k!tt+!tT0U!#CY'!sO%Wf1Q3[O2fl!s=&XQ1_f1Q!#3#$!{^6f8!uS<8!uS4BQ1_f8!uS5y!uS%y!uS-xfwO5fxfrfn!uS0!u0-3!u024!u0$S3sfo!vk2!u3-!sT+5!u^%p!sQ&<Q1_f5!sQ&!u\5<!u\<<!u\4MQ1_f<!u\5}!u\%}!u\-|f{O5f|fvfr!x11!tt'7!tt%r!v_2!tt:?!tt<?!}Z8f!#zk$f?!t{0!s|3@!s|<@!ur4WQ1_f@!su+!up%p+01B!us$!s0$!uv,p+01Ap+01@O5!s2$fzfv!}V$0!tR2B!tR<C!tR4`Q1_fC!tR-!sY3D!v'9D!v'%D!s`&!u2,F!u2+F!u21Ep+01D!u2%Ef~fz!u23!t=$F!t=9G!t=%G!t=&g00f7!s]$!#@|,fy!vP$f}fVg00gIS3t!y/$!#6A6yO3S3uO!#7\/v!u=&1fHQ3vO3S3weQ3wQ!sm%1rQ1Y!$<R$3x!#<n-y!s]'p,3cntQ3!t&$zeS3{Q3z!sd'a!sL,2scQ1aO3S3|eS3}Q3|g00gcS3~!sH$!#UY,|O3S40!#r6%!#A>%hJS41Q40O1S42Q41Q1UO1S43O3S44g00hhS45!#>m&3Q!yb$4!s1%1O1!s?$Bg00iM!|F&41f1!sI$f0O1!t6&B!#Sv$g00ij!#EW$O3i2;1ypB012;i2<1x!s1$<S46Q40Q42!u^&4!xz$UQ43!s7'3O2S47O<fpO4Q!tp$jKS48!u,&9!#;F%!sM%:Q48!ut,~O3S4;O1!sI'1Q4;O1S4<!xn$jnQ3eQ3kO2S4=Q1_Q18Q3eO2!#<?&!s?$>!s?'l!#U>&!#V\%4?!sN'eO2S4@g00kVS4Ag00l2!t#%f1O3pB!#H8$=2Ha!ug$=S4BQ4@Q4A!sf'!t$/!sF$Cg00lVS4D!z55!~:%3S4E!z3'4F!z@&!uY%F!s1+!sD%G!t4'M!ss9DO3S4H!ss+I!s-$!ua1!#<y$g00mGS4Jg00mgS4KO1g00nSS4LQ!s3&o3S4M!sP%oQS4NQ1!$9#$4Of!s:$oS4P!yY$O4S4Qg010MS4R!s8$g010kS4Sg011OS4T!s;'2:S4Ug012YS4VQ4Vg0139S4Wg013YS4XQ!sQ&Q4UQ!sG$Q!sB$4=S4Y!sB;aS4Z!tt$15LS4[!uT$8O2S4\g015oS4]g016VS4^!sA$fO2S4_O4g0179S4`O7S4aQ!t,9Q!t$$Q4_Q4]Q!sf&!#Hz%2S4bO4Q!sf%cO7S4dg017YS4eQ4VO1Q!uC9Q!t:Hg018;S4f!s7$bQ!uK&!#3g'4gO3S4h!tM&O7O8g018^!s|,WO2S4ig019@f0f2Q3tg01:2S4jg01:RS4!{q$lQ13Q!s9$;2f0f2O2Q4kO3dg01;!ub%8f1O3O4S4mi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!|0$Ai2B4__x!#Cg$!#45$!#BB$]Q1Wf0f!uJ$!zm$oQ1!#iN,rf2!ul/p!{/012!#_H$Bf0!#cx,p+01LO2S4qO!{u$HfsO3i2C7__arith!tm$Ci2D6__sat4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G5cstr0!s5$Gi2H4cstr!s4$Hi2I3Hf!sA%Ii2J6heq_sc!s6$Ji2K7heq_cn!v8%Ki2L5heq_!#Mo$L!#:n+}!~G$f}g01<=!uE/BO2S4rO1O2O2eO8!#;d'!#xL4yO3Q3NQ1\Q4rf}O2g01=MS4sO2O4Q18O3!#Ve$g01>YS4tQ1A!s_$CQ1Fg01?7S4uO4S4vg01@IS4w!t6$O1Q4vQ13g01A[S4xg01BnS4yg01DAS4zQ4uQ4ug01D\S4{Q4u!~G$E8S4|Q1@Q1B!sG$vQ1J!t;+Q!t6%}!u0,2O3S4~Q!tA+O6O5!#=1+2O3!uC$FIS50f1!#:3&4xQ4yQ!tP'Q!tK&Q!tF2!t5/3O3f!t&23O3O2Q50f2O1!#Dp&i2M1g!zk$M!t6P2:!u8;1!t4'0O1O3f0!#Zh$!sT$3st'!vQ$G\O6!xK'!#iT&R!#i?-!#:G%51ei2N1v!sj$N!#Q|$!xG%Q51!{y$N!s+$8Q4t!s>$!y>4{O!$%b-!#9+$2S52!#Dy$2S53O4S5!#i@$3!s`$mQ1n!#9i,o!uP,|O3S55!#Am-O2!sV$k!t-/EO2S56O1S57p+01AO2S58O3i2O1!$Vg$O!t{%f{!tC<1rQ1rQ3o!#:w$59Q58O2Q!tI458O!#Yr$!uu%!#yH052O1O1S5:O!#S%$!t6+m!sG'6!sG%;!tt+<!t>&=!tU055!s=&>Q1mf0!sT&!t^/O3i2P1z!tY$PQ!#D#%}Q3|Q!#C[4}O3S5?!#C[,Q41Q5?O1S5@Q43O3S5AQ!#CI>46Q5?Q5@!#B@%5@!#BQ'47O<fqO4Q5AQ49Q!#B-0!x^%3S5B!#B1-5BO1O2Q4=Q4?Q4BQ4CQ!#@H:CO3S5C!#?S&5D!#@H-5DO2Q!#@=CEO3S5E!x21!#@:4!s%&4JQ4KO1Q!#@1%Q4M!s<$!s+%NQ11f4O2f2Q!#?}+5Ff!sA'3O2S5GO4Q!#@1%!#<u?g01I5S5H!vl$!s+$4_Q4bO3S5I!#>G&!#bH%2S5JO3g01IXS5Kg01J?S5L!s_$!s+$!#=\%!s+%!s`$3^O2S5MQ5JO3Q!t2/5JQ4_O3!t7$O3Q5MO3!sK$!#>#%Q4iQ4m!#<p$!#<d$!#<[$!#<S$!#<K$i2Q4__x!{i%Qi2R4__x4!s4$R!vj0!{b-!#<p%5Nf2O2!{M/f3f!~+'mf2!#u_$O2!#kb$f2!#Sx%!#<v'!s+$Q!s+$Rf0Q5EQ1np+01I!|j&!~m-MO2S5OO!wj$!#=$$!#<v$!#<l$!#<b$!#<Y$!#<Q$!#<J$!#<@$!#<5$Q1k!~+$S5Pf_!#nR%!~%'5:!#4w%!yk%!#3E/O!#5Y+S5Q!z4&mQ5P!#5R'RO2Q5Q!}|+Q3n!wa$=!vS1nQ3Mf0!#5F;FO2S5S!#?i$B!vG%!~f$!#4A-5;O2S5T!s~5!#4@0S!#4@$U!sq&!#6f1!#4&$!t155<!s~03kf0O2S5!$EN$mQ3kQ5UO2!sb3!#4U74;!#4H/<!#4@%W!#4@B4;Q4<!#OZ&<!#4@0rO4S5XQ5W!#4C8AO3S5YO1S5Z!#4F,Y!||%[!#4I2!#LS%S5\!sS'I!#4%FF!#db0!#Ou15]Q!#3{9Q!#3HG!#3=&[Q11!#Q1$5^Q5IO3Q5K!~S1^!~S$S5!#3g$!~JNQ!~$23kQ5N!{6&V!$3,$!#GN0p+01J!}D5NO2!$6#$!}AZ!zp%5<!u]$!s'$g01Jb!s8%!yj0!xa/5ZQ!x925\Q5]!w65!#7s$Q!#Ph+KC!w=9!wT@^Q5KQ4\!#MJ&6!w#;!vm&3kQ18O3g01KgS5`!#b8&!v@YO3!#4P/!~B$5=!#3C,5T!{\%2O3eQ57f`O6!#4e+5>!#@y1f0O!#K^$7Q3QQ52O1Q!#nz8{p+01DfX!#n}$!#B3653!#5B+!t^'5RO3e!sU9!|M'Q54O!s`;p,1pfg!t?1fJ!sD&g01LD!ty2+01Ef|fTfOO7!#L}'!ud&3!#<z$MUS5a!#BS&!w_$O2!sQ,!#7{'}O3S5bO2S5c!tL&5aQ5b!s\,!s<$2!{Z%!#br&N!#br0Mp+01L!#br$!s2$Gp+01C!#bx%!t?1p!#Av&d!tz'Q5a!sD0AO3!tL-4t!tL&Q!{-$N!t3$!$3r%g01OCS5!v]$g01PQS5f!#xg,5gO2S5h!v,%PoS5ip+01!#J=%Q!s]%Q5f!#{F,5jO2S5k!tc$!sS$S!sS43^O1S5lO2S5mQ11Q4j!tn&U!tn$R<S5ng01RZS5o!#y|&1S5pg01S7S5qp+01TQ!#z_%e!su&r!tL%sQ5of!un$2g01TFS5t!sU$!tS5_!#7}$u!tx$!sz$U!sz$eQ!sr'vg01UTS5w!s>&!s%A3ZO1S5x!#}8&!#}>%5y!s1'!#;P$z!$,o$!ug&V!ug$V1S5{!to13Ng01WDS5|!{0&0!#{9$!{W$O2S5}Q1<Q10!sn&W!sn$WaS5~f0O!uF'W!u--!x@+60!s,%1g01Y1S62g01ZCS63g01[RS64!#Oa%0O2S65O1S66!$/D$!ti,Q!td+2!td-S67!s,%8!tM0hO1S69g01\hS6:Q3sQ1YQ!t#%;O2S6<!t{3g!tn%=Q!xs$]ES6>g01^VS6?!s^&@Q3s!y%$6A!sc0dQ3X!sc%BQ5nQ!s^$_gS6C!s^&D!s^+E!s^/3YO1S6FQ1<g01a8S6G!zP$@Q10Q6G!$8l/6GO4S6H!$8l/!s:%Ig01bHS6J!%0W$1cYS6K!#Sl&O6Q5og01djS6L!sG&f;S6Mg01gM!sL+1S6NO2S6Og01hZS6Pi2S2arn10112S00021012800S6Q!u7+3kQ4jQ4jQ5wQ1`!u`&R!$@t$6Sg01i:S6TQ6:!#Cb%6RO1S6U!v%$f2O2Q5wf2Q1mQ6UQ1r!wf$!#o]'!#q?$5oQ6RQ1cQ5xO1S6VO2S6Wn!$?=&20000S6X!x52!|m$1S6Y!tl'nQ5oQ14!to&Z!~4'6[Q6:f!#GT$M!tU$Z!~8'!s%'3a!|^-6\!#8K'!#`0'6]O2Q4k!ta3^!|p$f0!ua$!#3e$5!s,Mg01iXS6_g01jhS6`!#6X%Vg01l6S6ag01mDS6bO1!s@&U!#ki$O5S6c!wy%<!wy$112300Q6_Q!sk+UQ6aQ!sa-T!sa,di2T2gh!sg2T00p+01SO5i2U8offset3!#c^$UO4S6ep+01RO5!#3c/UO1Q!#3^'67O2!#39/VO1Q!#34/VQ61Q62Q!~N?4!#44/O2!sa,9Q6:Q3Wf3!#}d$6fQ!~=%g!sI,=!}K%Q6@Q6f!xk%h!sD,!}i&Q6D!sD+i!sD,FQ!{Y+V!{Y,6SQ!{A+6U!s^$S6jf4!{<%4!{<,6f!{</S6k!u3$!{+3!t=,!zt'!z\%4Q!yx8!w&$f0!tE&l!x7$!yU%!s,IQ6d!y>BT!y>2S!y>,m!y85!tl-101i2V2b!#T0$VO4i2W2b!#N,$WO4i2X!y[&16!s:$XO4S6n!#>d+!#@?+RO1!#I7$Qp+01Kp+01GO2S6o!#N{%3S6p!#?G/!#>4%Q!#:n'Q5h!}b/q!#>X+!#?,'!#>l6!#>X3Q5p!wg&TQ5sQ5oQ1rQ3hfS!#q,$6rQ1mQ3bf!xO$sO2S6t!s@$Q!|+F!{Q5Q6t!{R0!|Jd!t|&U!tb%!ty%4O2S6uO2S6v!|g?!|R0!|B1!|2N6jQ6v!|$$Q6vQ!{i71!{i<!sX$!{j4100Q!{^m!{8D!{2'!{+,Y2b!s<%YS6wO4S6xQ!zLBk!z<6!z$1T!z$/S!z$0R!x&-!s6&!#;q-S6y!sG%!#EI$!{0+!#E8,TQ5vQ!#D21!zG$}!yvG8!y+0<!y+0A!y+0E!y+=!#=@'!xR$!#;k$U!#;k,!x9zp!}9%!#:Q&p!we$!}H1T!}HCy!#ED/z!}K2U!vS3U!}KLT!xG2T!xG3{!}U9U!}U0U!}U0U!}U0U!wO0U!}U:{!}U&{!}UBU!}U4{!}U9!vu$!#:A%p!#?#$!s,M!x65!#:>2S!#:>1R!#:>+|!~+QS6}O4S6~!}vC!}b1S!}b/R!}b0Q!xA2Q!xA270!}b/R!}b6S!}b6T!}b5!z5:8!y90:Q3WfN!#AQ$71!#AQ$7!y\-!#AQ,71O2O1S73!y^/!#AQ'!sD'4!ynL!#A:$71O2S75!#Ig571!#AQ/76O!#AQ=U!#3:+Tf0!s|&7p!ypj|!#3=8Q!#3=0P!#3=1S!#3=A70!#=_<T!x'3T!#3:H!#?S&!#?f%!yp18!#338T!xx,M!xx&9!xx&:!sI,!xx/9!xZ%;!sD,!xx/!sD&<!sD,!xx-T!xx=9O2S7=Q7!{d$wQ78!xz-9!xz1>!#43>T!#43278!#43<Sf0!tH&?p!#8X%!s,L!y/5!#462R!#461Q!#46'7@!#46HS7AO4S7B!#4-3!#3r'RO1!#Q{&!$Lj%!yJ'Q!#4#/P!#Ee$7C!y8,!$X3-7D!vy%E!#4,-Q!#4,5R!#4,5S!#4,4!{$:8!z3/!yv1!yf1!yVN7=!#3E+!y170!y116^Q!x[l!x57S7Fp!~m%!~|/O!~|2R!~|CE!~|=S!vz3S!~|36z!~?-S!~?,L!~?&G!~?$!sF,!~</G!yY-S!~91!sA2!w^-S!~6=GO2Q6y!#?$%y!~3-G!#Zp3!~0:S!#?=3y!~0=Rf0!tB$p!#7H%!s,L!x;5!~,3Q!~,2P!~,'!~&CS7H!}w'1fPQ1!#Q~0Q7FQ!#Qn'P!$3l:p!$FX%7I!$3r1JO2S7Jp!#|T%7KO4S7LQ!$2U%0Q5ef0!#Xz/Q!yo+S7M!vF%C!tK&!$3<%!t9$!sh,!tY4!tk9CO3S7!#qX$!%SW$!#~@/KO2S7OO1S7Pp!#TZ$O2O4S7QO3!$#o-Q!s7$7MO2!|E%!th'8Q1=!tB'!%$R'!s~%3Q2!$|q74~Q1\Q5Op+01I!%#}&!$zJ&p+01N!$wa-4p!$xU-!$pr85!$pr=!x~$O2f!%?>$!$pu4!yV$f6!#ty$!$?X;7!$?X'!vY-RO2S7R!u$%2Q!$?e/!#rN0!#rf%!#q/2!%Vv$!#rR/!xCHf:!wb%!$+V-:!sq+!xO3UO2S7!$'i%Q!xL'T!xL3T!uW%!zK+[!#5<-4f:O3i2Z3A16pB112Zi2[2A!$Et$[i2\2K4!s2$\i2]4GOpm!s4$]i2^4Hg!s4&^i2_3NEb!s3$_i2`3H!s@&`i2a2Ep!s2$ai2b2Hf!s2$bi2c4Hpm'!s4$c!{d&!z&0!v;+f1f0!zX%N!$Tx&!v`5!%qd%3!$+V+!%>^9!sX,3f!z_&!xh0PO2S7Up!$HR%7V!{&/!sb,4f3!#Qo&!{7,!sE,5f4O!{DF!sW,6f5O4!{QBSO2fb!{Q>T!su,7f6O4fc!{^?!sS,8f!%`Y$!{k%7!|E%!{\@!sb,9f8O4!{i9!sK,:f9!vd%!{v'g01n\!sI$!vR-;O3S7WQ7W!{f&1rf:!{^:XO2S7X!{^%TO2S7Y!$5z$!{I+^!#6n,ZO2f:!$]G&!$=%&7WO2!$317f=!$@R0f=O1!$34$7[!$34Af=!sV'!$37%!s3$O!$3;/:O4Q7[!$38'f?O!$@D+f?O!$@C1g01o9S7\fAQ1nf8O3!$2p+5afB!}z&!$?L511g01ojS7]Q4Kg020JS7^g0216S7_!sD$21!s-&2!$1x$f!#>T%g022iS7`!sC%3RS7ag0241S7b!#F2$cO3S7dQ!sH$Q7bO2S7eO3g024PS7fO2!$/c&O3S7g!$@u1!$@Y$!$@z,5O2f3!$@z+!$@h-S!$0/U!$4]$b!$@2%60O2O3S7h!$4],JQ5MO3S7i!$4R'!$X9&!$Ww?f!s+4!$5@$Q7iO3!$A[$g02!$:O$7hO2!$A5'KQ4_!$1f&8!$5gF!s+$Q!s+$Ri2d4__x!#FR$dQ!xO1!z`&1mf1f4!|3$f2f3O2S7j!z}+!|W+1!$A;%f3f4O2!|;-f2f5O2O!sF$O!$N`,!$AK:!s+$df0fgp+01]!}N2aO2S7k!}0$fCfL!$2A%Ci2e7__sat17!s7$ei2f!s7&8!s7$fi2g!s7&9!s7$g!$4;A8!#<@L!#3g,f:O4S7l!#<P3Q!s:%nO2Q7Y!#<3$m!#<32mO3Q7ZO2O4!sT$e!wZ$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!$e>$!%;e$ci2h2bo!s2$hi2i2br!s2$i!$hc$i2j1nn200112O!%/A$12j12Pfyfufmf^f]fUfTf!%/k$:Q3QQ7J!$6>:p+01Bp+01Jf^!$6A'0Q5eQ7L!#60/P!#60,n!$B4&!$5`%m!s^-p,1pQ!sH-!#F<+C!#F<&!#MF'!#fO:f0!#f,Rf!#e@3!#^p0!#^`0!#^PM75fT!#Q~$TQ!#^,E!#xX-T!#xX8Q!#^BNS7o!s0&!#^EPRp+01Lp+01HO2S7p!#I$+:!~|-!#?Z7p+01DQ3!$tu%O1O6S7q!#?T5L!%<V+!t&$5!xJA7q!x@Qp!#MR$O2Q!uyVQ7pO3fz!u^DF!u^0!u[6N!%?3,4t!sp,!sO4O!$PF$S7r!zy%!sM%!v/'W!v/2XO1f0!v-0Y!v-3Y!v-6J!{K-Y!#V?+R!#V?%s!#V?-Y!#V?0s!#U|,Y!#V?0!sA2!{w-Y!#V?<sO2fX!|#%X!#V=,s!#V=@!|<,Y!|<3X!$%n<Xf0!t?$!vh%5!s,M!#V#/X!#V#1W!#V#9!#V_2W!s^2V!#af+t!}39Vp+01Pp!#J@&uO3i2k1!#7v$k!#Vo$p+01K!z]'!y9+!v9%W!xh'3Q!$;g&p!#K>&v!z;%!x}%!~9$w!x`+W!y$%!$mA$7vO1!s@/!xz+?!sA$!$=y%!sE+!x~+C!sE8FQ1<Q!$:I16HQ6IQ6J!tj%1Q!$9x/6OQ6P!v<%!$9B/7x!s{+!$9B17vO1S7!&7y$Q!$9:-7yO1S7zf0O2fV!z0%VQ1mQ7zQ1r!%=S/!#8R%oQ7yQ6VO2!z78WQ!$8u4!tJ%{!#f$&6:fV!$8r+7{Q!$8V5!zi:!xi%f0!$8RUQ7u!#\],g025_S7|!#At-OO2S7}Q7|!yLAf0O1Q!y-5p+01LQ1Yf0!y0;f0!#MH$L!y2;!sG:FQ!xE<!tZ$!xA4!s>%O1S7~!su&!xH1~Q1r!t}&!xK5!s{&!xOO!tT%!xK7!sB&!xOIQ7up!xD]!$M1,V!v\+V!wb,K!}m$}O1O2S8!$0&,!}p/}!wF%K!wF-V!}s1!sH9!}vCO!}vK8!s{,!}v3}O1S82!x[582O1S83!td&fU!xW%UQ1mQ83!xW&K!#o[,84!xZ,82!xV=V!~#7!tS$5!xZ-U!xZ,85!~#NU!v5$!u'&S86p+!$-^CS87!s0+8!xX-!}c/f0!y#-S89!y&187Q89g026o!#Hx-BLp,2ISp!$TV&Of^!tf$fZfvO:g028@S8:Q7}!t|&Q10g029US8;Q!%%3%2:cS8<!yY$U!}y+Q4kO3S8=!sK%Q8<!yW$!sF4>g02<1S8?Q10f0g02<Hg02<dg02>1g02??!tr$O4S8@O3S8A!#^,&!#f-80!#][/4e!sK$O3O1S8B!s]&10O1g02@NS8Cp,1X!#;:&f0O2S8DO3S8EO5i2l1spB212lQ!%N3$8:Q!#`#'!s6$;!uQ-?!#6H-QO2S8F!u`%M!u`+G!v$0!sF5HQ8AQ8BQ8E!#sM%8f!#m&9HO3Q7VO4S8Ig02A^!#N79P!sR$!u$$fdO8O6Q8;Q8=Q8>Q!w5$Q8IQ8@!#aw+!#aZ88I!vq;!vn-Q!vi1Q8IO2O3O5!#o@>I!#d&$8F!u}&O4!vt67R!vE%N!vE&!yd1!sC3!v_5p,1pft!uq&GQ8H!uq%p,1p!ur$S8J!uu@!#wK$!uv,S8K!yl1L!u|=p,1pO2O3S8M!v$&!#IV8,1gO2p,2aiO2O2S8N!sO+!th0f0!tH/!#Cu%!u/-8N!sF,S8O!zt$!sA,!tJ+<Q3Cp-0f0Q4AQ5`!#7+$k!#7+$!s#$i2m1!#V^$mg02C7!s|'f0O6Q5`g02CSS8PQ5`!#V,$n2H!$fS$n!s[$7Q3@Q8OO1eQ8Kp,2HgO6Q8L!#49+Z!#91'Z!#9S/!|O-SO2S8QO1S8Rp!#@$$O1S8S!s],!#9hBS!#9hI!sx+!#9e1!tK%T!#9e5TO1S8!#7e$O2fY!#9e$YQ1mQ8U!#9e%O!#?>68T!#9b<Z!#9b5!tP%V!#9b,Y!#9b,V!#9bMY!v/$!u$&p+01X!#9J$!s,,S8W!s0+X!wl-!#9Q'[!$MP&Zp+01Tp!#JN$!#9_+Y!xL18WQ8Yg02D2!#m<4!s'$Kfbf]O7!{F,7|!}0+7|!$]=/7|O4S8Z!$]=/!s:%[!su$g02EES8\!#4P/7|!#4P&!sy'8ZQ!sW%TQ!sR/!tI'3t!s1'!#[c$!tc6!sh+U!sh/!%vE$<!#G\&!s[<W!s[4!ur0f1!u,1!w?'`!|:+`!{[EY!{[Q`!{[3!}7-YO2S8]O1S8^!{j6^O1S8_!v&$!#{E$Q5wf_!zW$_!{j&U!{j8^!{j=`!{j7!tP$`!{j-_!{j-`!{jN!t{$Y!u$&S8ap+01^!{f%!s,,Q8aO3S8bi2o2PrpB112oi2p2E!#yB$pf1!xUDX!yt1NQ7|f0!#v0$!{Q1!s@$1O2!xe/g02FV!|<'IAp+01Zf2f1O5!&25/6GQ6G!%v^56G!ta+!y/'f2!y#$!t^-6Gf1O2S8cO3S8d!sc$!%h`,2GhS8e!#9|$f!s}$!v\$]g02I8S8g!%-@$S8hO3O2O2i2q1k!~b$q!%aq%S!%fR&O2!u&B!tK%!t4/^Q!s~'!sy9!{|,c!{|+c!{|E\!{|Qc!{|>\O2S8iO1S8j!{|6jO1S8k!xt$!#{p$Q5wfb!zi$k!{|&X!{|8j!{|=c!{|7!tP$l!{|-b!{|-l!{|Nb!uK$!u$&S8mp+01a!{u%!s,,Q8m!$w^$!x7L`!x7<!z}S3!z}08cO3!t:3aQ8gf3!|r%!t@5!yI,g!yI+g!yIE`!yIQg!yI>`O2S8nO1S8o!yI6oO1S8p!wL$O2ff!yI%f!x6$p!yI&\!yI8o!yI=g!yI7!tP$q!yI-f!yI-q!yINf!uK$!u$&S8!tq$e!yB%!s,,Q8r!yI$!xVL5!xVDcQ8gf5!xV5!t/J6!#5^5!#k=$!t62dQ8gf6!t63!y^,k!y^+k!y^Ed!y^Qk!y^>dO2S8sO1S8t!y^6tO1S8u!wa$O2fj!y^%j!xK$u!y^&`!y^8t!y^=k!y^7!tP$v!y^-j!y^-v!y^Nj!uK$!u$&S8wp+01i!yW%!s,,Q8w!&1#3!xL78!xL64!xL7fQ8gf8!xL,!s}A9!s}65!s}'1!%s`+!#;x$!t4,gQ8gf9!%8L$O!%kK,o!yR+o!yREh!yRQo!yR>hO2S8xO1S8!#iv58yO1S8z!wU$O2fn!yR%n!x?$z!yR&d!yR8!#i|=o!yR7!tP$!#i|-n!yR-!#i|Nn!uK$!u$&S8|p+01m!yK%!s,,Q8|!&4m,!xM7;!xM67!xM-!%vz&!xM3jQ8gf<!yw%!yY&!%v|+!sS3kQ8gf=!yM'!xx&23!xx'23!xxEl!xxP23!xx>lO2S8}O1S8~!xx6~O1S90!yH&fr!xx%rQ1mQ90!xx&h!xx8~!xx<23!xx7}O1S9!#jQ-r!xx,91!xxM2!|e$l!u$&S9!vz$1!xq$!s,-Q9!%9/%!%`u&7O2Q1_f7!ws4nQ8gf@f8O2O3g02JG!#H[+fA!x4$5!sl$:g02KYS93Q93!#3I+9!#Q#&B!s=$!%`g+Q93O4S94!%_f/!s:%5!$G`+BO3S96g02LkS97!zW093f0O2S9!&{W$g02N>S99!#n5$!%~N&!$I3-!sq$:g02OSS9;O!$I;&!uv$9;Q9:O!%Ux$rQ9:Q9;O2g02PaS9<!tD$Q96f0!#5v$!s$%i2r1!$2A$r!#61+1Q6Lf=O1Q6Mg02R3S9=!u&'1S9>O!v7+1g02SBS9?!sT$8eO!$5P$3g02TTS9@g02UbS9Af>O1Q8D!#MA-!}l71!}l04e!sK$O3O1S9!&JB%i2s2a!$Hg$s!zc&!w{$Q!wv@94Q95Q2iQ!wB/!w8&Q!w3?CO3S9CQ!w-7C!w-,!sG&!w%'2i!w%1!v|8>O1Q!vh0Q9?!vD%!vc+Q9@Q9Af?!vY'!uz'!ut,!#3{+8!#3{'8!#3{C21!#3{P8!#3{<21O2S9DO1S9E!#3{49EO1S9F!#7[$2fw!#3{$w!~h$F!#3{%m!#3{69E!#3{<8!#3{5!tP%G!#3{,w!#3{,G!#3{M7!uK$!u$&S9Hp+026!#3t$!s,,Q9H!#3{$!z5H!~c+EO3S9I!zBT!s]$J!zB8J!zB,J!zB19I!zB;!u&QFO3S9K!u&T!s]$L!u&8L!u&,L!u&2K!u&7!|D0B!|D7B!|D7C!|DG<!|D+<!|DE5!|DQ<!|D>5O2S9MO1S9N!|D6NO1S9O!|l&f!$|Z$f{!{1$O!|D%21!|D8N!|D=<!|D7!tP$P!|D-{!|D-P!|DN;!uK$!u$&S9Qp+02:!|=%!s,,Q9QO!&8Q+!z@LHO3S9R!z@T!s]$S!z@8S!z@,S!z@2R!z@1!tqJIO3S9TQ!#=o4!v+$U!t{+1!t{;!sg$V!t{8V!t{,V!t{2T!%uM$!ty1!|5$F!|57F!|57G!|5G@!|5+@!|5E9!|5Q@!|5>9O2S9WO1S9X!|56XO1S9Y!|]&p!%h`%5w!s0$!{$$Y!|;&5!|;8X!|;=@!|;7!tV$Z!|;,!t6%!|>,Z!|>N?!uT$!u1&S9[p+02>!|7%!s,,Q9[O!&Ai0!zEBKO3!zB63O2S9\!zB+4!zB;LO3S9]!zB8]!zB,]!zB1!tJ+LO3f4!zL199f5!t;;MO3S9^!t;8^!t;,^!t;131f5!t1'!{U0J!{U7J!{U7K!{UGD!{U+D!{UE=!{UQD!{U>=O2S9_O1S9`!{U6`O1S9a!{}&p!&#:$!{U&D!z?$a!{U&9!{U8`!{U=D!{U7!tV$b!{U1D!{U-b!{UNC!uT$!u1&S9cp+02B!{N%!s,,Q9c!#8m-9f7!yS;PO3S9d!yS8d!yS,d!zh:PO3!$p#$!y]1!t//QO3S9e!t/8e!t/,e!t/:!sd$ff9!#\t0!zg$N!zg7N!zg7O!zgGH!zg+H!zgEA!zgQH!zg>AO2S9gO1S9h!zg6hO1S9i!{7&p!$JJ$!zg&H!yQ$i!zg&=!zg8h!zg=H!zg7!tV$j!zg1H!zg-j!zgNG!uT$!u1&S9kp+02F!z`%!s,,Q9k!#7>1!yT1SO3!yQ7!sF+TO3S9l!y^,l!y^:TO3f<!y[-!sl1UO3S9m!sl,m!sl:UO3f=!#]b'!zG'R!zG7R!zG7S!zGGL!zG+L!zGEE!zGQL!zG>EO2S9nO1S9!#q759oO1S9p!zo&p!$=2%!zG%L!y1$!#q=%2A!zG8!#q=<2L!zG7!tV$q!zG1L!zG-!#q@M2K!uT$!u1&S9!tt$J!z@%!s,,Q9r!zG/!y61W!xb%W!$gP-fX!zY'!y=4XO3f@!y=4U!y=7U!y=7V!y=?!sx-V!sx7V!sx7W!sx;!z5,P!z5+P!z5EI!z5QP!z5>IO2S9sO1S9!#qf59tO1S9u!z]&p!$5d$!z5&P!xw$!#ql%2E!z58!#ql<2P!z57!tV$v!z51P!z5-!#qoM2O!uT$!u1&S9wp+02N!z-%!s,,Q9w!#kC'!xB$X!xB7Y!xB7Z!xB=!sa-Z!sa7[!sa9!x{,T!x{+T!x{EM!x{QT!x{>MO2S9xO1S9!#q759yO1S9z!yK&p!$~Q$!x{&T!we$!#q=%2I!x{8!#q=<2T!x{7!tV${!x{1T!x{-!#q@M2S!uT$!u1&S9|p+02!%@N$!s,-Q9!#q@+!x'$\!x'7^!x'9g02W!~}/MQ9=!wZ+1S9}!ym$S9~!sJ+g02XGS:0!sO0Q!s6&!#ho%!zG-g02Y\S:1!sU21!sU89@g02[4S:2!sU22!sU=\NS:3!sU23!t[=]dS:4!sU24!sU=_@S:5!sU25!sU=`aS:6!sU26!u2=b=S:7!sU27!sU=cWS:8!sU28!sU=e1S:9!sU29!u29AQ11Q1DQ1GQ10O4g02fMS::!sc2:!scE1O4S:;g02g_S:<!sf2<!sf8!sU$i4S:=!sU2=!w-=jGS:>!sU2>!sU7g02kVg02ljS:?!sW2?!sW3!tZ&n9S:@!sR2!s6+1!sS%!#3%&!s$9S:A!#6O$9~Q:AQ!#5w'Y!#5w'Y!#5wDR!#5wPY!#5w=RO2S:BO1S:C!#5w4:CO1S:Dp+02N!#5w$Y!#5w'YQ1mQ:D!#5w%N!#5w6:C!#5w<Y!#5w5!tV%E!#5w0!$MR,:E!#5wMX!uT$!u1&S:Fp+02!$r_$!s,-Q:FO3f0!wS&!$Lx&2\!wS+\!vY>UO2S:GO1S:H!vY6HO1S:Ip+02Q!vY%\!vY+\!uC$I!vY&Q!vY8H!vY=\!vY7!tV$J!vY1\!vY-J!vYN[!uT$!u1,2Z!vO%ZO5S:K!vB-!z|+]!$Pt%2\p+02Vp!yo'L!$Pw&g02oJ!v3$!}3$WQ18Q:HO2Q1_Q!v]&!#?N%W!tm'Q!&BI22VO2S:MO1S:NO1S:O!#Gi$:OQ1cQ5yO1S:PO!%:4+!x<+]!x<+]!vX7!sw$!%f#$S:R!v[+]!v[-Q!v[JS:SQ:L!va$O5S:T!tO-!vI+^!vI']p+02Wp+02S!$T?,:U!u/1:LQ:UQ3!s91O2Q:Tg030fS:V!uO+!tK,g032<Q!uK&g032^S:W!#5x$!s<&3Q:R!z$%14!w%/WO2S:XO!$+P$Q4jQ!s^+!sN1XO2S:Y!sN%!$`h&!vw'f1!vc+a!vc,!sf1ZO2S:ZO!$,H9S:[!vz4Q4k!'/a$!t\6YO2S:\!t\&S:]Q!&kd&!x[,4kO1Q!s};!$^r%f0!$`G$:]O1g033A!$XR32Zp!#3\%!$;M$ef0O8!#9t'!#O1'!sK$O3!v;&!#wzO!x~%3!#p`713g034PS:^g035aS:_f0!tx$71S:`O3S:a!tZ,!w94[O2S:b!w9&S:cg038BS:dg039WS:e!$vx%:fO!%HC$pQ!sT$:c!#4F&!#zD&!#J/-!uh/S!uh]TO3S:g!uk8!uJ@!u@$h!uJ+iQ!u4/hO1Q:i!u43!y/&!z^%c!z^&:i!~;7!#Gb,!u^/U!u^]WO3S:j!u^U_O2S:k!u^+l!u^0!{@$l!u^5!tlTX!z6:!ti@`O2S:m!ti+n!ti0mO1Q:n!ti1!wG0g!wG'n!wG<!u8OZO3S:o!u;UbO2S:p!u;+q!u;0pO1Q:q!u;'!t[M[!vm3!'x]&3Q:^Q:_f1O1Q:`!s;+!tg7cO2S:r!tg+sQ:dQ:ef!#EA%!tp'rO1Q:!$60'!v}-k!#6~:dO2S:tO!$=H<!$B`,!u^C]O3S:u!ua1\!ua24!uaEfO2S:v!ua+w!ua&4!ua1vO1Q:w!wQ0!t0%5!t0EgO2S:x!t0+y!t0&5!t01xO1Q:y!vi4o!vi;h!#BP$!vfB!ts%7!tsEjO2S:z!ts+{!ts&8!ts1zO1Q:{!zN/!sq6kO2S:|!sq+}!sq&9!sq1|O1Q:}!ud123!ud;l!udH!t\7m!s`,!tV%;!tV0!sP-nO2S:~O!sj'!s1$6\!uc%!$V/,!t{$!%L$$!$yW%!'sB%S;!&of'Wf!$m,'!sU%!sG$!sU$!sI%S;1Q;0!sF,3!''P'!sF%g03:f!'bf%0!'bf6!#C>$!s+$jS;!tp';!&yB$!&ay$jS;3!#Cz$7!vu:30O2S;4!wq';5!v{2Q!'Oc'!sK$1!&YB$!%kB73!uw$6O!';h&!s1%!#B:,;7O!%]o$4!sB%!t@%8!$f&&f!~2$h!%O;;2h!t~$p+02E!%O>$!%^u&!#;j-hO!%g`/!u+%!t^%4!t^1O2Q;5!uX&!#<V0iO!y_%!t-&f0!sx/!ug-!uK$9O1S;:!t2'9!t24!ug&9!ya+!ud$Pf0!+'&$!u=-!'8;%Q!vF$;!#Gg$;F!v'5G!}d$!tO$p+02G!&_f+nQ;:!z2%!#t'$;!%b+&!&_a/n!u=23O2O1S;;!s`0;!s`,Q1Wp+02;!yY;4!}P=!#n?$!t@45O2!ys$!t=+!sE16!sw$!tN+g03<Z!sI27O2S;<O1!u6$!&#y$p+02>!wK$<O1!w:$<O1!&}Y@!zt%3S;!%d01Q;=O1S;>!%d4$;?!&pBB;=Q;>!%d1%;>O!%d,-p+02eO4S;@Q;?!&pE73!t2$AO1S;B!vL$8!tP$AO!|^$C!&k2/7\!zg/36!{S$p+01fO3S;D!%dZ-!sO07!{|&!#QZ&S;E!sr21RO3S;FQ9;O2S;!sm';!'?n+!s?%H!t-81T!#sH%O!&qD0;IQ!&qA6NQ11!#6,$J!%d'`^Q4]!%bL+S;K!%cb';K!%bZB!~@&!&va%;L!s3&1O!'9b/f0!z72AO2S;MO1S;Nf!v0$O!%a#$!%`t$!%`i$!%`^$i2t!%`o$2!%-i$t!%`o@!zh0!yD/;BQ!xt2;DQ;EQ;GQ!v~%!s%%!%hH34Of1Q5GO4S;P!w,a_!%gt+4bQ5JO3S;Q!%gtO!si%!%gn$;Q!&vA,\O3S;R!&v>'!%gWN!uq,!#3M%V!%g@$2O2S;S!~++!&|5$!z+$TQ1rQ7j!s9%!#Yn$;UO2!%g#<f0p+03=Q;Np+02Hp+01m!'%1/!x_0!xT~!|T6!|JE!{u-!%lYE;R!wT$Q4]!'/$&_!'EX+3^O1S;VO2O3S;W!wsJ!s|$L!#:~%;!&Th%3Nf1Q!sp$!|v0Q!|V=!vu~!&zSA!vUB\Q4]!&z:+!&z8<W!&;9&!&z#/!uZTS;XQ;X!#3,_!'%K>!~w:d!yZ,d!}TI!t:'!'IK-!}K%YO!'I>;!#6Q$Z!|}$!#Ba%!vJ_!#6Kb!|{4!#6@`!%vE/\Q5^!'8P'4_Q4hO3S;[!}1&!'8`'!}1$6\!}%%\!%wbU5^Q!s|'!sf+!#6^Y!#Ex,3kO2Q1mf0Q1rf!#Fj4f2!#MG'!$3&$kQ1mf1Q!'O+$Q1mf3!#G,'!#6r:Q14!x~$Q;ZQ;Nf?!#6p`O>!uE$6i2u3S!&f-%u!'|;&!#Ml,!s/&!s[$7i2v2G!'+S$v!s+%!zN&7!sf$vi2w3_H!#IA$w!ss?0!ss$x3_H!%Gd$x!sS+1!sS;y3_H!s3%y!sSC!uP%!sL7!%fA$!sy'z2B!s2%z!sx=i2{2a!uu%{Q!#i:16P!#i:>i2|2NM!t-$|f0O1n10212412r00!%gl$m1112j!t&$4i2}2!'SX%}O6O6!#p0'!#uF-:!$]W$S;]!#u2+:Op!#r<$p+01]!#u&']!sB%!#u&%!&b21!#u&%!$]X6S;^Q:Tp!#pA$Q!#o4&3kQ!s>,g03>3!tZ'g03>US;_Q1_!s9'!{J$iQ:NO2Q;]O3!#wP%!#o,$i!#o,$!sW%1`Q:YO1S;`!s_/;`O2!w1/f1!#wp/1`Q:ZO1S;aO1S;bp!#t7$p!&#[$!ut&aQ1mQ;b!ut&V!ut7;a!#wx6!#o;&!tj%\O1S;!+Sy$!#Rn%1k!tK$Q!#B='1m!#K1%b!~_&p!#ql$!%f`&p+01!+g+&;bO2S;dp+026O6!sg3a!sg$Q!sF%VO2O3!#NdC2UO3S;e!#Nd2eO1S;f!#Nd%g!#NdCeQ;f!#Nd&f!#Nd3IO4Q;g!#Na+:jO!'M5,:jO1S;hO2!#NN=2ZO3S;i!u]&J!&4&0!sO0[!#NN1!so/fuO3S;j!$Ic%!#NE$jO2Q!#N:6fwO3S;k!#N:5!#7d+7]Q4KQ7^Q7_!s5$cg03?9Q11g03?bQ!'@6%Q7eO3S;lO3Q7fO2!s\4dQ!sB,!&4]'O3!#;hj!#K&-!#J<+b!'Lx%S;m!#;GP!st$!#Kj'!#JtcQ;T!#@P$n!z='f1Q7j!#JWA2a!$#04eO2O1!%\0$lf:!#Jja!tX$!}I$!#38,b!t-&!}R%g03@K!#\121gp,1pp,2aig03AYO7g03BlS;!#C9$!$%]&1aO2S;p!+ID&iO2S;qO2S;r!sG$7Q3!~E$sO2S;t!#g4,aQ6VO3S;u!s:,3x!#\8%;Q3@Q19O1Q3@g03CF!ta+!#[Y$O2S;vO2S;wO2Q;oQ;tQ;wQ;pf0Q!t2%;rQ;s!s7&r!s7$pQ;q!s:%!wT%f0!s:,!#3^CaO3S;x!#3^2xO1S;y!#3^%z!#3^CxQ;y!#3^&y!#3^3UO4Q;z!#[A72cO3S;{!#3n-;{O1!#3k@f!#[;'V!#3h=g!#3h54E!#3[-4E!#3[14H!#3N9!#Q1T4a!}_,a!#P6F3]Q1X!#Yo2af<O2!|0_!#A|$!#A\$i2~2G!#A<$~!#C8An!sFD0O1Q;w!z=$uQ;v!zN&!s1$!z18:u!yy2:uO1S;|!yy&}!yyC:uQ;|!yy'|!yy4QO4Q;}!yy9_O3S;~!yy0~!yyCb!yy+R!yy>c!yy65b!yy%5c!yq05d!yq:!#]L,!#aCa!#8B$!#MM%VO2O4S<0!#9&1!zIH!#8-$0Q6VO3!zS8;!zS'i30!#`p$64pB2130i31!s7&5!s7$1i32!s7&6!s7$2i33!s7&7!s7$3!{#F6i343G63pB0134!zZG!sD-21100!#Id$!sy$kQ;!&`p%!#9&+!#:>,]!#:>$S<!xP$YO!'jO&4j!#Eq2!s[-^!s['!$<b%2f0O2Q5wf0Q1mQ<2!#Et%Z!#Et3!#uD$012:f7!|G:j!|G/;h!|?%<3!|?DjQ;h!|?'h!|?4KO4Q<3!|?9YO3S<4!|?/<4!|?C\!|?+L!|?>]!|?6!#CC%!#Co&k!#Co2u!#Cb<!#C%2!&Pm$a!s%'b!wZ%5!u2$!sI/<5!#Cu%!#CV3!#gh2!#^M$f!s632Q4O!&Q0c!#^}%!'j9$XO2S<6!#Cj3!s}:X!t<U<6g03DWS<7!#mF+!#3VC<7!#d0&iO2S<8!#m~&<9!ts/!+'w;<9O7O8!#^sO1XQ1;Q1_!$#5%<:!%OT$!tN%!y=$;Q20!sG$!$EQ%!y-/!#_=2aQ1`Q:xO1f:p+02G!#Y?a!$G$'!}|%Q<1!zv%<1Q!$F>$!#R#%!$%[+T!$%[/!s=&f!s6'!s3$1!s3$S<<O2S<=!{F';Q<<!sG&!#Qa$!#S/'6T!$&$4<>Q<=!sF,!$&$5E>!$&$>i352b2pB013!%}[$!$H:&<>pB1!s;$112Yf0!#TJ0k!|o%?p!$@2%<@Q<@O2S<AQ5wQ<@Q1mQ<?!#5S%[!#5S0S<BQ!+lo$4jQ<A!v0-Q<B!s4%;2Q;3!#6A$!t?&m!t?%C!#3x$2S<DQ<D!#669o!#?W2oO1S<E!#6>%F!#6>CoQ<E!#6>%<E!#6>3NO4S<GQ<F!#6A8\O3S<HO1S<I!#6D,HO!{:$J!#6G>_!#6G'OO3S<K!#6J;`!#6J1S<L!#SK/zO3S<M!#zT$<N!sj&<M!#6]155!#zU6<O!}E&!'ls[IQ4]Q5IO!'lDTWQ5NQ5N!t`$!'l202f!xv'z!xv%P!#GC`!#cX%n!tH'!}l'5w!}l/<:!}J'_!$4@/5w!}>6QQ<:!sF,!}>7_!$4@J!td&<!&_'$!$4=%f0Q<D!|e$C!|e&!%hy/S<R!#@i&r!sO-!$87,1!#^0$!#@R5a!#TG'2!+mW%!tV$!'us0!{Y/<IQ!{12<KQ<LQ<NQ<Op-0!yYF!#:}l4g!$%@/g03F?S<!t-8f4O6S<T!#}PKIQ<7!#mh&I!#nt,gO3!#}MQi364__p1pB0136!vA,!#9L/!y4$!wq$_Q;SQ1r!s+$m!#n%2!#;74pB1136!$37$<PQ:P!$[H$fQ<Pf<!#Y_a<Rg03FcQ!#6y%!tY+3O6!|T'O4!s0'i372SBpB2137p+01df1!&fT%~i382Eq!sA$8i392H!s2%9!v>$7!%Dd$!#g@$c!&pz9Q:g!#8#2gO1S<U!#8#%V!#8#CgQ<U!#8#&U!#8#3HO4Q<V!#7|8VO3S<W!#G?/W!#G?BY!#7v'I!#G?1;i!#d0<tO3S<X!#G?-<X!#d0:v!$3A7!yt&!#W`U!#Dt?8!|u0!#F#Y!}N:3O6S<YQ<9O7S<Z!t&'g03GL!sV6!tu5g03H0S<[Q!#RU%g03HP!s`5<[O5O6!#EnH!}\,WQ1i!#8L$;f2Q!#Ea$!#86$of!&KX$!#87,!}S3!}M%!,+B&:tO1S<\O2Q<\!#Eo$D!}Ua!|L,n200212400001!#RY-i3:2b0!|{$:!s[$4O6!}K%37!$hk+!$n|BUO!$n|HS<]Q:Kp!$hG$!#sa%!t,$!s>,Q4t!t%$!%b6&Q6H!vo&!tQAV!&@b%!$pF:!#SX'M!&FE%8gfgf_O2S<^!$|&%!t2@!&UR$!%ct,!t7D2!t7%fg!t,Df0!t$Q!+Bi$!%ei&NQ6GfcO2!s8,!t:0f0!swEkQ!#@y2o!#Kg/3Q!'/;%3S<_!#A,&!#l\$!&;z$!{X+!#A03`Q<_!sF,!#A05I4!#A0JS<a!tv&<`!#A3-S<bf0Q6LfdO1Q6N!#@x%9>!#8:&1Q6Lfe!y6$!#w9%f;Q9}f2!#w$'!sb+O3e!#:L%7!wj3g!wj/f[O6Q6JQ<^O1g03ITfgf_fCfWO4O6!{x$fVO6!{z-g03JlO6!|k%!#]Q$;3cf!#>1$;!$#c11!$&T1{!sY'<3Hns!sY$<!sY?0127i3=3Hck!sS$=!sSE>3Hfr!sS$>i3?3Hpg!s3$?!#_;1!s`6@3Hal!sS$@!sSEA3Hm!tb%A!sSEB2H!ta%B!sRC!s+$r!u\7!$'u-!sF'1!w+:i3C3E!tm&Ci3D3Hka!s3$D!tNH=!uHEE2!sx&E!tzC!s+$S!sLH8!sL?212!,;Y$!&mi$pi3F2m!vt%F!#B5$3Q!&A8<VQ!&HZ7!&A61!s>&!sF,S<c!&HU/!s@+2Q<cQ8PQ8b!u&$1O2i3G3He!#Ct$G!tw/!#4]$k!#:L$12301!+_9$!uI$!+^c$k!s+$oQ8X!#9A$!&Q9$8SQ!&Lp%g03LDS<dQ!&Q/'Q4jQ3tQ4jf0O2S<e!#4G%<d!&Qi1TO2S<f!#z+$PO2f0O!#6Q$!sT9VO2S<g!sT%R!sT&!#5H%!$v8$4kO3S<hi3H1EpB113Hf1!ss0!'An,S<i!#6s$8P!sk+Q4k!sl+jg03LeS<k!#Cx$p,!#^A$lQ1Wp,1iQ3xO2S<mQ5`Q<lQ<mQ!sP+!uN'n!$Vu$1TQ1YQ7X!#Vz$o!sW$!sA'UQ1Y!&I#$<pO2S<q!sl$!,Sa1!w8$O2O1S<rO2S<sQ1_Q<r!#_z%t!sw$s!$/n%!sY-!'Cx%!sK$u!tl+f\O2S<vQ1_f\!#|,$<w!sh$!s9$]!s9&x!sV,dO2S<yQ1_fdQ3lO2S<z!sV$!s9$e!s9&{Q<kQ;o!w2-?Q8n!w2%\!#:#%S<|!sI1C!sI6}Q;oQ8J!s+$LQ8MO2S<~O2S=0O2O2S=1!#}W&;Q<|Q<}!uZ%!s9-8J!s95L!s95M!s92}!s_5}!s_5}!s_48J!sL&S=2!s<1!sO$S=3!s9'L!s9+4O2S=5O2S=6!#PY$!s$'S=7Q5`Q!u[/!vo/7k!vL%]!vL'=8!{C1!sF49!t{1=8!u\4=8!u\4=8!u\4=9!s_59!s_59!s_'!uO5:Q<k!uI6!zm-bO2S=;!u8%^!u8+<!uX0!sF5=!vq%>!tT-<!tz5<!tz5<!u[5=!s_5=!s_5=!u[9S=?!x&$!tX-!u_:cO2S=@!u?%_!u?+A!tK5A!tK5A!u+4!v=0!s|4B!s|5B!s|5B!uI;C!w|98s!t6%`!t6+D!t6&S=E!s~-D!t95D!u7@!t#5F!u75F!s|5F!u77S=G!wX$EQ!wXCeO2S=H!tI%a!tI+I!t65I!wEA!si4J!u45J!s|5J!u49K!|ADfO2S=L!tC%b!tC+M!#4@'N!t3-M!u1A!sl4O!u15O!u15O!u15S=P!w=$NQ!w=CgO2S=Q!tG%c!tG&!ttA!sS2S=R!tt5R!tt5R!tt7S!{B:x!t2%d!t_1S=T!tb9!sV3S=U!tb5U!tb5U!tb3S=V!vV$!t6:!vV-iO2!tB%e!tB+W!tB5W!tB5W!tB5X!u|7!t<0j!t<'f!t<+Y!~L+Z!t+-Y!t?5Y!t?1S=[!uY$Z!uYDk!tC'g!tC+\!t,5\!t,3]!uD98!'&_%h!ss+^!|2+_!sv-^!sv/S=`!t{$_!t{Dm!t{'i!{'2!sm%a!w%Dn!sg'j!z33bQ=6!tT$!s/$<kQ=2Q=5!s8$!s/$<kQ=3Q=4!s8$3Q=4g03MBS=c!}&:24O2S=d!t<$2!#Vu&S=e!#Bw2!sI3Q=0O2S=f!t6$ep+02;p,1gO!#Ws$2p!%x>$!#W1%=gf0!&w?$!sB-!t_;7!ur&23!t\+h!vF:28O2S=i!sU%4!sU+jfF!#zg,!t-$9W!sK%5!sK+k!sz0!sF5lf1f0O4O1i3I3H2!#V,$Ii3J2H9!s2$JS=mQ=hQ=jQ!+_<&S=n!s/'of0f3O1Q=nf0fSO1Q5`!ug;:O2S=p!tN%6!tN+qQ8JfG!u>3!s]-<O2S=r!s]%8!s]+sQ8J!u0'!u%'K3H1!s3%KS=tQ!t%$!u&-u!s/'vf0f6O1Q=uQ=sQ8L!tM@>O2S=w!tM%:!tM+xQ8L!tM1S=y!tI%!sz%!tF-z!s/'{f0f8O1Q=zf0f[!vJ@?O2S=|!tD%;!tD+}Q8MfH!xb4!#P#$2=!sN+~Q8M!v;3L3H1!$&F$LQ!so$!tp,>!#g\%f0f;O1Q>0!yI1!t,3>1Q8J!tU3!zm0CO2S>!{D&?!s]+3!wy4!t]&>1Q!wc'f0f\!w`%>3Q8L!t459!#MO$2A!s}+4!wQ4!s}'3Q!wB'f0f^!w?'b!w?3!u10F!}L'B!t/+5Q8MfI!ue>H!sZ'D!#4t+!wE3M3H15!s3$MS>6Q>5Q!w<'S>7f0fa!w?%8JQ8L!t;%!s1%!sm$S>8!uR0MQ8J!uR+S>9!#N5$!vK%!s1%!s]&:!tO,N3H17!s3$NS>;Q8J!tO-<!#Nc$!sg&L!sg-=!{E+>>i3O3H18!s6$OQ8L!sg-?f0fh!u8&PQ5`fBO2S>@i3P3H!$|1$3P!s+$O!s+$N!s+$Mi3Q3H1!#ly$Q!s9%!s+$L!s2/i3R3H1!$C'$R!s9'S3H13!s3$S!sX-K!s2/i3T3H1!tJ%T!sE-J!s2/i3U2X1!s2$Ui3V2X!sV%Vi3W3H1!#5V$WQ=fQ!#9N/CQ9M!x_%!#hY&S>AQ=0Q5`Q>Ap+02<!#8r2>!#8r'>B!#8r2>!#8r1!#873>CQ=l!#4S$=q!tV0!#6M3>D!{q6WS>EQ!sk$!~R-F!s/'GQ=kQ8J!#9B4!{H-;O2S>!#I[$27!t:+I!~/4S>J!s/$KQ=k!~2+S>KQ=qQ8LfE!u9$s!}g9TQ=q!{;+Q>IQ8MfD!#5B3_!tS%9!tS+L!|{4!s+$LQ>I!z_+!vR1!#9B2>MQ8JfC!~?3!#8C3>N!#4o8SQ>M!#4o-W!#4o%NQ8L!s}5!vt-@O2S>O!t4%<!t4+P!v=9SQ>N!#4~-Y!#4~&]!#4~$>1!vO+>3!v29MQ>1Q!#8;,\!#3z-DQ!#3k+S>Q!sW'!#3b&CQ!#3S+!s+$NS>RQ!#3@'CQ!#31+!s+$OS>SQ!~v$c!~v/6O2S>!}E%!~o6!s+$!~h/S!s24R!s2-!~H%!~;/W!s+$U!s+$V!tV$JQ=0Q=cQ8JQ<~Q5`Q8!&<R$!}W3?!}W,U!}W3?O1Q=kQ>D!#5w$>I!x?0!{~5V!wB6JS>W!sk%!}:-!$QW%S>YQ=tQ=v!{\$L!}@%>L!#?I4>Z!s/$TQ>I!#8M,[!|a$M!|l&x!{v;=s!{v9!|a5\Q8J!}13CQ!#?u2!{s<\!{s/X!{s$!#A/%5`Q!{E%E!{|>BO2S>]!t:%>!tb+^!v+6_!s/$RQ>P!v+-`!#B:%!|&$_!tC&!{w$!vu%4!|&:S>aQ>3!#:r,b!#>s%!|0+FQ!#<u2S>cQ>9f0f?!t?'d!t?%!|B%G!|B6dQ><f0fB!t#&LQ>>!sA%Q!#<34!$_$%!|8&!|2%!|>5!|J;R!s24!|PG!#;e$!|P/WQ<~!|P$L!#Dc$Q8L!wa$!|P3@!|P,e!|P3@O1Q=qQ>V!#@i$=sQ>M!#:G8f!sN%!|3-g!s/'h!|,$!#EP%>L!#9s5i!s/$KS>j!|0$!#9v'kQ=sQ!#Hn%TS>lQ={!sg$!y&&!#G~$!|B6S>mQ>!#@v-nQ!#8S$!z~$>P!{i:S>oQ>N!tN-p!#7V&uQ>PQ!zv&SS>qQ!zm9aQ!z</!y{$!yi&E!yi4!#7&+E!#7&3!yj%e!sm&!#6u~!#6u48M!y</!y%9>fQ>hQ>jQ>kQ!w\&mQ>nQ>oQ!vR0!vFHf0f=!}4,LfG!}e3QS>r!vh,F!}S6s!vk,F!#:o5t!vn%f!t='B!t=&!}c$8!}c&!vx%!w+5!v~/!w2r!,2|$013W!s0+!s:/C!s0&P!u>%f0!'Qe$3W!um%!s6+O!vD%!s6+N!s+$M!s6+!#>R$R!s6+M!s+$S!s6+R!s+$L!s6+S!s+$T!s6+L!s+$K!s6+T!s+$Jf>O5i3X2H!#Jx$Xi3Y2H!#Kp$YfLO5i3Z2H!u8%Zi3[2H!sd%[fSO5i3\2H4!s6$\i3]2H!$e?$]fyO5i3^2!%1]$3^i3_2!%1<$3_p!,pL%B0!'PQ'p,2HiO5!$JV$3!$7t&<iQ6PO3Q4!$,R$Hn01!$:>$20100f0O!#JW$!$:t$4!s[&8SQ4kO3e!%/E+1Z!'c|/8QO1S>up!'Pv'>vQ8Xp!'L~$!$#L+=Q!s>,Q<dQ!sX+!th$!$#=-?Q!$#-??Q!#~w2<h!#~`5?!#~`/>w!#=y%PQ<jQ<k!#~#%!#~0-<nQ!#}i'!#}T$<sQ!#}&'!#|f$<vQ!#|R'!#|H$<yQ!#|4'!#|&$=1Q!#xK'!#v'$=>Q!#sY'!#q?$=EQ!#o9'!#m4$=NQ!#k4'!#iG$=TQ!#gn'!#f[$=ZQ!#eM'!#dO$=_Q!#cb'!#b|$!#bFTQ=cQ=eQ!#aH6!#a58=mQ=of0fRO1Q=nQ=kQ!#M;%JQ>Kf0fT!#5;%IQ!#Ce%JQ>[f0fV!#5D&Z!#3m$!#C`$!#]A3!#J_4!#D0<x!#It-Y!#8e%P!#_g'>^!#Z@;P!#:l'Q>1!#Ez+3!#Kr8RQ>1!#O1,^!#Et'!#Cy9D!#Y7&@!u;+y!#C,9Q>^!#FE+8JQ!#Kp%QQ>9Q!#KW$!#K>79O2S>z!}f$!#7A@R!#6u,!#7%-J!s24T!s2-!#Ar<!#V:$!#Uu9!#Ub8>EQ>G!#d|%>Ff0f4!#;5%jQ>k!y/'u!#J?%H!#@O&!wN7KQ>L!#PB-X!yi'\!sx&!yA$I!yi4!#HL1!yf;>!yf0[!yf&!y[$!sz$>y!yf<^!#JB-=!uG&yQ!#^:&>5!#Ie5{!sc'y!#Ie,|!#HL-c!#`i?G!y|'C!y|+}Q8MfJ!zX39!#|{$2E!uv@MQ>}!uv/B!#JJ-J!#JJ3!#?`+I!#CJ=I!#?],S>~!s/$!#CM%i!v~&@!yv$!#CMFL!s24!{D;K!s24!#?Y4!#ShY!#SU8>WQ>Y!#5S%>XQ>IQ!#I3%J!{J/!#kn%!#5S%!y2'!#kB5?0!s/$TQ=x!y2,?1!#Xu5!#j:$J!{Y4!#h|1!#J/:?2Q=~!#J/+?3!#Y=+!#iV$J!#Ps&!{_8S?4Q>3!#J8+?5Q>yQ!{@&RS?6Q>|!#QY%!#LT$!#K`9MS?7Q>4!tW-8Q>r!#QB$@!uh'e!~C&;!#Q%$CO!#Q%'~!z5'!yn-!#5~$?!#Q%AQ!s24!#65@T!s24!#6;N!#Q/?!#Jq=f0fUO1Q>gQ!#s-$!#Q'$x!w[9WS?9Q=s!w[-:!#`S+=xQ!yr&WS?;Q!yi8?2Q!xv/?4Q?5Q!x9%?7Q!w`'Q!#J|$!#Jc0Q!#:2_W!s24T!s2-!#NYe!vf,?9Q!v5/!v%I!#sV%5`!#8X%K!#8%&!#\#9y!#?K,4!#6D$!{j&!#?K94!#?K,6Q>7!#6{%H!#O`3!wF$d!#6e+G!#S19g!u-'C!#OA-;!#OAM!#N{4!wxf!#OG~!#OG~!#OG+!s0$X!s+$YfL!s6&!#Fm$[fS!s6&\!s+$]fy!s6&^!s+$!#NoL>w!#NoU>v!#No+i3`1D!sJ$`i3a1!xX%a!s+/Q88!#Nb%VQ69Q80Q!+/M%!$~1&p!+9N%Q7U!%yxE1JO3S?<!$m,1?<O1S?=!$m,$?>!$m,B?<Q?=!$m,%?=!$m,/f}O4Q?>!,k98LO3S?!+_8-Q??!$m&A1OO3Q1nf>!%5@<1P!$}t1!$vNu<TQ4c!$l2-c!%OML36S?@!$to-f2Q4nO2Q;Y!t~&!$tG3S?A!&$[%8p!'r1$Q<pp!+5m&A!$ixA!$}[B7!#V%,!,FK'3!+7c$?BQ!+F^'GO2S?CO2S?DQ8!$S2%5!zK,1Q!s>,Q4tQ9@Q?CQ9@!{M&62f0!+A=$4!$e%'g03M^Q?CO1Q?Bg03O5!+1P9!+6g%cO!tz$O6Q15!$al$!y%%2g03PI!s2%1!$c8%2p!+=p2!+I<6OO2S?EO1Q?CO!,R01p!+>C&?E!zS$!sC+!#YB,?E!#WY$!+>@<!sH:FQ!+=Q<?EO1S?F!&Xl4?FO1S?Gp!+=Q5?GQ!+=?-?F!&XW;!+=?7!tA%HQ!'A,+!+=?,?H!&:X;!t/2!+=-G!s,1Q86O3eQ3WfO!-RV$G!x-3!,cr1Q5~Q7r!vj+!+H6'6!+H25Q3WfP!+T<$?I!+T<-!+H6-@Q?I!wc-!+H0-D!sA4!+T<,!+H&,!+T<1?I!+Gh1!+T<$?!&ov4!+T<9!+GZ,!+T<$V!+T<<Vf0!t?$p!+G1S!,]A7!wU%!$cm$!+Z9-G!+Z9/f0O6i3b3Hg'pB013bi3c3ai!s3%cf1!$fc4!t5%!xH,RO!+Yy0!,=`-p!,od$Q!,=DOp!-7Y$O!,<a/!,5TlS!x=%S!,5TF!x$/S!+bT:!,5u~Q6oO3e!+f|'M!,wf$i3d5EbasepB213dQ7Eg03Q^fPf8O2!}+/QO1Q7Hp!+AH&Jp!,/^%?JO3eQ7Bg03S2S?K!sR$!wy%Q5mQ18Q7Ag03TFS?!/II%Q7IQ3NQ7KQ4sO2S?MQ1!#>A+Q5mO3!#=P'!s4$f6!+A1+7IQ?MO4!'cG$!+i-%Q!,1++!&A++!,15$5lO2S?N!+{^+Op!#:R&O!+{a$!#9k$O!#AJDDO3S?P!#AJ2PO1S?Q!#AJ%R!#AJCPQ?Q!#AJ&Q!#AJ0wO4S?SQ?R!#AM8FO3S?TO1S?U!#AP,TO1O2S?V!#AS>IO3S?W!+yr%S?X!#AY;J!%@O2?YQ!%-pA!&#IE!&1&&5lO2!+vK$!&0}'!%XHI!&F/$5l!&0z$0!&0z$!$za$Af0Q1\Q8Qp!#nw&!#A'X!t7+Q7K!t8%?M!-#c+!yj-Q7L!u@'!sH$!+pi'!zH3!,-\,!z>$7N!z%,tQ1BQ7IO2!sd'O9O6O6Q6~Q!|N2kfJQ6}Q!|H+1UQ3TfJ!|<-k!|<0kO3S?Zf6Q3UfJfF!%tv1!yu/?UQ!yM2?XQ!x_qj!x_'!&6|13SO2!-2~I!xr3j!xr'!sj%!xr+3!}>$[!xk`?ZQ3TO3e!wf&1UO2S?\!wa'x!wa26qQ7DQ6w!wb1iQ7D!wc,6q!wc/6qO3S?]f6Q3jQ7Df9!wd~!wd=!wj2gO2O3S?^Q4g!wr3g!wjV!wm&gO2S?_!#@g+!wz%!#@v+!x#&Q!wxc]Q3iO3eQ!wm+!,[c1h!uZ$!,f[/!,n,-!,eg'!,g',T!#:Y,!,OS,VO!,\G,U!,OF'f3Q6sO2S?!+B=$!,N|%U!sj'!,N|,V!,N|5WO!,N|3X!#@`2X!,N|/X!,fg/X!,fg/X!,fg/X!#@N/XQ!,fg-XQ!,ZS'W!,fg,V!#?;$!s,IQ!+pg3300!#Dl4!+p|%T!#Xw%!,NR%S!,NR1VO!,NR@?`O2O!,NR9W!vP3W!,ZPGf5Q6uO2S?a!t%0!#JK1g!s4,!,fH,W!,fH/!#IwD6jQ?!&/G$Q?a!,fHA!#I\2!sX$!,N1:V!,fH,!#I]e!,l&3!,q$C!s-$Y!s-%3:S?bO4!#:a2hQ7CQ?b!#5~0fQ7C!#:c,h!#:c/hO3S?cf6Q3gQ7Cf=!#5~~!#5~4?^!#:Q6e!#:QU?_!#:J%e!#5ImcQ3f!#5I/!#Ho/6nQ!#H^$!yc%!'/6$dQ!-7I%?dQ5oQ5aQ3P!-I@$?e!&PB$?fQ6!%]y%!#ZZ&QQ?dQ!s>,Q<aQ<bf0Q!sY$Q!+bo17NQ?OO4S?g!#HW+5aQ3o!&B;%!-]a&!,RE,C!sP0!&eV-!-ih'!|5$!sg1!-^J67O!uS%hO2S?i!wE,!s}%1rQ4H!#WL%!-Ps%!t#7P!#IwDEO3S?j!#Iw2jO1S?k!#Iw%l!#IwCjQ?k!#Iw&k!#Iw0xO4Q?l!#It8GO3S?m!#dC/mO1O2!#Ib2HO3Q3k!#M1$>!#I\+?W!ue$!%R8'!|?/!#bO%!&J@@!#C}G!%Z$%!s5%gQ;QO3Q5^!,A9'!#?f05^O3Q;m!-P6O!s+$!&4~3!&iE$m!x[$!%lv%;S!xO&O2!#?{'!x^$;nO!-[37!y/%P!yh&<fO1O!&j_/1LO3O3!}p`1rQ5C!tv21mQ?hp!,Z4&!u$0Q5C!&K`&Q!&Z|$?h!#87$!,Z`$!-Zn&!{F&!s}3!u?%4q!|%%n!{]+S?!}J%O2S?p!vb,5a!v@'!{x-!|y%!&0U$!sB%!sU&f0!sM-f2!yx$p!-S6%3UYQ4HQ!t5%3O6!}:,!uD2n!'cz'!-Oo/!}r25C!}r'Q?i!vH1!tR$eQ7PffO6Q3Q!~g$!,A7<Cp+01Kf_!-PR,5aQ?O!sr/!#4h+!#50&?g!|`$!sH'p,1pfn!%_J'7!#7$4!-NJ$!#;D%p!-NJ%Pp!#6Z%?J!,Dd1!#^T1!&Nu3pB2139i3e2K!#w|$!z7%\i3f1!#uo$fi3g2K!#y+$g!su?!%G0$h2K!#tM$h!sREi2R!$EP$ii3j2E!s2%j!#`W6!s^1k2K!sR%k!sRC!s+$9!sL+!%J^H!vC3:i3l2N!#zo$l!s+%i3m2Hs!s2$!%HT$!,Ha%!ujEn4ai!0IY$3n!tf20!%IV7!,IW%!x7B`!x=,2`Q2}Q2~Q3?!$+1$30Q3>!$?0$32Q3=fA!s1$6Q3<!s/$3Q35!#:=@fOO3S?q!#::2qO1S?r!#::%s!#::CqQ?r!#::&r!#::0CO4S?tQ?s!#:=+9fO1S?u!#:0+9f!#\{$v!%cp\!&$G<Y!&5KO!x,$!%a`';Q3]f1O2!&5Q1!%a>+WfW!/gR-[O2S?wO1S?xO2fWfC!#8H/!&`0H!vK/?uQ?vQ?@Q!#wW+fWO2Q?x!t'$4!t'GO4!xy$7Q3;f9!s1$9Q3:!tAA!%rQ~!%rQ7!&,v$!/2l'?yQ!%r4/?y!#{VN!%qD0_!-r:$!%q>%!&eU$!#{_:!%fY%`Q!x3%!/qs$Q?z!&;0$4!x:e!{G\!%jc+Q<9!{'Rf1!u|$!'N^&<;!{29_Q1aQ?z!ug$f;!zxIO4!s$5i3o4Hend!tT$oi3p4Hst!%Wf$p!#8PDq3Hsc!sS$q!#8QGa!#8Q6!sy1r3H!0Z&$3r!sSC!s+$b!sLHc!tGEs3Hs!#tr$s!#:#1!sy90!#:mB!s+$1!sLH2!sL?212mi3t3Hm!$2x$ti3u4bai!s4%u!sg$qi3v1!$4`$vo").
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
