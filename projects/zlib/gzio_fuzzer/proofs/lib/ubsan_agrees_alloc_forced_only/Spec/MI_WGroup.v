(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WGroup.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 18 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree MI_WFree2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WGroup () := KReplay.lz_vm "##t$C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$4aptrI!tD72eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3add!ua29Datatypes3snd!tF>N00!u~wUNIT!t~=mul!tCv:get_stride!t+qI_Inv2MRK!x,?2!sD=8positive!sKI3!t6@1!uRv7g_align!t%v5ig_ok!}?85proj1I!tBwnv_G!|}/!tD-3and00!tD{S!t%x6!t%$H00!vf=2!uH{L!vK}M!t%}A!t%}R!#7P=2l!#4%o7MI_Geom9!#5+$_geC:!t+m9MI_WGroup2NL7g_hosts!uQ<7div_modK!#:|:1!#8><div!sC=subC4!sC&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1K!#;e:4list01I!sw5:ZM!s1';!u&%!w6$!#3]3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKi!#>V-!u@3uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!#8u%False!#9:96!#G;$!sB83not!}u<=mod_pos_b!uz@:comparison!v$>!sL/2!#6c=t!#4374True!#AVk3Lib9LiaTuning9zify_done!#3PA2K!#3PL2!{4D5Psatz06!sOK5!sOK3!|z>3Pol!|xF!sp&4!#F+?3!smK2!vv<3nat!sEC1!w<N1!#7F?3!sD@2!#5HE8!ty<6option!sl8!#5?1!#JGG!#6/E3!sIE5!#6RH3!uqF5!sJF3!#O`vm_last_idx!#5p'!#3<%4Zdiv:!#?%$mult!#LQvgbas!#Bx|8bg_!t0%!#Jwusstart!#5&<prod01!#V[<fst!#Ei|p_mod16!tL=app!sC,5Lists7ListDef3mapI!uMA!#XGwaadd!#Zg<shiftr!sF<4lan!sdCl!#Gp<lo!#]jo!wS,5zlis!#>B<6to_nat!}1+!wP%4List2In!#?:8iff!#^f8or!#@1-7Classes9MorphismsBsubrelation_proper!sU?:respectful!sM-Program6Basics4impl!sk5>!sk+_PropIiff_!s&+mpl_m!sF&!t#=flip!tl?F!uC/!tx8!sY4@!sY1f!sS@5flip2!sH?!uL$flip!uI%!t'-!u-@reflexive!wI&_proxy!t7@!sY,!sc0!s\7?R!tR'!s6%=iff_R!s\'!y~7:in_app_iff!#>IM3!#;AH5!#:Qvsize_class!#6?{5res16!}m<9add_assoc!#6#;3nat!#_-92ex!#i%>of!~q$!#4=w8in_!#4@$!x,5;Zify!yM&7rew_iff!#hW=ax!sjB9and!~G%!sOB6eq!t:$!sLA5mkrel!#5i78iff!~/&!t7Amkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!xX%_!#8R$_eq!w4<8max_spec!#EjD4!#\u<mul_0_r!sGAmod!#3+67map_app!#@A|nl_list".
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
  ltac2:(KReplay.run1z (kr_t_MI_WGroup ()) [] "##b;p%1p%2p'2g0000g000NS10p,2bgQ10g001fS11g002@S12g002^S13g003>S14Q14g003[S15g0048S16Q12f0O3g004VS17O2g005nS18g006Kg007ip,2stp,1gO2S19O1S1:p,3idxO2S1;!sX$9?S1<g009]S1=Q!s%'g00:BS1>O1O1S1?O1!s/%@!sY$:gS1AO3i201apB0120g00;Ep,1X!t?&2LSp,1g!uS$p,3aigg00<`!sH1g00>9g00>T!s>1O3S1Bg00?oS1Cg00@J!sF/BL!ui$Ae!s7-2O2S1Dg00CAS1Eg00C\!su-2S1FQ1CQ1BQ1DO2S1GQ!sK$E7!tF5H!sO$FQ1GO2S1I!sO%FRS1J!sN$O1!sF$HQ1IO2S1K!sF%Gm!so-1LO3!sK$!sX,KO2p,3INVO3!s$'S1L!v?2p,2HgO8O7Q!uk$IHS1MQ1AQ15Q!xY$!sQ$O3S1NO2S1OQ11Q12Q13Q1NQ17O2S1PQ1AO3S1QO2!tO$OQ1Q!sM-4!s%$!sS'RQ1;O2Q1@O2!s]&Sf0!sZ%g00Id!v91Q1L!ty&1gg00KB!tu$Q1MQ17Q1:O2S1T!t9-:!t3&U!t%&V!t`&TQ1VQ!t7%TQ1Vg00LcS1W!td$@g00MDS1XQ!{c$M^S1Yg00N;S1Z!u{-1pO3S1[Q1RO2S1\!t7&]O2!tM%p,1qQ1]O3S1^eS1_Q1^g00NXS1`!te,aQ!vy&!u/$b!s4'!sB$c!s4'UO2pB1000!s+%S1dg00OIS1eQ!tE+f!sS'\O2Q!sa,]!sa3gQ1`p,4size!w8$S1h!sR%!s;&O2!sa'!sC$i!s4'3!s[1jO2S1k!t%1lQ1`!xD,m!x0$!tW+P!tW3ng00P:S1og00PZS1pO1g00QFS1qQ!s3'fS1rQ12!s3$RDS1s!s3+bg00SFS1t!s8'T1S1ug00TPS1vQ1vg00U0S1wg00UPS1xQ!sQ&Q1uQ!sG$Q!sB$V4S1y!xU%V_S1z!yM$!uX${g00WBS1|Q!s<&AO2S1}O4g00WiS1~O7O6S20g00XI!t+,wO2S21g00Xkf0f2Q1Xg00Y]S22g00Z=S23!y6%!s6%]f0f2O2Q23O3dg00[I!t9%f1O3O4S24i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!{_'@!{T%25g00[h!w9&26f0i247__arith!sX$4S27i257__sat17!s:$5i26!s7&8!s7$6i27!s7&9!s7$7i28!s7%20!s7$8i295heq_q!s5$9O!tX+N!~I$8!ta$Y!|l%O2S28O2S29!#3:&!s9$:O2O3S2;Q1W!|-$@Q!|B$Q1aQ1dQ1fQ1gQ1hQ!y},!s\$<!y}$!ze'2:O2S2=!z$02>Q1mQ1nQ1e!s],?!s]18!z\22@Q2!v'&!ux%!um%!ub':!us&1!s7$:i2;!s7&2!s7$;!u{3:!u{1:!tS&AO2S2B!#4U&!s9$C!u{%Dg00\ES2EQ12Q2:!sk$!vn-29f0O2O3i2<1zpB012<f1Q1Af7O6!sO2!zv$O3Q!sq&C!sq-!td$2B!sq%!sl/3!sl,!sJ&!sl'1X!s<$YQ1ZQ1[!#7l&!u0$FO2S2G!s3&H!#5[/2HO3S2IeQ2IQ2<Q2>Q1eQ!sR&!wH'GO2!wV-H!wV1!xf&2?Q2@Q!#6=%!sb$b!sZ-CO2S2J!s]1e!sQ9A!t,3!#8F%O2g00\aQ25O1S2KQ2;!sG%g00]:S2L!sL%!~2%]ag00^G!sY$^mS2!#63'eS2N!#<f$2=Q2M!x,$@O2!sO$_IS2Og00_eS2P!vZ,QeQ2Q!{^+O2Q2KQ2D!tk&2L!{u&!s}+J!s}$C!s}&Q2OQ2P!yY,ReQ2RQ1W!w$+2K!x<&2G!zF,!wi%3!sK'S2S!xt%!tA'!s>$!tA+!vV&SO2!tI$S!tI1!sj+TeQ2TQ1W!#8z-!tM+!s;+!{q,!sN/O2Q1j!tR0!sD,!tV,kQ2MQ1j!tN0!#:8/2UeQ2Up-0!zg$!s%3g00aDS2VQ1pg00adS2Wg00bPS2!#>&%c9S2Y!s1&b!s-%dKS2Z!se$<Q1>O1O2O2S2[Q!sY'dlS2\!v}$Z!s7%eU!sN&S2]g00f3S2^!s@%f\S2_Q!s%'g00g;S2`!#FP%2aO1S2bO2S2cO3Q!sZ$Q2`O2S2dO3O3Q!tg$!s>'_Q!s_$2!tU%Q!tP&]!sE-b!ty$3!sA4aO2!#D#%2eO3g00gZS2fO2Q!v5$Q2W!sy'!t=%!u_&Q2cQ!tV'!sw+e!s6%fO2Q1oQ1pO1!s7$!#=X+hFS2g!sT$!s+-!#=j%f4g00hdS2hQ12f7O2O4f!sC+O4f1!s[0!sL%6O2f5!sJ-3!s2,O4Q!#>^+iBS2i!#>16Q!s=;0g00ifS2jQ1vO1Q!#>o8Q!#>j&jHS2k!s1&kS2lQ1=!xb%!xd$mQ1|g00kPS2n!sK%l3S2o!ur${Q!s_$!sW+2S2pO3!s;-=Q2l!sr'!sE$qO3O4Q1~O7O8Q!tn'!u=:!u,?!t2'?O2S2rQ1|Q!tl$Q!tg3>O2S2sO3Q1}!tH+!tFaqQ1|Q1}!srg1{g00lVS2t!t}&2lQ1?!{P$!t+Hg00m=!tEV}Q!t@0!x$&u!tC&g00ma!se7f9O6!tb-!vEA!wN$!wZ&!s+%s!#ER&!#4$'3!sM'pQ2u!|{%{O3!x;-!s+%r!s=%!sR&m!sR&!y]+!s$'Q21Q24!#E2$!#D~$!#Du$i2=4__x1pB012=i2>4__x2!s4$>i2?4__x!#>o$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__p!t0%D!#7U:Q2!#?o%f5!#9,'f2O!#34$!#8w&!sG%4!sG,1!#PV$2!#B^&f8Q1AO3Q1MQ1@f8!#Og%MQ1Af6O2f;!#@:&!se$4Q14f5!w8,Q18f6!t>$!#QX&!sH$8!s3&8f9!sC%!t]'!s+>12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q1M!#Xo$g00nEQ19!#8=$C!#;5':Q1N!sH%Q2AQ28f9fEfHp,3SZ0p,4HidxO=!#I\$!uW2Q28!uX0Q2A!#Z&&O2S2v!#<9%w!sQ$FQ1;O2S2xO3S2yei2E3H1!#Im$Ei2F2H!#J2$Fi2G2H!#JO$Gi2H2H!#GU$Hi2I2H!#Gg$Ii2J2H!#Gy$Ji2K2H!z;%Ki2L2H3!s2$Li2M2H!zG%Mi2N2H!zY%Ni2O2H!tF%Oi2P1H!s1$P!s+$!#Ht5!s+$:!s+$!#H^%Q2y!#G,&w!v+$!v2%3f0!x;&A!#G,&g00ocQ!u~&Q2xf0O!t&%Pi2Q2D!tk%Qi2R2D!tk%RQ1Se!s<%!s6%i2S2SM!st$Si2T2_H!s2$Tf1f0O2n20010!s#$12!s/&!t-'U1A!sQ$U!sWIg010C!y3$g011\!#I0+3g013>Q19!#_L'2z!u^,e!sM+!#Ww'g014X!s1+58!#[2/Q2zO4O3!sg9[!s=-o").
Qed.

Lemma res16 a d : a mod 16 = 0 -> (a + d) mod 16 = d mod 16.
Proof. intros H. rewrite Z.add_mod, H, Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.

Lemma nl_residues r : In r (map fst nl_list) -> 12 <= snd r mod 16.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WGroup ()) [] "#$b|p%1p%2p%3p%4p'2g000NS10g015Ug001fS11g002@S12g002^S13g003[S14g0048S15Q12p,1pO3S16g009?S17g009]S18Q!s%'g00:BS19O1O1S1:O1S1;O1S1<O1S1=O2S1>g00:gS1?O3g0000S1@g00QFS1AQ10O1g0176S1BQ!tm$7SS1Cg017oQ10Q12O2S1D!sA%58S1E!s<,Fg00aDS1GQ1Dg014XS1H!sD%g018OS1Ip,1pg00eUS1J!t|$!tt&KO2S1Lp,1qO4Q!sf$Q!sa'Q1IQ1LQ17!sS%2g019gp,1q!s9$;O1O2S1M!s]7p,1pQ1Jg00jkS1N!t;+OO2S1Pp,3idx!s^6Pg003>S1Qg01:G!sM%!t:$N!s%-!sq$O1S1R!s/$2S1Sg01:eQ1?!sR'!uT,TO1O!v?$U!t=91;EQ1S!s^$8!s%4!u-,VO1S1W!tG%!tD'XO4g00P:S1YQ1DO1S1ZO3!s$'S1[O4S1\Q1C!tB$0Q1Fg01;bS1]p,1pp,4sizeQ1?g01=>S1^Q1Qp,3cnt!w6,S1_O1S1`O4S1aO4S1bO3S1cQ!yB,=^S1dQ10f2f0!yh$IHS1e!sh$WO1S1fQ13Q14Q!z~$f3O3Q1=!v-%gpB1000i201lpB0120g01>5S1hQ!sx%1Q1cO3g01>NS1i!s;,\O3!s3,!t_$jO2S1k!y5$>hp-0!s%%i211BpB1121i221A!s1$2g01?WS1l!sM+!tU%Q1hQ!s;'!s2$hO4S1mO4g01@>S1ng01@\Q!s^1121!s^2g01AW!sI+Q1nO4S1oO4S1p!ws$WiS1qg01B5S1r!sq7hg01Bh!ss%O2S1sQ1mQ1pQ!sT'!sK%Q1s!s+$og01CU!s=%!tA+f0f1O2i231y!vv$3i241x!s1$4g01D7O4O8O8!vb&2!w+$Q!w#+2!w#/2!w#&tO2f0Q1eQ!x>22!x>-uQ1ug01Dm!v$+E`!s1+FVO3Q1uO4O=i255lemma!t`$5g01GF!z]$\Q1bf1O4!tZ$iQ11!s<$H!t9%Q1EQ!#5Z/vQ1QQ16Q!#3E$wO4S1xf1!u@&!sa2!sR%w!{>/yO4S1z!sWA6Q!#35${O4S1|f1O3S1}!sU$!s+&g00[hS1~O2!s$'Q1jO2!u71x!vD%!s6+z!s62|f2O3S20Q1iQ!s+,!sz0tQ1gf0!sz03!sz2!s61|f3O3S21!st$!s++!sz0!sr-4!sr2!s61|f4O3S2!sY$!s+,!sr+!y+65!y++f0!t4,5!~}$\ES23!s8%!s+$!sc40!sc+i261r!y;$6S24Q1@!wa$3Q1K!sG$S2!wr%eQ1ff0O2i271z!sU$7S26g00MDS27Q12g00M^S28g00N;S29!xG$Q!t@+p,2bg!tj$4VS2:O2O2S2;Q2:O2S2<O2!u8$2p,1qQ2<O3S2=eS2>Q2=g00OIQ!sQ+?!tY$?Q2;!v3&?!s?$!s1'<O2!#3p$!s+%S2@g00NXS2A!#70'!uK$B!sW%!s;&!sf+!sC%C!s4'3!s[1DO2S2E!t-1FQ2A!vJ'!s]'KO2Q!sk+25O2S2G!s\/!sY$6!s{&H!s\'6!s\/1>O2S2I!t:1Jg00LcS2K!t?'g00\aS2L!v[%Q1=Q1?O3S2MO1S2N!s<'KQ1Qg005nS2OQ1=Q28!xK,PO2!tp$O3!t3%g00]:S2Q!sH%Q27g00]ag00^GO2S2Rg00^mS2S!vK'eS2T!xD$?oS2UQ2GQ2SQ25!t+&V!tq$_IS2Wg00_eS2X!tI,YeQ2YQ2K!xJ,ZQ!uA+2:!uA$O1!s6';Q1QQ2OQ2:!xS$Q13!s^,[!u6,S2\Q2Q!sA%Q2RQ!tx%2:O2eO3S2]Q2U!w^'[O2!t{$[Q!zM'^Q2WQ2X!t#,_eS2`Q2_Q2K!ww,aQ!vy,6!td&!vt&!sI%O2!x,$!ta,bQ2!#5>$=Q2TO3S2cQ2UQ2I!tl$>!#8%&2d!tM&!t8+eeS2fQ2eQ2K!zG1g!tQ+!s>+!tU,!sQ/O2Q2D!tY/hQ2Q!sG,!t]&i!t]$E!v+$D!t]+j!t]%!tH1keS2lQ2kp-!#B9$!s%8Gg00PZS2mg01GeS2ng00bPS2o!#3,$f3S2p!s1&\S2qQ!s%1g00g;S2r!#Bd+S2sO1O2S2tg00dl!sa%dK!t:$J!#9b%Q!sy$Q2sO2O3O3Q2nQ!t>$Q2t!sA'qQ!s{$2S2u!zq$ad!sI'u!sI'rO2!sA$gZ!#6u&YQ2mO1O3S2vQ1A!s3$g00hFS2w!sX$!s+3g00hdS2xQ12f8O2S2yf5g00QfS2zQ12O1O4f2Q!s2,8Q!sR%4O2O4f1!sw1!s@$6O2f3!sX1!sD%!s8%!sh+7O2S2{O4O4O4S2|g00RDS2}!sK$g00iBS2~g00SFS30!s;'T1S3!s-$PS32Q32g00U0S33g00m=S34Q!sQ&Q31Q!sG$Q!sB$UPS35!sB:V4S36!v#%V_S37!wl$?O2S38g00lVS39g00jHS3:!sA$<O2S3;O4Q1qO7Q!s}9Q!sx$Q3;g01HQS3<Q!sc&TO2S3=!sc&O7S3>g00ifS3?Q32O1Q2~!su9!uO8!tKB8Q39!tF'9O2S3@!tF&g00ma!s`7f:O6O7S3AQ!t^B!s=9g00Rb!twV!w9%=O2S3Bg00WBS3CQ38!vD'6S3D!t_+!spGKO2S3EQ3Cg00kPS3F!xL%l3S3G!sM$B!v5'RO2O3Q3@O3S3H!t>'8!utC!tRAF!s+$=Q!t:&!t7%NQ1:O1S3IO2S3J!s<';O2S3K!~]$!wq,:O2S3L!yv+!tY_!v,%!#F\'3M!t5$J!t&hB!sr$K!srhLQ3C!vN'=!u~'VO2O3!t,3!ufGfO2S3N!tm$!{X'O8!s$%S3O!s/%g00XI!sq,3O2S3Pg00Xkf0f2!#?,$Y]S3Qg00Z=S3R!#Cw$!s6%]f0f2O2Q3RO3dg00[I!tF$?f1O3O4S3Si284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@i2A4__x7!s4$Ai2B4__x8!s4$Bi2C4__p!t>%C!#;`>!#?c&f7O2S3TQ2Sf7f2O2O2S3U!sD,!ys$Vf9O2S3WQ2MQ1~!#=V%3X!#C[-!#>1$f9O2f!w8$Y!#=~&!sn$Qf5Q2Of8f7O2O2f4!#Ev%!z}%f9!s5&!se$!s{%f7!sV%9!}|$1eQ1ff7!#Gv0!#Ef/3Z!sA812;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#U~$!#V7$Cf0Q2VQ2[Q2P!#Xj$!#?[%g01I8S3[p,1jO1Q2:g006Kg007ip,2stp,1gO2O1S3\Q25f8f;f<p,3FITp,3CNTp,3SZ0p,3STRO@i2D7__arith!y?$D!uZ%!#Hp$3]ei2E3H10!sB$Ei2F2H9!s2$Fi2G2H8!s2$Gi2H2H7!s2$Hi2I2H6!s2$Ii2J2H5!s2$Ji2K2H4!s2$Ki2L2H3!s2$Li2M2H2!s2$Mi2N2H1!s2$Ni2O2H!tF%Oi2P1H!s1$Pi2Q7__sat1!t>%Qi2R!s7&!t[%Ri2S!s7&!tx%Si2T!s7%2!su%Ti2U5heq_q!s5$UQ3]eQ13Q1w!#J^%1JVS3^!#U8$f5O3O6!v3&!#P;,Q1xO3S3_!#DH%ef6f0O!{~%Pf0O1!#R4/5!#R415O3S3`Q1iQ!s+,!#R4,!s`-6!s`26O3S3a!sZ$!s++!s`&!tr5f7!#Xr+3b!#Ro+z!s?$!#Rj%zQ24!s2$2!#Vw&!#LV$!#7x+cO2S3d!sG$!t0&f0!#<9%eO!#3I$7S3f!#S++3c!sE&gQ26Q2>Q2=Q2?Q2@Q2BQ2FQ2HQ2JQ2A!sO'!#KC%3c!#OS-3gO2S3h!|V/Q2K!sY+!#K5'3c!#K5/!tJ+iO2!sj$!~]+2Q!sC%Q2TO3Q2UQ3hQ2SQ3g!sW&jO2!#K2%!sj+keQ3kQ2ZQ2\Q2]Q2^Q!#Lh%aQ2bQ2cQ2dQ!#KS%gQ2hQ2iQ2jQ!#J&C!#G\+Q2|Q!#Ed%!#:t;>!#;>C!#B%YQ!#A%K!#?U$EQ3MO3Q3CQ!#@V6!#;<&Q3PQ3S!|h$!}G%!}<%:!#9o$!#9g$!#9_$!#9W$!#9O$!#9G$!#9?$!#97$!#9/D3UQ3WQ!#8L'3cQ!#8;,!#7-o3jQ2[Q3i!#7-/Q!#7%,Q3\Q3g!#6jB!v#$!#6_&!{F%le!s;$E!s+$F!s+$G!s+$!#5E$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!wJ%T!s+$UQ3le!}Q$d!|M%!#55$3cf7!#55$yg01L5!#5I$!~Z+!#5O9z!#3\'ef8!#5L;|f7O3S3mQ1iQ!s+,~!#5:3|f8O3S3n!sH$!s++~!#5$99!#`n5|f9O3S3o!#5$&|Q!#`A/O!~'&p!#4;A!sO&!#4,%1O!#4;/pO2S3q!#4;2!sY'!#XJ+O!#XJ0!tJ'rO2!sj$!#4;-!sC$!#4;+qQ2SQ3p!sW&s!#4;'!sj+teQ3t!#4;~!#4;~!#4;m!#HO$OO2!#48~!#48_1O!#48|sQ2[Q3r!#48@p!#48P!{C$u!#48~!#48/ueS3v!}Q${!{A&w!#4>%1Of9!#3|:|!#@Z,xef:!#4#43o!s+'~!#3j3:O3S3y!sF$y!sF$!#3b5;!t0-z!#3e-;O3S3{!#3e5!#3Z$3vQ!u8/;!u8$3xef<!tr6{!tL&!tj-<O3Q1~!t_6=!#5C7=!#CB+!tYC=!tY+>!tY3~!tA9?!tA-n010!s#%!s_,n20!s<'2110!s3&!sF?1!sFS1!sF_!#y3%3Q1bO!vB%2!$+a$LXS3|Q!#P}%!#yW&!$$,+Q1]f4f3f0f1O4O4O3g01M7S3}!~@&2!#Q@%f2f0O2Q2Sf0Q1Qf2g01MQS3~f3!$&J$!#PE%0f4Q1If6Q29Q1QQ2:Q2Of0f5!sG%7!#ZG$40!sX$3O2i2V1k!u;$V!#Pi&S41Q!tL51!tL01Q3~f2!tG23Q1If5!tG24!sG$!t?,!t:'!vM,!v%15f4f1f2!v%%S4!tb&Q42!tb63!tb03Q3~f4!tb25Q1If7!tb26!tb:!t:%g01N1!wY$2!ul$5f1n21!xj%1012!xr%0i2W1i!s`$Wi2X1n!s1$Xi2Y1q!s1$Yi2Z4size!s4$Zi2[1p!s1$[!y3+Q!y-%41pB112W!s+$X!s+$Y!s+$Z!s+$[f0!$-9,f5Q1`!#W<$6!v15Q1?!v2/Q1?Q3~Q1`O1S43O2S4!wU$S45!v=&6!$2S&!v?0!#w,'!vD+S46!x'0!tG/!ss+7Q!sL/Q!#O^$!sI19!sI&!u#&3VQ2Sf1Q!te%!sJ&:!tb71!tb5O3Q3zf0!uo,!s~$Sf3!su1=!su74!su81@!wa$!sU55!sU+S47!sX&S48O2S49!#Cy/48!#9N$4:!#Cy'g01OPS4;!tv,6O2S4<Q2Sf6!ty$S4=!v0%!s;'!x#$g01P7S4>Q1?Q1_O2S4?O2S4@!wU%Ag01PTS4BQ4<Q4=!sa1Q12f!#4H$4!yv$>!y,&!s9%S4CQ1_O1S4DO1S4EO2S4FO2g01Q=S4G!sw$<Q27p-0Q4!#~I$!s1%Q4<O3eO3g01QcS4H!xq'S!t>/!s4$!$:^$RH!xL$f0O2O!#_t$3!tP'If6f6Q27!#p_%Q44Q4Fg01RfQ1!#@u4Q!uG1!s18Q!t\'!$%3$1SL!tV+SoQ1Q!tV&4O2i2\1m!s]$\!}j%!vP$?!s`%!#p&$4JQ43Q4Eg01TSS4K!}_&!s%%3~!|b$!tU83|!sm&3~f0O1!w9'Q1`Q4DQ4K!sA$!sr+^!sa0~Q4Cg01U8Q1_Q1_!t^'_O2O<O<OBS4LO<O6f2O4Q!xn$Ue!y2,MQ1!#y,$S!s:'!#D@%4!s4$!}%&1e!t&$?!sD0?O3!yj%N!s5$2!#Kj5!t~&!#v{$!#I'+!#ul,2O2f1!#ul+!#ID'!#U4F!#j8$@!#j8&!$>D%2O3S4OQ3NO3Q3Cg01VG!sZ-BQ4OO3!#Ha%!}w$!#jk+!#HJD!uG'!#GZ$Q!#8d$1O2S4PQ1fO2!~[&1=Q4P!#3#&3!#G`-!#5z'f=O!#ax$D!#EL4i2]3z!#ac%]i2^3H!s3&^i2_3Hk!#aJ$_!#Es%!t[+47!tR3!#3y&!#B]%!u%'6!#4D,Q!#m/$4RQ!#^M-1f!#4=%S!#Q8+!#48$!#id%!#4-%T!y5%!s;+!#3k%UQ4BQ3TQ4T!sA,FO2Q4GQ3!s9%7p-0Q3T!#3''!s=$O3eO3Q!~~=4If7f7!~\&7!~\'Q!{E&3O4S4VQ4UQ4MQ!zR9A!uO'!#S8&f!#S8-4SO2S4W!#S80!#Sq$K!s_+!#S>+fQ!#S>/!vP'XO2!sp$!#S>/f!#S>-4W!uC$S!sW&Y!#S>+!sj'ZeQ4Z!#S>~!$$~4!}E&5O2!$$e2!sJ/yf8!sC-4!s2,!$%&4!s+%{f6!sW-!$%51!sc,!#TsC!#~#b8Q3IO!}_$[!$$1G4[Q3<Q!$#y,!#VC~!#VCHNQ3C!#5P0B!#|5,;!#5P$Q3@!#5#'!#V^~!#V^Sf!#V^{4YQ2[Q4X!#V^?4S!#V^O!~i%\!#V^p!#821`!#r@%!#sC$`!s+$]!s+$^!s+$!#8-&4\eQ13Q4R!#4/$3^Q4!#3X$!#7S&2OQ13f!$8{%4]Q2DO!$+f$!sF$1Q12f0Q1?O!#A{$7!s_'?!sE+!sk,7!s^$f0!sg+!s\?3e!sF/4JQ2OQ4]Q1?O2g01VjQ4]O1O6Q2Dp,4SZ16O6!u?$Q!t&$g01WK!#:%'Q1=!#9]&!#7i@!#?=$!#?72!#3P$!#>{+D!{O;Q3Xf!#<,$!#<f5!wI;O4O6O3O6!#<H,Q!#<H%!#WJ$212P!yP':O2!#wA$QQ16Q48!vi'!#X0$48!#X0%!#[u44!#gO+!#XK/i2a2H!#Sq$a!#Ec$!#W8,12!s/&!sR%!s+$V!sL7124!sL$!zL+O!sX%!#WH$1!#X0:OQ1!$Ub,!#Sx-!$YR1x!$\@9!$P_2Q1xO!v;$3_!#wW+O4Q!$\F7|!$\$;|Q!$[$7|Q1XO4Q!$Z8-O4O3!$P6%u!#3p$eQ1k!s3,O!#YK1B!s2$[Q1aO3O4g01Wl!sD-!s>$5O6!v27g01XH!t=%!t''i2b2P!~n%b!vn$6o").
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
