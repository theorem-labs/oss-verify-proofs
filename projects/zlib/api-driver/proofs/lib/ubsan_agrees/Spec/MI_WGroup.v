(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree MI_WFree2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_MI_WGroup () := KReplay.lz_vm "##oqC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc4aptrI!t172eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3add!uN29Datatypes3snd!tF>N00!ukdUNIT!tk=mul!t0c:get_stride!sq^I_Inv2MRK!wL?2!sD=8positive!sKI3!t6@1!u?c7g_align!snc5ig_ok!{}85proj1I!t/dnv_G!{c/!t1-3and00!t1hS!sne6!sn$H00!v,=2!tzhL!ujjM!snjA!snjR!#4t=2l!}s]7MI_Geom9!~c%_geC:!sqZ9MI_WGroup2NL7g_hosts!u'<7div_modK!#7z:1!#5O<div!sC=subC4!sC&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1K!#8c:4list01I!sw5:ZM!s1';!u&%!v{$!}u4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKi!#;T-!u@3uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!#7[%False!#7x96!#C~$!sB83not!}u<=mod_pos_bound!#5I=!siBneg!si25!uM$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4Z74True!#?\X3Lib9LiaTuning9zify_done!#3dA2K!#3dL2!{HD5Psatz06!sOK5!sOK3!}6>3Pol!}4F!sp&4!#Cw?3!smK2!vv<3nat!sEC1!w<N1!#7Z?3!sD@2!#5\E8!ty<6option!sl8!#5S1!#H:G!#6CE3!sIE5!#6fH3!uqF5!sJF3!#M,cm_last_idx!#5q'!#3m%4Zdiv:!#?&$mult!#JDcgbas!#BSi8bg_!su%!#H}bsstart!#46<prod01!#Ry<fst!#Dvip_mod16!t9=app!sC,5Lists7ListDef3mapI!u:A!#TRdaad!#:F<6shiftr!sF<4lan!sdCl!#Fj<lo!#YO\!w,,5zlis!#<><6to_nat!{o+!w&%4List2In!#=y8iff!#ZK8or!#>p-7Classes9MorphismsBsubrelation_proper!sU?:respectful!sM-Program6Basics4impl!sk5>!sk+_PropIiff_!s&+mpl_m!sF&!t#=flip!tl?F!uC/!tx8!sY4@!sY1f!sS@5flip2!sH?!uL$flip!uI%!t'-!u-@reflexive!wI&_proxy!t7@!sY,!sc0!s\7?R!tR'!s6%=iff_R!s\'!y~7:in_app_iff!#?;B2!sGC!#>mK7!#>/M!#;JE4!#;JH5!#:Zcsize_class!#7%h5res16!~}<9add_assoc!#6i;3nat!#]=92ex!#ev>of_nat!#5:e8in_!#5=$!wL5;Zify!zJ&7rew_iff!#6r<max!sjB9and!#3D$!sOB6eq!t:$!sLA5mkrel!#6f78iff!#3+%!t7Amkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!xE%_!#9O$_eq!w4<8max_spec!sH<7mul_0_r!sGAmod!#3^67map_app!#@:inl_list".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition TF (st : mstate) : Prop :=
  forall rid sh o v t, s_shadow st !! rid = Some sh -> r_cells sh !! o = Some (v, t) -> t = s_tick st -> 12 <= o mod 16.

(* [comment removed for export] *)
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

(* [comment removed for export] *)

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

(* [comment removed for export] *)

(* [comment removed for export] *)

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
(* [comment removed for export] *)
Lemma TKS_wr8 st q v T : (s_tick st <= T)%N -> TKS st T -> TKS (wr8 q v st) T.
Proof. intros LE TK. exact (wr8_tks st q v T LE TK). Qed.

(* [comment removed for export] *)
Lemma sh_ticks_of st rid : TKS st (s_tick st) -> sh_ticks (get_shadow st rid) (s_tick st).
Proof.
  intros TK. unfold get_shadow. destruct (s_shadow st !! rid) as [sh|] eqn:E; cbn.
  - destruct (TK _ _ E) as (_ & A & B). split; [exact A| exact B].
  - split; [intros u hl ch H; rewrite lookup_empty in H; discriminate| intros pg t H; rewrite lookup_empty in H; discriminate].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma wrs_read_last l1 q v l2 st :
  ~ In q (map fst l2) -> TKS st (s_tick st) ->
  cell_read (get_shadow (wrs (l1 ++ (q, v) :: l2) st) (fst q)) (snd q) = Known (Z.land v 255).
Proof.
  intros Hn TK. rewrite wrs_app. cbn. rewrite wrs_read_other by exact Hn.
  destruct (wrs_ctrl l1 st) as [C T].
  apply cell_read_wr8_same. apply sh_ticks_of. rewrite T. apply wrs_TKS; [lia| exact TK].
Qed.
End WRS.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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
  ltac2:(KReplay.run1z (kr_t_MI_WGroup ()) [] "##isp%1p%2p%3p'2g0000g000NS10p,2bgQ10g001SS11g001mS12g002KS13g002kS14Q14g003HS15g003eS16Q12f0O3g004CS17O2g005HS18g005eg0070p,2stp,1gO2S19O1S1:p,3idxO2S1;!sX$83S1<g008QS1=Q!s%'g0096S1>O1O1S1?O1!s/%@!sY$9[S1AO3i201apB0120g00:9p,1X!t?&2LSp,1g!uS$p,3aigg00;A!sH1g00<Gg00<b!s>1O3S1Bg00=jS1Cg00>E!sF/BL!ui$?M!s7-2O2S1Dg00@VS1Eg00A1!su-2S1FQ1CQ1BQ1DO2S1GQ!sK$B9!tF5H!sO$FQ1GO2S1I!sO%CAS1J!sN$O1!sF$HQ1IO2S1K!sF%DI!so-1LO3!sK$!sX,KO2p,3INVO3!s$'S1L!v?2p,2HgO8O7Q!uk$EQS1MQ1AQ15Q!xY$!sQ$O3S1NO2S1OQ11Q12Q13Q1NQ17O2S1PQ1AO3S1QO2!tO$OQ1Q!sM-4!s%$!sS'RQ1;O2Q1@O2!s]&Sf0!sZ%g00Em!v91Q1L!ty&1gg00G!tu%Q1MQ17Q1:O2S1T!t9-:!t3&U!t%&V!t`&TQ1VQ!t7%TQ1Vg00HFS1W!td$@g00HgS1XQ!{c$IAS1Yg00I^S1Z!u{-1pO3S1[Q1RO2S1\!t7&]O2!tM%p,1qQ1]O3S1^eS1_Q1^g00J;S1`!ur,a!u^$!v|%!s7$b!s4'PO2pB1000!s+%S1cg00JlS1dQ!t:+e!sS'\O2Q!sa,]!sa3fQ1`!v%,g!sN'!vK$h!s_-U!s_3iQ1`p,4size!wf$S1j!sR%!s;&O2!sa'!sC$k!s4'3!s[1lO2S1m!t%1ng00K]S1og00L=S1pO1g00LiS1qQ!s3&MIS1rQ12!s3%gS1s!s3'NEg00NiS1t!s8'OTS1ug00P3S1vQ1vg00PSS1wg00Q3S1xQ!sQ&Q1uQ!sG$Q!sB%WS1y!xU%RBS1z!yM$!u&${g00ReS1|Q!s<&AO2S1}O4g00SLS1~O7O6S20g00Sl!t+,wO2S21g00TNf0f2Q1Xg00U@S22g00U`S23!y6%!s6$V@f0f2O2Q23O3dg00Vl!t9%f1O3O4S24i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!{_'@!{T%25g00WK!w9&26f0i247__arith!sX$4S27i257__sat17!s:$5i26!s7&8!s7$6i27!s7&9!s7$7i28!s7%20!s7$8i295heq_q!s5$9O!tX+N!~I$8!ta$Y!|l%O2S28O2S29!#3:&!s9$:O2O3S2;Q1W!zj$@Q!|B$Q1aQ1cQ1eQ1fQ1gQ1iQ1jQ1nQ!|U&!sb$<!|U$!z='2:O2S2=!z-02>Q1d!sW,?!sW18!{_22@Q2!v'&!ux%!um%!ub':!us&1!s7$:i2;!s7&2!s7$;!u{3:!u{1:!tS&AO2S2B!#4U&!s9$C!u{%Dg00WhS2EQ12Q2:!sk$!vn-29f0O2O3i2<1zpB012<f1Q1Af7O6!sO2!zv$O3Q!sq&C!sq-!td$2B!sq%!sl/3!sl,!sJ&!sl'1X!s<$YQ1ZQ1[!#7l&!u0$FO2S2G!s3&H!#5[/2HO3S2IeQ2IQ2<Q!wQ%!sR&!wH'GO2!wV-H!wV1!x`&2?Q2@!#4y&!sb$h!sZ-CO2S2J!s]1d!sQ9A!t,3!#8F%O2g00XDQ25O1S2KQ2;!sG%g00X]S2L!sL-YDS2!#5P+2NQ1CQ2=Q2M!wu$@O2!t1'g00Y`S2O!sb'Q2M!}V&2S2P!s]$!s7$2:!v'%2:!w3%!se,ZGS2Q!se,5!wb&28!~C$!sM,mS2R!sM6:Q1N!sM-[SS2Sg00[oS2T!x,,UeQ2U!}1+O2Q2KQ2D!v>&2L!s=,!u`%J!u`$C!u`0Q2O!sM,!uP/C!uP&C!uP0Q2Q!sU,!t|+A!uK-Q2R!sH6CQ1:!sH,SQ2T!|M,VeQ2VQ1W!yt+2K!s]'G!}:,!z]%3!sK'S2W!{h%!ub'!sc+N!#?@&AQ2W!x%%2W!uj4!sU+!uj/W!uj&W!uj4!sU+!uH+H!uj2!sH5WQ2G!uj2!u3+XeQ2XQ1W!#<a-!un+!s;+!#4-+!#=1/2YO2Q1l!uv0!so1!uz%m!uN$l!ur3!sQ1!uv-1l!~9&l!uv3!sY1!uX+Y!uz1!sL91l!#?^&!v&0!uH1ZeQ2Zp-0!sW$!s%3g00];S2[Q1pg00][S2\g00^GS2]!sD%_0S2^!s1&Y!s-%`BS2_!se$<Q1>O1O2O2S2`Q!sY'`cS2a!u;$_!s7%aL!sN&S2bg00ajS2c!s@%bSS2dQ!s%'g00c2S2e!#LA%2fO1S2gO2S2hO3Q!sZ$Q2eO2S2iO3O3Q!tg$!s>'dQ!s_$2!tU%Q!tP&b!sE-g!ty$3!sA4fO2!#Ip%2jO3g00cQS2kO2Q!v5$Q2\!sy'!t=%!u_&Q2hQ!tV'!sw+j!s6%kO2Q1oQ1pO1!s7$!#CI+d=S2l!sT$!s+-!#C[%f4g00d[S2mQ12f7O2O4f!sC+O4f1!s[0!sL%6O2f5!sJ-3!s2,O4Q!#DO+e9S2n!#Cz6Q!s=;0g00e]S2oQ1vO1Q!#D`8Q!#D[&f?S2p!s1&bS2qQ1=!xb%!xd$rQ1|g00gGS2s!sK%gjS2t!ur${Q!s_$!sW+2S2uO3!s;-=Q2q!sr'!sE$vO3O4Q1~O7O8Q!tn'!u=:!u,?!t2'?O2S2wQ1|Q!tl$Q!tg3>O2S2xO3Q1}!tH+!tFavQ1|Q1}!srg1{g00hMS2y!t}&2qQ1?!{P$!t+Hg00i4!tEV}Q!t@0!x$&z!tC&g00iX!se7f9O6!tb-!vEA!wN$!wZ&!s+%x!#KC&!#4$'3!sM'uQ2z!|{%{O3!x;-!s+%w!s=%!sR&r!sR&!y]+!s$'Q21Q24!#J{$!#Jo$!#Jf$i2=4__x1pB012=i2>4__x2!s4$>i2?4__x!#D`$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__p!t0%D!#7U:Q2!#E`%f5!#:a'f2O!#34$!#8R&!sG%4!sG,1O2!#F/'!sB$!#A`$Q1MQ1@f8O2!#=m'f6O2f;!#F'&!se$4Q14f5!w8,Q18f6!t>$!#WI&!sH$8!s3&8f9!sC%!t]'!s+>12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q1M!#^`$g00j<Q19!#8=$C!#;5':Q1N!sH%Q2AQ28fBfQfTp,3SZ0p,4HidxO=!#OM$!uW2Q28!uX0Q2A!#_s&O2S2{!#<9%|!sQ$FQ1;O2S2}O3S2~ei2E3H!y?&Ei2F3H!yR&Fi2G3H!#Ox%Gi2H3H!#P>%Hi2I3H!#P\%Ii2J3H!#Pz%Ji2K3H1!#Mv$Ki2L3H1!#N1$Li2M3H1!z[%Mi2N3H13!s3$Ni2O3H1!tP%Oi2P3H1!tP%Pi2Q3H1!tP%Qi2R2H!tO%Ri2S2H!tN%Si2T2H!tM%Ti2U2H!tL%Ui2V2H!tK%Vi2W2H!tJ%Wi2X2H!tI%Xi2Y2H!tH%Yi2Z2H!tG%Zi2[2H!tF%[i2\1H!s1$\!s+$!#PQ5!s+$:!s+$!#P;%Q2~!#Nb&|!wp$!wv%3f0!z#&A!#Nb&g00kGQ!wj&Q2}f0O!t&%\i2]2D!tk%]i2^2D!tk%^Q1Se!s<%!s6%i2_2SM!st$_i2`2_H!s2$`f1f0O2n20010!s#$12!s/&!t-'a1A!sQ$a!sWIg00kg!zw$g00lm!#Pe+3g00n<Q19!#g%'3!u^-e!sM+!#_T'g00oC!s1,c!#bg/Q30O4O3!sg9[!s=-o").
Qed.

Lemma res16 a d : a mod 16 = 0 -> (a + d) mod 16 = d mod 16.
Proof. intros H. rewrite Z.add_mod, H, Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.

Lemma nl_residues r : In r (map fst nl_list) -> 12 <= snd r mod 16.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WGroup ()) [] "#%=|p%1p%2p%3p%4p%5p'2g000NS10g010@g001SS11g001mS12g002KS13g003HS14g003eS15Q12p,1pO3S16g0083S17g008QS18Q!s%'g0096S19O1O1S1:O1S1;O1S1<O1S1=O2S1>g009[S1?O3g0000S1@g00LiS1AQ10O1g011NS1BQ!tm$1kS1Cg012GQ10Q12O2S1D!sA$0ocS1E!s<,Fg00];S1GQ1Dg00oCS1H!sD%g012gS1Ip,1pg00aLS1J!t|$!tt&KO2S1Lp,1qO4Q!sf$Q!sa'Q1IQ1LQ17!sS%2g013lp,1q!s9$;O1O2S1M!s]7p,1pQ1Jg00fbS1N!t;+OO2S1Pp,3idx!s^6Pg002kS1Qg014L!sM%!t:$N!s%-!sq&RO1S1SO1!tT%Tg014jQ1?!sU'!uW,UO1O!vB$V!t@915JQ1T!s^$8!s%4!t>,WO1S1X!t>$1!tD'YO4g00K]S1ZQ1DO1S1[O3!s$'S1\O4S1]Q1C!tB$0Q1Fg015gS1^p,1pp,4sizeQ1?g0170S1_Q1Qp,3cnt!w9,S1`O1S1aO4S1bO4S1cO3S1dQ!yE,7PS1eQ10f2f0!yk$EQS1f!sh$XO1S1gQ13Q14Q!{%$f3O3Q1=!v-%hpB1000i201lpB0120g017gS1iQ!sx%1Q1dO3g018@S1j!s;,]O3!s3,!t_$kO2S1l!y8$8Zp-0!s%%i211BpB1121i221A!s1$2g019IS1m!sM+!tU%Q1iQ!s;'!s2$iO4S1nO4g01:0S1og01:NQ!s^1121!s^2g01;I!sI+Q1oO4S1pO4S1q!ws$SLS1rg01;gS1s!sq7ig01<Z!ss%O2S1tQ1nQ1qQ!sT'!sK%Q1t!s+$pg01=G!s=%!tA+f0f1O2i231y!vv$3i241x!s1$4g01=iO4O8O8!vb&2!w+$Q!w#+2!w#/2!w#&uO2f0Q1fQ!x>22!x>-vQ1vg01>_!v$+?R!s1+@HO3Q1vO4O=i255lemma!t`$5g01A8!z]$]Q1cf1O4!tZ$jQ11!s<$H!t9%Q1EQ!#5]/wQ1QQ16Q!#3H$xO4S1yf1!u@&!sa2!sR%x!{>/zO4S1{!sWA6Q!#38$|O4S1}f1O3S1~!sU$!s+&g00WKS20O2!s$'Q1kO2!u71y!vD%!s6+{!s62}f2O3S21Q1jQ!s++!sz1uQ1hf0!sz03!sz2!s61}f3O3S2!tX$!s++!sz1!sr-4!sr2!s61}f4O3S2!s9$!s++!sr,!y+65!y++f0!t4,5!~}$WhS24!s8%!s+$!sc40!sc+i261r!y;$6S25Q1@!wa$3Q1K!sG$S26!s7$fQ1gf0O2i271z!sU$7S27g00HgS28Q12g00IAS29g00I^S2:!xG$Q!t@+p,2bgO3S2;g004CS2<O2O2S2=Q2<O2S2>O2!u;$2p,1qQ2>O3S2?eS2@Q2?g00JlQ!sQ+A!t\$?Q2=!v6&?!s?$!s1'>O2!#3s$!s+%S2Bg00J;S2C!#73'!uN$D!sW%!s;&!sf+!sC%E!s4'3!s[1FO2S2G!t-1HQ2C!vM'!s]'KO2Q!sk+26O2S2I!s\/!sY$6!s{&J!s\'6!s\/1>O2S2K!t:1Lg00HFS2M!t?'g00XDS2N!v[%Q1=Q1?O3S2OO1S2P!s<'KQ1Qg005HS2QQ1=Q29!xN,RO2!tp$O3!t3%g00X]S2S!t0-YDS2T!v;,Ug00=jS2VQ2IQ2TQ2!u?'W!wA'g00Y`S2X!v5+2T!ti&2S2YQ2V!s7&26!vQ%26!sB$!se-ZGS2Z!se,O!u@&2R!uV$!sM,mS2[!sM66Q1K!sM-[SS2\g00[oS2]!uq,^eQ2^Q2M!yr,_Q!vi+2<!vi&`O1!s9'=Q1QQ2QQ2<!y~$Q13!sa,a!va,S2bQ2S!sA,c!ue$!ze&2V!y,'a!v7%2a!s?$!us'S2dQ2X!sc,e!sJ$!t[$2!vX&2<!sc%1fQ2a!vt&f!sf,gQ2Z!sf,hQ2`!u6'>!v\-S2iQ2[!sN,j!sN-aQ2=!sN,kQ2\Q2]!sQ,leS2mQ2lQ2M!{+,nQ!z-,6!vF&!z%&!sI'oO2!{=$!t%,pQ2S!sF,qQ2U!uY$K!vO$>!s=$!uN,rQ2X!sS,sQ!y`/1>!}3&>!y`0S2tQ2Z!s[,u!y:-o!v'0vQ2[!sN,w!sN,1>Q16!sN,x!v'&!sQ+yeS2zQ2yQ2M!#320{!v/+!s>+!v3,!sQ1|O2Q2F!v7/}Q2S!sJ1~!v;'G!xq$F!v;130Q2X!sW031!v?02F!yG&F!v?132Q2Z!s_13!vC-|!vC/34Q2[!sR15!sR-F!#6J&!sV+6!vK%!sY17eS38Q37!#B%&2!s%CGg00L=S39g00][S3:g00^GS3;!#9m$_0S3<!s1%ajS3=!s1%bSS3>Q!s%$g00c2S3?O1O1S3@O1S3AO2S3BQ!sS$Q3@O2S3CO3Q!sy'`cS3D!#Mn$AW!tR$Ug01B!#;-%`BS3E!s<$!#@x&Q19Q!s9&J!#A3&3FO4O3!t1'>!s%-AO1S3GO1S3HO1S3IO1O2!tK'!sV'GO2!s7'!uR%1BY!t-$=O2Q3B!sU,C!t0-?!tG%J!#Kf+g00cQS3KO2S3LQ1GQ39g01CBS3M!t>1IO2S3NQ!ul$Q3F!s='HO2O3O3Q!sU,NQ3JO3Q3:!s7'J!sR'?!u<%K!#@@$S3O!t>%Q!s/,L!s8F!sA5!sJG!sA/ZQ39O1O3O3S3P!v%,!s$3S3QQ1A!sR$g00d=S3R!u=$!s+3g00d[S3SQ12f;O2f5g00MIS3TQ12O1O4f2Q!sC%7O2S3UO4f;!se'!sI%f4!sG&9O2S3VO4O4f1!t61!sE$6O2f3!s2&8O2S3W!sr6;!sG&:O2S3XO4O4O4S3Yg00MgS3Z!sK$g00e9S3[g00NiS3\!s;'OTS3]g00P3S3^Q3^g00PSS3_Q3[Q!sL&Q3]Q!sB$Q3_g00Q3S3`!sB;WS3a!v>%f?S3bQ!|5$O2S3cg00ReS3dg00RBS3e!sA$?O2S3fO4Q1rO7S3gg00e]S3hQ3^O1Q!t59Q!t0$Q!t'&<O2S3iQ3dg01CnS3j!sB-NQ1W!#We$0gGS3k!sA-8Q1R!}[$3c!xf%l!tS&O8S3mQ!tP+!u{8!s=<gQ!u1OXO2S3nQ3dQ!uy+O8S3o!tL[!tA@cg01DQS3p!t;,S3q!t9'g00i4S3r!t#WQ3pQ3i!sz&g00iXS3s!sX7f=O6S3t!u\%u!u\xf!t[$c!uW+v!t4,!uRWfg00hMS3w!uW,!sXBi!tO0!ua%x!uaYg00NES3y!z%:O6!z'Jl!yx$k!}L%gjS3z!w~'nO3Q3iO3!z;-{!w]~!~Q%=O2S3|!wh+}!whbQ3w!|^'9O2S3~!t$'40Q!zE:>O6!uc$41!uc[y!txV|!~G16S42!x/J!vV%KO2S43!x:+Q!x5&|!ut'SO2S44O3Q3~O3S45!xC+!u[D!tK@k!yC'!t=%!#6W':O1S46O2S47!s<';O2S48!#>Y$!w[+:O2S49!|K+!tY_!u~%!#\7'4:Q3wQ47!t&h|!sr$8!srg49!wk$!|t+!u~%WO2!|w+!xfPgO2S4;!vp$!{B'O8!s$%S4<!s1'!s$%g00Sl!sy,_O2S4=g00TNf0f2Q28g00U@S4>g00U`S4?!#YW$!s6$V@f0f2O2Q4?O3dg00Vl!tN$?f1O3O4S4@i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@i2A4__x7!s4$Ai2B4__x8!s4$Bi2C4__x9!s4$Ci2D5__x10!s5$Di2E!s5$!t\%Ei2F4__p!s4%Fi2G4__p!tj%G!#KIK1Q12f2!#Ug$4A!s6&;Q2:f8Q1Qf9f3O2!#N},4B!sI&3!sY$!s3&8!#Mb-4CQ2Tf4!#U,,f5f=O2f!#]V'S4D!#V6$f5!#V5,f>O2Q2Tf>f6!#O+,4E!t2&6!t?%2!#k7'!#NY$:f<Q1Qf=f7!#b+$QQ2Qf7f;O2f?!u-/F!#Ps%!t9%!~R$GfB!t5,HQ2O!t'+S4I!#S&&K!#R:'f@O!#G1$4J!s}'!st$Qf9Q2Qf<f;O2O2f8!#T]%!~A%f!#^y&=!s0%!v}'Qf<f=O2O3!sC$gf;!#`j0!s+/S4K!sA;!s+812;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#o5$!#oF$C!s+$D!s+$E!s+$F!s+$Gf0Q2WQ2fQ2aQ2RQ2;Q16Q2>!#rE$!#RZ%g01E8S4Lp,1jO1Q2<g005eg0070p,2stp,1gO2O1S4MQ26f>f?f@fAfBfGfHp,3FITp,3CNTp,3SZ0p,3STROHi2H7__arith!}?$H!vF%!#bP$4Nei2I3H22!sB$Ii2J3H21!s3$Ji2K3H20!s3$Ki2L3H19!s3$Li2M3H18!s3$Mi2N3H17!s3$Ni2O3H16!s3$Oi2P3H15!s3$Pi2Q3H14!s3$Qi2R3H13!s3$Ri2S3H1!tP%Si2T3H1!tP%Ti2U3H1!tP%Ui2V2H!tO%Vi2W2H!tN%Wi2X2H!tM%Xi2Y2H!tL%Yi2Z2H!tK%Zi2[2H!tJ%[i2\2H!tI%\i2]2H!tH%]i2^2H!tG%^i2_2H!tF%_i2`1H!s1$`i2a7__sat!ue&ai2b!s7&!t[%bi2c!s7&!tx%ci2d!s7%!vg&di2e5heq_q!s5$eQ4NeQ13Q1xQ1=O2g01FCS4O!#p_$f5O3O6!ww&!#kb,Q1yO3S4P!#Z~%ef6f0O!#5j$`f0O1!#m[/5!#m[15O3S4QQ1jQ!s++!#m[-!s`-6!s`26O3S4R!sZ$!s+'!s`'!tr5f7!#tA+4S!#n>+{!s?$!#n9%{Q25!s2$2!#rF&QQ1K!#=l-TO2S4U!sG$!t0&f0!#Dd$4VO!#7I$7S4W!#nS+4T!sE&XQ27Q2@Q2?Q2AQ2BQ2DQ2HQ2JQ2LQ2C!sO'!#e@%4T!#jw-4XO2S4Y!~n/Q2M!sY+!#cL'4T!#cL/!tJ+ZO2!sj$!#55'2S!sc,UQ2VQ4YQ2TQ4X!sW&[!#4d&Q2X!sP,!#`&,4X!ty%4X!#`&/Q2Z!sU,!#_L&4Z!#9<,Q2[!sH6XQ4T!sH,\Q2]!u3,\eQ4\Q2_Q2bQ2cQ2dQ2eQ2gQ2hQ2iQ2jQ2kQ!#fZ%nQ2pQ2qQ2rQ2sQ2tQ2uQ2vQ2wQ2xQ!#cy%{Q2}Q2~Q30Q31Q32Q33Q34Q35Q36Q!#`tO!#Z++Q3YQ!#Wp%!#Bs;!#TeD!#SaD!#QMD!#O4D!#MZC!#K?[!#JQKk!xb$3Q4:O3Q3dQ!#J,6!#Dk2Q4=Q4@pB212!#52$!#5#$:!#CF$!#C>$!#C6$!#C-$!#B~$!#Bv$!#Bn$!#Bf$!#B^$!#BU$!#BL$!#BD$!#B<P4BQ4CQ4DQ4EQ4FQ4HQ!#??'4TQ!#?-,!#=y~!#=yC4[!#=y%4Z!#=y8Q!#=t,Q4MQ4X!#=]J!wC$!#=R&!#4M$]e!s;$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$eQ4]eQ13Q4U!#4<$!#;+$4Tf7!#;+$zg01G!#;@%!#8Q'!#;F9{!#9S'ef8!#;C;}f7O3S4^Q1jQ!s++!#:Q+!sN-8O3S4_!sH$!s+'!sN%!#:w59!$&45}f9O3S4`!#:w&}Q!$%_/O!#6Y%a!#:2A!sO&!#9|%1O!#:2/aO2S4b!#:22!sY'!#vX+O!#vX0!tJ'cO2!sj$!#:2-!sc+!#:2$bQ2TQ4a!sW&d!#:2-!sP+!#:2-!#yW%4a!#:23!sU+!#9h'c!#:21!sH5aQ1O!#:21!u3+eeQ4e!#:2~!#:2~!#:2~!#:2~!#:2~!#Wu%OO2!#:/~!#:/~!#:/;1O!#:/~!#:/Pd!#:/&c!#:/Ia!#:/XaO2S4f!#:/~!#:/wfeS4!#8'$|!#3o%h!#:5%1Of9!#9s:}!#LH,ief:!#9v44`!s+&!#9;&!#9a,:O3S4j!sF$j!sF$!#9Y5;!t0-k!#9\-;O3S4l!#9\5!#9Q$4gQ!u8/;!u8$4ief<!tr6l!tL&!tj-<O3Q2!$=c6=!#;:7=!#O0+!tYC=!tY+>!tY220!tA9?!tA-n010!s#%!s_,n20!s<'2110!s3&!sF?1!sFS1!sF_!$HH%3Q1cO3!vB$2!$T<$H2S4mQ1!#`>$!$Hl&!$OB+Q1^f4f3f0f1O4O4O3g01HQS4n!#4$%2V!#_d$f2f0!#`v$0Q1Qf2g01HkS4of3!$Q_$!#^c%0f4Q1If6Q2:Q1!$9M$Qf0f5!sG%7!#l%%p!sX$3O2i2f1k!u;$!$8<+4qQ!tL51!tL01Q4of2!tG23Q1If5!tG24!sG$!t?,!t:'!vM,!v%15f4f1f2!v%%S4r!#6U&r!tb63!tb03Q4of4!tb25Q1If7!tb26!tb:!t:%g01IK!wY$2!ul$5f1n21!xj%1012!xr%0i2g1i!s`$gi2h1n!s1$hi2i1q!s1$ii2j4size!s4$ji2k1p!s1$k!y3+Q!y-%4qpB112g!s+$h!s+$i!s+$j!s+$kf0!$UN,f5Q1a!#k^$6!v15Q1?!v2/Q1?Q4oQ1aO1S4sO2S4t!#3k$u!v=&6!$Yk&!v?0!$F?'!vD+S4v!x'0!tG/!ss+7Q!sL/Q!#[L$!sI19!sI&!u#01!u#%1Q!tl%!sQ&:!ti71!ti5O3Q4kf0!su,!t,$Tf3!su1=!su74!su81@!wh$!sU55!sU+S4w!sX&S4xO2S4y!#Iw/4!#`l$S4z!#Iw'g01JWS4{!v,$GQ2Tf6!to$S4|!v,%!s;'!w|$g01K>S4}Q1?Q1`O2S4~O2S50!wR$51g01K[S52Q4GQ4|!sa1Q12f!#4E$4!ys$}!y&&!s9%S53Q1`O1S54O1S55O2S56O2g01LDS57!sw$GQ28p-0Q4G!v\$!s1%Q4GO3eO3g01LjS58!xn'T!t>/!s4$!$9R$MO!xB$f0O2O!#pw$3!tP'9f6f6Q28!$4P%Q4tQ56g01MmQ1!#BZ4Q!uG1!s18Q!t\'!$<=$1NS!tV+O6Q1Q!tV&4O2i2l1m!s]$!$]R$h!vP$?!s`%!$3X$5:Q4sQ55g01OZS5;!}\&!s%%4o!|_$!tU84m!sm&4of0O1!w9'Q1aQ54Q5;!sA$!sr+_!sa0oQ53g01P?Q1`Q1`!t^'`O2O<O<OBS5<O<O6f2O4Q!xn$Pl!y2+5=Q1jQ!#Ne%!s:%!#Mz&~Q1`!|~'1f!t&$?!sD0?O3!yj%>!s5$2!#Q^5!t~&!$;J$!#Ll+!$9],2O2f1!$9F&O4!#M,+!$#BE!#{o$~!$6X,9!$@K$S5?Q4;!#]W$!$7>%!sX%|Q5?O3!#Jp%!}k$!#|H'!#JQE!uE'!#I1$Q!#8_$1O2S5@Q1gO2!~O&1=Q5@!~s'3pB!#Hw+!#5u'f=O!#ma$H!#EG4i2m3z!#mL%m!s+$Ni2n3Hk!#m+$n!#Eg%!tT+4w!tK2!#3f'!#BQ%!tz'6!#41+5A!#~]$5BQ!#j/-1g!#4&$5C!#V{+!#3}$!#5u$7O2S5DQ2Tf7!#4/$5E!y6%!s;'!#3l&FQ52Q5DQ5E!sA,6O2Q57!s<$D!#3+%5D!#3+'!s=$O3eO3Q!#3#<59f7f7!~]&7!~]'Q!{F&3O4S5GQ5FQ5=Q!zS9C!uY'!#Y,&!vW$!#Y,&5CO2S5H!#M}-!#Yf&M!s_+!#Y3+gQ!#Y3/!vZ'IO2!sp$!#Y3/g!#Y3-5H!uC$C!sW&J!#Y3/g!#Y345C!u#%5C!#Y34g!#Xi15I!#Y32!sH4CQ1g!#Y32!u3'KeQ5K!#Y3~!#Y3X!$H@:OQ!$Gz&!#3c2!s+5Wf5Q!$GM/!s2+:!sO1Xf:!sC-4!s2,!$GP4!s+%Vf6!sW-3!t$7!$GV%:Q3U!$GL$!#[FC!s=:!$CoP8Q46O1O2S5L!#5b+44!#5e&i!$E[%!$7XL!s=:!$CU'Q!$CP\5L!$4S'!$<+8<!$<+$!tr[!$BpbQ3w!tr/!sS?5L!$Bk3!u+[!$@4C40Q!$FX$!#_l~12Q4;!$>@<N!$}1%!$>B%!#`/@!#`'{!#_}N!$64':Q2:f7Q1Qf8!$640!#I~$!$5f,4f;O2f<!#6|+TQ1?f4!#AW+?f<!#J]$<!#S9$!sN'!$4q,4!$58$!#QO&I!#9A4f=O2!se$!$4\07Q2Qf:f9O2O!#Fw$1!$4\+;!s5&=!s0%!uM$9!sV%;!$4\,9O!$4\;!s+D!#bI`!#bC+5J!#bC%5I!#bC$!#b@?5Cf>f@fA!#b<?E!#A~$!#[\%!#=Y$Mei2o3H2!$11$o!s+$!#bI@!#bC~!#bC2!#Ct1p!$1k%!$2n$!$@`$!#C~%!s+$!#Cw&5MeQ13Q5B!#=f$4OQ5A!yP$!#CD&2QQ13f!$g/%5N!$e:%=O!{Z%!y,$0!#>[%0127!s_'?!sE+!sk,7!s^$f0!sg+!s\?4V!sF/5:Q2QQ5N!|I$g01QNQ5NO1O6!$eh$SZ16O6!u?$A!t&$g01Qo!#Er'Q1=!#EN%!#CPA!#J}$!#Jw2!#<U$!#<J'42!#3s:Q4If!#Gv$!#HP5!wI;O4O6O3O6!#I^,A!#H9%!#c/$212`!zG&4zO2!$6l$QQ16Q4x!vi'!#zi%x!#cm%!#cS3Q4y!#zO,!#d0,i2q2H!#_V$q!#QK$!#bu,12!s/&!sR%!s+$f!sL7124!sL$!zL+_!sX%!#c,$1!#cm:_Q1!%0\,!#_]-!%4L1y!%7=9!%'Y2Q1!u]$QQ4P!$7&+O4Q!%7C7}!%6};}Q!%5z7}Q1YO4Q!%52-O4O3!%'0%v!#5-$eQ1l!s3,O!#e01B!s2$\Q1bO3O4g01RP!sD-!s>$5O6!v27g01Rl!t=%!t''i2r2P!#3p$!%$l%o").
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
    (* [comment removed for export] *)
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
  - (* [comment removed for export] *)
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
