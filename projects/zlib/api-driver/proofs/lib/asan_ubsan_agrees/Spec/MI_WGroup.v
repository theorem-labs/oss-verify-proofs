(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree MI_WFree2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MI_WGroup () := KReplay.lz_vm "##VsC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4Spec6Malloc4aptrI!t672eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3add!uS29Datatypes3snd!tF>N00!upiUNIT!tp=mul!t5h:get_stride!svcI_Inv2MRK!w[?2!sD=8positive!sKI3!t6@1!uDh7g_align!ssh5ig_ok!|C85proj1I!t4inv_G!|%/!t6-3and00!t6mS!ssj6!ss$H00!v<=2!u+mL!uyoM!ssoA!ssoR!#5X=2l!~Mb7MI_Geom9!#3B$_geC:!sv_9MI_WGroup2NL7g_hosts!u5<7div_modK!#8h:1!#68<div!sC=subC4!sC&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1K!#9Q:4list01I!sw5:ZM!s1';!u&%!w$$!~E4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKi!#<B-!u@3uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!#7y%False!#8>96!#Dq$!sB83not!}u<=mod_pos_bound!#5S=!siBneg!si25!uM$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4Z74True!#@;]3Lib9LiaTuning9zify_done!#3iA2K!#3iL2!{MD5Psatz06!sOK5!sOK3!};>3Pol!}9F!sp&4!#D[?3!smK2!vv<3nat!sEC1!w<N1!#7_?3!sD@2!#5aE8!ty<6option!sl8!#5X1!#HvG!#6HE3!sIE5!#6kH3!uqF5!sJF3!#Mshm_last_idx!#5{'!#3w%4Zdiv:!#?4$mult!#K$hgbas!#Bgn8bg_!sz%!#I\gsstart!#4J<prod01!#T$<fst".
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
  ltac2:(KReplay.run1z (kr_t_MI_WGroup ()) [] "##isp%1p%2p%3p'2g0000g000NS10p,2bgQ10g001XS11g0022S12g002PS13g0030S14Q14g003MS15g003jS16Q12f0O3g004HS17O2g005RS18g005og007?p,2stp,1gO2S19O1S1:p,3idxO2S1;!sX$8GS1<g008eS1=Q!s%'g009JS1>O1O1S1?O1!s/%@!sY$9oS1AO3i201apB0120g00:Mp,1X!t?&2LSp,1g!uS$p,3aigg00;Z!sH1g00<eg00=@!s>1O3S1Bg00>MS1Cg00>h!sF/BL!ui$@5!s7-2O2S1Dg00ACS1Eg00A^!su-2S1FQ1CQ1BQ1DO2S1GQ!sK$Bk!tF5H!sO$FQ1GO2S1I!sO%D8S1J!sN$O1!sF$HQ1IO2S1K!sF%EE!so-1LO3!sK$!sX,KO2p,3INVO3!s$'S1L!v?2p,2HgO8O7Q!uk$FRS1MQ1AQ15Q!xY$!sQ$O3S1NO2S1OQ11Q12Q13Q1NQ17O2S1PQ1AO3S1QO2!tO$OQ1Q!sM-4!s%$!sS'RQ1;O2Q1@O2!s]&Sf0!sZ%g00Fn!v91Q1L!ty&1gg00H>!tu$Q1MQ17Q1:O2S1T!t9-:!t3&U!t%&V!t`&TQ1VQ!t7%TQ1Vg00IQS1W!td$@g00J2S1XQ!{c$JLS1Yg00JiS1Z!u{-1pO3S1[Q1RO2S1\!t7&]O2!tM%p,1qQ1]O3S1^eS1_Q1^g00KFS1`!ur,a!u^$!v|%!s7$b!s4'PO2pB1000!s+%S1cg00L7S1dQ!t:+e!sS'\O2Q!sa,]!sa3fQ1`p,4size!w,$S1g!sR%!s;&O2!sa'!sC$h!s4'3!s[1iO2S1j!t%1kQ1`!w+,l!s`'!wN$m!tb-U!tb3ng00LhS1og00MHS1pO1g00N4S1qQ!s3'TS1rQ12!s3$O2S1s!s3+Pg00P4S1t!s8'P_S1ug00Q>S1vQ1vg00Q^S1wg00R>S1xQ!sQ&Q1uQ!sG$Q!sB%bS1y!xU%SMS1z!yM$!uc${g00T0S1|Q!s<&AO2S1}O4g00TWS1~O7O6S20g00U7!t+,wO2S21g00UYf0f2Q1Xg00VKS22g00VkS23!y6%!s6$WKf0f2O2Q23O3dg00X7!t9%f1O3O4S24i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!{_'@!{T%25g00XV!w9&26f0i247__arith!sX$4S27i257__sat17!s:$5i26!s7&8!s7$6i27!s7&9!s7$7i28!s7%20!s7$8i295heq_q!s5$9O!tX+N!~I$8!ta$Y!|l%O2S28O2S29!#3:&!s9$:O2O3S2;Q1W!yg$@Q!|B$Q1aQ1cQ1eQ1fQ1gQ!z0&!s\'<!|O$!zp'2:O2S2=!z$02>Q1lQ1nQ1d!s],?!s]18!z\22@Q2!v'&!ux%!um%!ub':!us&1!s7$:i2;!s7&2!s7$;!u{3:!u{1:!tS&AO2S2B!#4U&!s9$C!u{%Dg00Y3S2EQ12Q2:!sk$!vn-29f0O2O3i2<1zpB012<f1Q1Af7O6!sO2!zv$O3Q!sq&C!sq-!td$2B!sq%!sl/3!sl,!sJ&!sl'1X!s<$YQ1ZQ1[!#7l&!u0$FO2S2G!s3&H!#5[/2HO3S2IeQ2IQ2<Q2>Q1dQ!sR&!wH'GO2!wV-H!wV1!xf&2?Q2@!#3v&!sb$m!sZ-CO2S2J!s]1d!sQ9A!t,3!#8F%O2g00YOQ25O1S2KQ2;!sG%g00YhS2L!sL-ZOS2!#61+2NQ1CQ2=Q2M!wu$@O2!t1'g00ZkS2O!sb'Q2M!}V&2S2P!s]$!s7$2:!v'%2:!w3%!se,[RS2Q!se,5!wb&28!~C$!sM+\8S2R!sM6:Q1N!sM/^S2Sg00]:S2T!x,,UeQ2U!}1+O2Q2KQ2D!v>&2L!s=,!u`%J!u`$C!u`0Q2O!sM,!uP/C!uP&C!uP0Q2Q!sU,!t|+A!uK-Q2R!sH6CQ1:!sH,SQ2T!|M,VeQ2VQ1W!yt+2K!s]'G!}:,!z]%3!sK'S2W!{h%!ub'!sc+N!#?@&AQ2W!x%%2W!uj4!sU+!uj/W!uj&W!uj4!sU+!uH+H!uj2!sH5WQ2G!uj2!u3+XeQ2XQ1W!#=B-!un+!s;+!#4-+!#=j/2YO2Q1i!uv0!so1!uz%j!uN$i!ur3!sQ1!uv-1i!~9&i!uv3!sY1!uX+Y!uz1!sL91i!#@?&!v&0!uH1ZeQ2Zp-0!sW$!s%3g00^KS2[Q1pg00^kS2\g00_WS2]!sD%`@S2^!s1&i!s-%aRS2_!se$<Q1>O1O2O2S2`Q!sY'b3S2a!u;$_!s7&\!sN&S2bg00c:S2c!s@%ccS2dQ!s%'g00dBS2e!#LA%2fO1S2gO2S2hO3Q!sZ$Q2eO2S2iO3O3Q!tg$!s>'dQ!s_$2!tU%Q!tP&b!sE-g!ty$3!sA4fO2!#Ip%2jO3g00daS2kO2Q!v5$Q2\!sy'!t=%!u_&Q2hQ!tV'!sw+j!s6%kO2Q1oQ1pO1!s7$!#CI+eMS2l!sT$!s+-!#C[%f4g00ekS2mQ12f7O2O4f!sC+O4f1!s[0!sL%6O2f5!sJ-3!s2,O4Q!#DO+fIS2n!#Cz6Q!s=;0g00fmS2oQ1vO1Q!#D`8Q!#D[&gOS2p!s1%h2S2qQ1=!xb%!xd$rQ1|g00hWS2s!sK%i:S2t!ur${Q!s_$!sW+2S2uO3!s;-=Q2q!sr'!sE$vO3O4Q1~O7O8Q!tn'!u=:!u,?!t2'?O2S2wQ1|Q!tl$Q!tg3>O2S2xO3Q1}!tH+!tFavQ1|Q1}!srg1{g00i]S2y!t}&2qQ1?!{P$!t+Hg00jD!tEV}Q!t@0!x$&z!tC&g00jh!se7f9O6!tb-!vEA!wN$!wZ&!s+%x!#KC&!#4$'3!sM'uQ2z!|{%{O3!x;-!s+%w!s=%!sR&r!sR&!y]+!s$'Q21Q24!#J{$!#Jo$!#Jf$i2=4__x1pB012=i2>4__x2!s4$>i2?4__x!#D`$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__p!t0%D!#7U:Q2!#E`%f5!#:a'f2O!#34$!#8R&!sG%4!sG,1O2!#F/'!sB$!#A`$Q1MQ1@f8O2!#=m'f6O2f;!#F'&!se$4Q14f5!w8,Q18f6!t>$!#WI&!sH$8!s3&8f9!sC%!t]'!s+>12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q1M!#^`$g00kLQ19!#8=$C!#;5':Q1N!sH%Q2AQ28fBfQfTp,3SZ0p,4HidxO=!#OM$!uW2Q28!uX0Q2A!#_s&O2S2{!#<9%|!sQ$FQ1;O2S2}O3S2~ei2E3H!y?&Ei2F3H!yR&Fi2G3H!#Ox%Gi2H3H!#P>%Hi2I3H!#P\%Ii2J3H!#Pz%Ji2K3H1!#Mv$Ki2L3H1!#N1$Li2M3H1!z[%Mi2N3H13!s3$Ni2O3H1!tP%Oi2P3H1!tP%Pi2Q3H1!tP%Qi2R2H!tO%Ri2S2H!tN%Si2T2H!tM%Ti2U2H!tL%Ui2V2H!tK%Vi2W2H!tJ%Wi2X2H!tI%Xi2Y2H!tH%Yi2Z2H!tG%Zi2[2H!tF%[i2\1H!s1$\!s+$!#PQ5!s+$:!s+$!#P;%Q2~!#Nb&|!wp$!wv%3f0!z#&A!#Nb&g00l\Q!wj&Q2}f0O!t&%\i2]2D!tk%]i2^2D!tk%^Q1Se!s<%!s6%i2_2SM!st$_i2`2_H!s2$`f1f0O2n20010!s#$12!s/&!t-'a1A!sQ$a!sWIg00m<!zw$g00nG!#Pe+3g00o[Q19!#g%'3!u^-e!sM+!#_T'g010g!s1+1G!#bg/Q30O4O3!sg9[!s=-o").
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
