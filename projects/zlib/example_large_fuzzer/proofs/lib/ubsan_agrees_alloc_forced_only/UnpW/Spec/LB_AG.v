(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation FinFun.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KInv MI_Tree MI_Inv. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Kit MI_Arith. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_List MI_Geom MI_Ext MI_Pres3 MI_Pres4 MI_WFree2. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Cnt. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_WCreate2 MI_WSlot. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import LB_Tables. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import LB_Inv LB_Sum LB_Bound LB_WNtf LB_XferF LB_QM LB_Cnt.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LB_AG () := KReplay.lz_vm "#$l}I47Corelib4Init5Logic3and00!sA82eq!s@/7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$;m_sizeclassC:!t6rUnpW!t;&I_Inv2MR!uB~c:m_last_idxC56Stdlib6ZArith6BinInt1Z3subK!w4?2!sD=8positive03I!vI|5LB_QM2SG00!t3~!t3%QM00!v'@1!tQ}6LB!y%$AQ!{G~loc4aptr!}029Datatypes6option00I!tQ~4ghdr00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#31=N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!x`~c8s_groupsK!xdC1K!xd~!xd%1C!#8C66eq_ind!y$1insert!s:'8fin_maps:map_!sB1!vm$B!vm$partial_alter!#5L;4land!#5/F1C;!#3z~AG4AGTQ9aq!wi&!xvzI_Kit;aptr!|D4!wL$6Specif7sumbool00!wl83not!#=J8or!#38~oc4meta!td:8!yR%_r!y@4@!|j%!yC&_eq!yF09!yF$fmap!s=0:!s=$empty!sU6o!sU9merge!t+7old!~R6finmap!uD87f_equal!zy=of_NC5!zy+!zq&6PosDef3Pos!{C$!sH6NatDef1N5ldiff!#;-=N02!t/@6pred_N!#;p?3!tO>8succ_pos!sJ>3lorK!z&;1!s@83and!sA:2eq01!y6Cne!#4J;sym!sB89False_ind!{~85!sE$!#?:-!u?22!#3e~!#3e'6aq_old!v8:x01!#Fg~I_Inv5host!#Gv~!#Gv$3blkC4!|G&5Lists4List2In!#K29x!#KL3!#;\+4prod!#Bk~oc4cptr!wD~!wD&bslot!u>~c7s_slot!#?H<!vj%1!#5+;2lt!#<}F2!vJ~!vJ+ize!vJ~c>MMAP_THRESHOLD!t9~c=size_to_!#R,$!wC=e!#P-<mul!#Es~8m_maplen!#U'~;round_up_pg!u`=add!tS~c2IB!#3Q~4UNITC!#QU~_Inv3MIS!}:~!}:%6cnt_of!vLx9LB_Tables2S_!#8I<!#G+%!vm~!vm$4stdgK!tTA!#MH83if!v?~!v?$:std_nested!t8~bles7bighost!t5~!t5$std_len!|4~!|4&nsc!#4~~;slot_start'!y4,!#A#$7ListDef3mapK!#_|~!#_|%!#S$~!#S$+<aq!#?H$_old!#4/~I_Inv8is_vali!t8~!t8&:live!#UR$!#J%~!#J%/MIS!#3y<list01I!#Gk&9micromega:ZM!s1';!#<$$!tr$!#Gf>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!#O&4!u@-uni!t\?4ki!#Q1$!tXK!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE4!sIE1K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#<475proj1!#dFC!#TU~!#TU+;aq_stdg_ol!t|3!w3-andb!#FB<eqb!sa=neg!sa=8eqb_sp!#aQ3!sf,7reflect!#Wv3!#@@2!#Nd~!#Nd$4gcnt!~{F8!|SI5!#>P~B_Cnt;nsc_le_!u-%!#6/?!~W7!#6{:!#3'D5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#8g?3!sD@1!xFI3!y9F5!sJF3!#=2~!#=2/nsc!wpK!#7Z>3P!#JW;8eq_tran!#_t~!#_t$6g_nest!#ZQ~!#ZQ$ig_ok!#5M;3f!tR~!tR+gbase!#5N~!#5N%en!#Ek~!#Ek$6sstar!#ag~c:get_strid!#_R~c:size!#^<%!t5~Bc_avail_meta!#~+$!t=~c5s_ctx!#\;~4optr!vP~!vP2area!wg~!wg$!t7%!sK$shift!#zM~6region!#mR~oc9s_!t5%!#7p};MI_WCreate23agt!t8~!t8-;agt!uR~!uR&!#Wi$:apages_ex!y$~oc4mctx!x~~loc=set_usage_ma!$2o~c5!t4$!t0~c7c!u@%!z-~!z--7agt_ctx!#aN~B_Inv6!z'%!vX~c7s_met!#6L~oc5m_mem!t0~c6m_nex!#C=~!#C=$6x_idle!xg~!xg%7ncarved!#3i~5rkin!$$>~loc6r_kindK!u=~!u=&!#~i<3div!{D~c5r_!#z,~loc4PGSZ!vb~!vb'2!vb=pow!#m3~!$L|&1!#@%~!#@%/G!t8~!t8-9agt!#6_$!$Fi~!$@=$1!#6`~6m_pre!|W~oc>m_set_freeable!t9~!t9'!$WT'!t9~9!t9%!#;G~!$\5%!vZ&!$,k~c9mask_upto!uD~!uD'avai!$2k~c7m!t2~!t2,!w\~!w\%:m!|D+!$?^74Tru!$DE:!sB%!#}+~!#}++:aq_!#@h%!#Ay~!$]o$LR!t2~!t2%3CAP!t3~!t3&n63!t3~!t3%4NCAPK!wZ~!wZ%AQ!z$~!z$/7aq_gcnt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition cnt_tab_f (sc : Z) : bool :=
  (if sc <? 9 then (small_cnt sc 0 <=? 32) && (1 <=? small_cnt sc 0) else true) && (med_cnt (Z.land sc 3) <=? 32) && (1 <=? med_cnt (Z.land sc 3)).
Lemma cnt_tab_ok sc : 0 <= sc < 48 -> (sc < 9 -> 1 <= small_cnt sc 0 <= 32) /\ 1 <= med_cnt (Z.land sc 3) <= 32.
Proof.
  intros Hsc. assert (H : forallb cnt_tab_f classes = true) by (vm_compute; reflexivity).
  pose proof (forallb_classes _ H sc Hsc) as T. unfold cnt_tab_f in T.
  apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. apply Z.leb_le in T2. apply Z.leb_le in T3.
  split; [| lia]. intros H9. replace (sc <? 9) with true in T1 by (symmetry; apply Z.ltb_lt; lia).
  apply andb_prop in T1 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
Qed.

(* [comment removed for export] *)
Lemma cnt0_of_ge128 sc u : 0 <= sc < 48 -> 128 <= u -> cnt0_of sc u = cmax sc.
Proof.
  intros Hsc Hu. destruct (cnt_tab_ok sc Hsc) as [S0 M0]. unfold cnt0_of, cmax, S_.
  destruct (Z.ltb_spec sc 9) as [L9|G9].
  - unfold small_cnt_pick. replace (u <? 4 * small_cnt sc 0) with false by (symmetry; apply Z.ltb_ge; specialize (S0 L9); lia). reflexivity.
  - f_equal. cbn [halve_even]. replace (u <? 4 * med_cnt (Z.land sc 3)) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
Qed.

Lemma adj_small sc size c : adj sc size c = c \/ adj sc size c <= 5.
Proof. unfold adj. repeat (destruct (_ && _); [right; lia|]). left. reflexivity. Qed.

(* [comment removed for export] *)
Definition nest_host_f (sc : Z) : bool :=
  let size := UNIT * size_class sc in
  forallb (fun cnt0 => let cnt1 := bump size cnt0 in
     (PGSZ / 2 <? size * cnt1 + UNIT)
     || (let j := size_to_class (UNIT + cnt1 * size - IB) in (j =? 15) || (j =? 19) || (j =? 23))) (cnt0_list sc).
Lemma nest_host_all : forallb nest_host_f classes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nest_host sc u : 0 <= sc < 48 ->
  let size := UNIT * size_class sc in let cnt1 := bump size (cnt0_of sc u) in
  size * cnt1 + UNIT <= PGSZ / 2 ->
  let j := size_to_class (UNIT + cnt1 * size - IB) in j = 15 \/ j = 19 \/ j = 23.
Proof.
  intros Hsc. cbn zeta. intros HB. pose proof (forallb_classes _ nest_host_all sc Hsc) as T. unfold nest_host_f in T.
  rewrite forallb_forall in T. specialize (T _ (cnt0_in sc u)). cbn zeta in T.
  apply orb_prop in T as [T|T]; [apply Z.ltb_lt in T; lia|].
  apply orb_prop in T as [T|T]; [apply orb_prop in T as [T|T]|]; apply Z.eqb_eq in T; auto.
Qed.

(* [comment removed for export] *)
Definition rank (c : Z) : Z := if c <? 15 then 0 else if c <? 19 then 1 else if c <? 23 then 2 else 3.
Lemma rank_host c j : 0 <= c < j -> (j = 15 \/ j = 19 \/ j = 23) -> rank c + 1 <= rank j <= 3.
Proof. intros Hc Hj. unfold rank. destruct Hj as [->|[->| ->]]; destruct (Z.ltb_spec c 15); destruct (Z.ltb_spec c 19); destruct (Z.ltb_spec c 23); cbn; lia. Qed.
Lemma rank_range c : 0 <= rank c <= 3.
Proof. unfold rank. destruct (c <? 15); [lia|]. destruct (c <? 19); [lia|]. destruct (c <? 23); lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section AGTQ.
Variables (X X' : extras) (stI st : mstate) (L L' : mled) (BL : list blk) (LS LS' : lhead -> list aptr) (P : Z -> Z).
Variables (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
(* [comment removed for export] *)
Hypothesis INV : INVL X stI L BL LS.
Hypothesis INV' : INVL X' st' L' BL LS'.
Hypothesis LKg : s_groups st = s_groups stI.
Hypothesis LKs : s_slots st = s_slots stI.
Hypothesis LKr : s_regions st = s_regions stI.
Hypothesis LKm : forall x, x <> m -> s_metas st !! x = s_metas stI !! x.
Hypothesis LKc : c_avail_meta_count (s_ctx st) = c_avail_meta_count (s_ctx stI) /\ c_avail_meta_areas (s_ctx st) = c_avail_meta_areas (s_ctx stI)
  /\ c_meta_alloc_shift (s_ctx st) = c_meta_alloc_shift (s_ctx stI).
Hypothesis Hm : s_metas st !! m <> None.
Hypothesis HmI : s_metas stI !! m = Some meta0.
Hypothesis Hp : s_groups stI !! p = None.
Hypothesis SGst : SG stI BL.
Hypothesis Q : QM X stI 0.
Hypothesis XI : forall x, In x (x_idle X) -> x = m \/ In x (x_idle X').
Hypothesis HAQ : AQ stI BL P.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis ROOM : gcnt stI sc <= CAP P sc.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis NEWG : m_sizeclass (MR st' m) = sc /\ m_last_idx (MR st' m) = cnt - 1.
Hypothesis QG_map : m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots stI !! p = None.
Hypothesis QG_nest : m_maplen (MR st' m) = 0 -> exists g i, s_slots stI !! p = Some (g, i) /\ m_sizeclass (MR stI g) <= 23
   /\ (stdg st' m = true -> m_sizeclass (MR stI g) = bighost sc).
Hypothesis QG_std : stdg st' m = true -> (m_maplen (MR st' m) = 0 <-> std_nested sc = true) /\ (m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 = std_len sc).
Hypothesis QG_small : stdg st' m = false -> gcnt stI sc < 128.

Lemma MR_st x : x <> m -> MR st x = MR stI x.
Proof. intros NE. unfold MR, get_meta_rec. rewrite (LKm x NE). reflexivity. Qed.

Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let IM' := proj1 (proj2 (proj2 INV')).
Let IG' := proj1 (proj2 (proj2 (proj2 (proj2 INV')))).
Let IS' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV'))))).

Lemma aq_old x : (exists b, hosts stI b x) -> x <> m /\ MR st' x = MR stI x.
Proof.
  intros [b [aix Hb]]. assert (NE : x <> m).
  { intros ->. pose proof (hosts_mem _ _ _ IM _ _ (ex_intro _ aix Hb)) as MM. rewrite (MR_of_lookup stI m meta0 HmI) in MM. cbn in MM. discriminate. }
  split; [exact NE|]. unfold st'. rewrite agt_MR_other by exact NE. apply MR_st. exact NE.
Qed.

Lemma aq_groups : s_groups st' = <[p := mkGhdr (Some m) (Z.land ai 31)]> (s_groups stI).
Proof. unfold st'. rewrite agt_groups, LKg. reflexivity. Qed.

Lemma aq_hosts_old b x : hosts stI b x -> hosts st' b x.
Proof.
  intros [aix Hb]. exists aix. rewrite aq_groups. rewrite lookup_insert_ne; [exact Hb|]. intros ->. rewrite Hp in Hb. discriminate.
Qed.

Lemma aq_slots_old s v : s_slots stI !! s = Some v -> s_slots st' !! s = Some v.
Proof.
  intros Hs. destruct v as [x i]. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hi & Es).
  destruct (aq_old x (ex_intro _ b Hb)) as [NE MRx].
  pose proof (is_total _ _ _ IS' b x i (aq_hosts_old b x Hb) ltac:(rewrite MRx; exact Hi)) as T. rewrite MRx, <- Es in T. exact T.
Qed.

Lemma aq_gmetas : Permutation (gmetas st') ((m, p) :: gmetas stI).
Proof.
  unfold gmetas, groups_l. rewrite aq_groups.
  etransitivity; [apply Permutation_flat_map; apply mtl_insert; exact Hp|]. cbn. apply Permutation_refl.
Qed.

Lemma aq_stdg_old x : (exists b, hosts stI b x) -> stdg st' x = stdg stI x.
Proof. intros Hx. destruct (aq_old x Hx) as [_ E]. unfold stdg, cls. rewrite E. reflexivity. Qed.

Lemma aq_slotcls_old s : s_slots stI !! s <> None -> slotcls st' s = slotcls stI s.
Proof.
  intros Hs. destruct (s_slots stI !! s) as [[x i]|] eqn:E; [| congruence]. unfold slotcls. rewrite (aq_slots_old _ _ E), E.
  destruct (is_valid _ _ _ IS _ _ _ E) as ([b Hb] & _). destruct (aq_old x (ex_intro _ b Hb)) as [_ MRx]. unfold cls. rewrite MRx. reflexivity.
Qed.

Lemma gmetas_hosts x b : In (x, b) (gmetas stI) -> exists b', hosts stI b' x.
Proof. intros H. apply gmetas_in in H as [aix Hb]. exists b, aix. exact Hb. Qed.

(* [comment removed for export] *)
Lemma aq_sum (F F' : aptr * aptr -> Z) :
  (forall x b, In (x, b) (gmetas stI) -> F' (x, b) = F (x, b)) ->
  zsum (map F' (gmetas st')) = F' (m, p) + zsum (map F (gmetas stI)).
Proof.
  intros HF. rewrite (zsum_map_perm _ _ _ aq_gmetas). cbn [map]. rewrite zsum_cons. f_equal. apply zsum_map_ext. intros [x b] Hin. apply HF. exact Hin.
Qed.

Lemma aq_gcnt c : gcnt st' c = (if sc =? c then cnt else 0) + gcnt stI c.
Proof.
  rewrite !gcnt_gmetas. rewrite (aq_sum (fun mb => if m_sizeclass (MR stI (fst mb)) =? c then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cnt_of. rewrite E1, E2. destruct (sc =? c); lia.
  - intros x b Hin. cbn [fst]. destruct (aq_old x (gmetas_hosts x b Hin)) as [_ E]. rewrite E. reflexivity.
Qed.

Lemma aq_nsc c : nsc st' c = (if (sc =? c) && negb (stdg st' m) then cnt else 0) + nsc stI c.
Proof.
  unfold nsc. rewrite (aq_sum (fun mb => if (cls stI (fst mb) =? c) && negb (stdg stI (fst mb)) then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cls, cnt_of. rewrite E1, E2. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
  - intros x b Hin. cbn [fst]. pose proof (gmetas_hosts x b Hin) as Hx. rewrite (aq_stdg_old x Hx). destruct (aq_old x Hx) as [_ E]. unfold cls. rewrite E. reflexivity.
Qed.

Lemma aq_ncarved : ncarved st' = ncarved stI.
Proof.
  transitivity (ncarved st).
  - destruct (s_metas st !! m) as [r|] eqn:E; [| congruence]. unfold ncarved, st'. rewrite agt_metas. unfold zlen.
    rewrite (Permutation_length (mtl_insert_old (s_metas st) m _ r E)), (Permutation_length (mtl_delete (s_metas st) m r E)). reflexivity.
  - apply ncarved_dom. intros x. destruct (aptr_eq_dec x m) as [->|NE]; [rewrite HmI; split; [congruence| intros _; exact Hm]|]. rewrite (LKm x NE). tauto.
Qed.

Lemma aq_MIS c : MIS st' BL c = MIS stI BL c.
Proof.
  unfold MIS. apply zcount_ext. intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). rewrite (aq_slotcls_old (bslot k)); [reflexivity| rewrite Hs; discriminate].
Qed.

Theorem agt_quant : SG st' BL /\ QM X' st' 0 /\ AQ st' BL P.
Proof.
  ltac2:(KReplay.run1z (kr_t_LB_AG ()) [] "#+TCp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,4NEWGg0000S10g000KS11g000eS12g001CS13g002kS14p,3st'p,1mO2S15O1S16p,2scO3S17Q11Q!sZ$4OS18Q!sF%9g0066S1:p,3cntg006SS1;g0071S1<O1O2S1=O3S1>O2Q10Q17Q1>Q!tZ$7VS1?!tB'2BLO2S1@!sA%9;S1Ap,2X'!sF%g00:`S1BO3S1Cg00;>S1D!sa-p,1PO3S1EO2S1FO2f!t7&g00<dS1GQ1GQ12Q!uq$>ES1Hg00>gS1IO1g00@JS1J!sI$Ig00@^S1KQ1Gg00A2g00APS1Lg00AnS1M!ux%BGS1NO4S1Og00B`Q1LQ1Mg00CAS1P!t7$Ng00C_S1QO6S1RQ1IO4S1Sg00D=S1T!t:$OQ!s?+Uf2g00DVS1V!uK%O1O6g00F;S1W!td%F]S1XQ1WQ1Gf1O2f0O2O2S1YO3S1Zg00H@S1[Q1SQ!si,!s4$1Q1HQ1IO1Q!uY'!s=$Uf4f0O6!sw$IQ!t$+3O2f2!t$%\O3i201gpB0120f0g00H\S1]!sk+g00I0S1^!s70LS1_!uT1O4p,1p!t1+!yt'`g00IlS1ap,2aiQ!yI$JJS1bQ!s%,<O1!s$%S1cO1S1dO2S1eO2S1f!u]'IO1O7S1gg00JoO6!uf>3Q1g!ug52O2f1!ug%hO3g00L^S1if!u&$O2g00NFS1j!s}$G!s<&3S1kg00NfS1lQ1kO1O2Q!sI+5!sI'mQ1lQ1m!yv$O?S1n!{c$!sJ+mO3S1o!s7&6!s['pO2S1q!sP$lQ1oO1S1r!s^'!uL96!v#/!uT45O2f4O2O2O3!{b%OYS1sQ!~H'f5O2S1t!s6'I!s6%uO3!v/%v!|V%pg00Q<S1w!x+%p!tN$!t_<0!w,87O2f6!s|%xO3Q!v+/8!v+'y!s7&1!v+%!#35%lQ1yO1S1z!u~A1!u~@8O2S1{f7!tP%|!v+$Q!v#/!sG$}!v#,!s6$~O3S2!|v$O2i212HbpB1121i221b!{}$2!t`=!vH%gO6S21!t]36O2f5!tZ$2!w`$[!sj+2!su-!s1+f0Q1|O3i231o!tE$3f0!sy'fO2S23g00QZS24!tO$K!}6+O3S25g00R<!s906Q!#40,O3S27g00RS!s908Q!}~-O3S29g00Rk!s90:g00SB!s90;g00SZ!s90<Q1ig00T1!s<$i!s<&=!u4$!wy+!vL%fO?!}y123Q!yF%!s91!v8,!vy4:O2f9!vy%>!z#2;!z#&2?!s7%p,1p!}/&2@!z++2?O1S2A!z+@!t|%!z--S2B!tW3;O2f:!tW%C!z-5;O2S2D!z-,!s6$EO3S2F!z-%pB1000f0!uq3|!v+5!tF19O2f8!tF%GO3g00TJS2H!u?,2!s1,H!s_$!~B$!s-%f0i246g_metai25<g_active_idxn01120000120124125!sr$2!#7e%B!s4%Q1dQ1Bg00TgS2Ig00UEf1f0O2O1Q!s6%gS2Jg00VHS2Kf1O1g00VfS2Lf0O1O2O1!t6$200030010122!s'$!t+/Q2IQ2JQ2Kf0O1Q2Lf1!s`%g00WJS2Mg00Whg00XL!sC&Q!t+,!t-;i261a!sA$6!sA,6!s'$n101123000!sQ$001i271e!}?$7Q23Q2>!#<8$!v{%ef9O3Q!w8/G!w83G!w8&!s-$H!sG$Gf1f0p,1m!t<2600!w?5!sN6000!t_-Cf1!t_&Gp,1mf;!yK&!s4%<O3!yn&!s6%=O3Q1wQ1Gf>!tZ$!u>'>O3S2N!|Q0@f1O3S2OQ!|?/OO1!|<2!{t5@O2S2Pf?!#:&'!{t0!sD$Q!{t,!s6$RO3S2S!{t/!uX$!w/-=!u?$2NQ1[!s8%!s+$!t}-AfAO3S2T!t}0T!t}FA!#B?&!tz5AO2S2U!tz,!s6$V!#;y$O2i281z!tv$8g00XkS2W!v\/@O3S2X!t]0X!t]@2PQ1e!tW&!v'%g00YES2YQ!sn$g00Y`S2Z!w&&Q!s0$!#@J$O4O3f?f0O6i292H2pB2129i2:2H1!tp$:!xl$0O6!s@$:i2;2H!w&%;f0O1!s<$!s0-i2<1H!sE$<!s;%012<n2002!zF%01010!#:]92G!#721:!#72&[!v'0[O1S2\!v-5!#7r$!wO1:O2S2]!wO,!s6$^O3S2_!yK43Q1|!tW%Z!s},GO2!uR&<!s+$!uI%1f7f0f3O7!|^%f0O1Q1lQ1pO1!#=?-!#?e17!#A+%!us71xO3!#=M%3!s^6!#9=/`g00Z:S2aQ1GQ25Q26Q27Q28Q29Q2:Q2;Q2<Q1iQ!#<-6f7Q1f!~6+pf7O3S2bg00Z\S2c!s<'8f0O4!wL&8!#;E&dg00[8S2eg00[WS2ff2!#60$S2gi2=3Heq!vA$=!xd%!wr$bO1eOA!#=F1`Q22O3S2hg00\4S2i!xa,7!xa'jQ2dO2S2k!xd'jO1S2l!#<`?f8!#Cf1x!y#57O2S2m!y#,7O!tY$nO2S2oO2S2pg00\NS2qf7g00^:S2r!#6{$g00^TS2s!s_&0f8!wx&2f8Q2r!#9s&!tk<9!x42t!#3V,{!#3O&i2>2ai!s}$>f6f0O4O4!{`%2lQ2n!{k&zQ20!v6&!vU%9!vU'uO1S2v!vDA:!vD1!},%!vD19O2S2w!vD,!s6$xO3O2S2yO2f0Q2\Q2FQ2Y!tR,<!tR'z!#4[3!tO2=!#HU?<O2f;!v+%S2{!th3<O2S2|!th,!s6$}O3S2~O2S30f1Q2YQ2{Q2~f5!v^%i2?3MRx!vs$?i2@3NE!s3%@!#?\$n2001!#4J%2!s/$00!{/$6O3!~R%i2A2NE!sZ$Af0O1i2B1si2C1n!sb$12B0102111271112Ci2D1d!sa$D!#3;-i2E3ai!tJ%Ei2F1!s1%F!y\%!y|%!yZ$Z!#5]/2!vw&3!#39$Gf3!#Lj131!w8C3!w82h!xa52O2S32!vw,!s6$3!#:Q&!#5}&112E!s+$F!s+$2!xp$@Q1Fp,4SGstQ!#ZJ%I!#ZJ%!s61Q1@f0g00`;S34g00a`S35Q34f0!sU%3S36g00b7S37!v,&37!|g'!uV&g00bQS38!vJ%O2S39O1S3:Q1Jg00c1S3;Q39!#LO-Q39O4S3<!#L?-!s:&=g00dRS3>f3O1g00f9S3?!zY139g00g]S3@!t@%!yJ$4O2S3AO3!#\v$h=S3BQ13!v[,1O2S3CO1S3D!#W[$hYS3EQ!s%+!#W^'S3FO1S3G!#Wh%3HO2S3IQ10Q3Bg00i>S3Jf4!tj$jeS3KO!#@J$!#_J%lPS3LQ!sH%O1S3MQ13Q33O1S3N!xP&2Q3MQ1:Q3NQ1;!tC%2S3O!xF%!xD%!sN'D!sH$bQ1c!st%PO3S3Q!uY%n:S3RQ3K!t;'2!tR+nVS3Sg00o3S3T!tK$Q1;Q!uc/!s%;!#ZX&S3U!s,%V!s,%WO1S3X!#Zt&O1S3YO2S3Zg010XS3[g012@S3\Q3\!t]&g012]S3]O2g014<S3^O2O1O3!uX'!#BS$G1!#6W$GO2i2H1m!s3$!w7$_!sM%i2I1k!{>$I!v/$Rg015]S3`!{%-f0O3S3a!vI&3F!to%bO2i2J1c!sc$J!~$-!}H<2!}H2YO3S3cQ3BQ3NQ!xu%d!#6Z&2Q3T!yr,3O2S3eO1S3fQ1BO3S3gO1S3hQ3RQ3S!sQ0!ze$iO1S3jQ!vc%k!vS$Sg017BS3lQ3i!v\$8jS3m!yS$!sT$n!xP%;!#_L,bQ!wY1o!~t0!s+/12>!s+$H!#3$%!v'+3cQ11g01:LS3pg01:lS3q!#3t+g01<RS3r!|d&1=2S3sQ3gQ11Q!sV$=KS3t!ts$!ut$uO1Q3r!#5]&3gQ!#3::!~z$!s>$9Q3<Q3=f7Q!~D0!~$%!{k&g01?5S3v!~-06O2S3wO1S3x!yn'!y_'K1p!s3$K!|]+3h!ss'kg01@\S3yQ!vq$3!zL,!vRC!uJ%RQ1Bf0O2Q3Bf0!y+&zO2S3{!~}$1BCS3|!#3y-}!}261b!|{,S3~!x3,O1S40O2S41!tV-J!wv2!s/$NQ!~k$42Q35Q1Gg01ChS43Q3eQ1B!x$$EPQ34Q3;Q3>!#7q$4S44!ug'!y1E!|<C4!|<2\O3S45!tm'j!{n$!xY96Q!#7w4Q!#7r'3f2O4O2S46O3!|N$n!{\,!vI'S47O2S48!{S:G!s+$K!uT5g01El!#<K$!#;C$34Q36f8!#?[$Q3_!zoB!#:f$!u<$Q3>f4O1!zt70Q!#8}&Q3Jf5O1Q!#8s/Q!#8n$5!u?%9Q!#8f,49Q!#8V13Q!z4&!#86$5!#86+Q3ZQ3[Q!#6r'!t6$]O2Q!#6h6!|&'!#6^$!u\Q5!u\,'!u\1!#<O-'!{T$4:O1S4;!{~%4<!u|,6!u|:6!u|%=Q13Q32O1S4>!v+,=Q1:Q4>!#;l,4?!#;l54;!{r&@!vJ06!vJ/SQ3T!t/&A!#6v$4B!v]06!v]M!#j|$!v[I6!y9G7!v;:7!v;%C!y90C!y9B7!y9=7!uZG!uMH7!uM3!}{22!#Bo%4D!ud&d!ud,8!ud:8!ud%EQ3u!ud,EQ1:Q3u!xq,!uq042!uq08!x`2f!xX$!uy08!uyE!|+Q9!|+;!{d/:!ui&S4F!ul3:!ul%GQ!{_/GQ!{O2!{A2:!{s%H!sV'!{11:!uZ1S4I!{4E!uZK!x\84!x\'J!~w+3n!~b&K!v&$!um-4GQ13Q1uO1S4L!ui/1:Q4L!xW:!vP&n!~G$!sx$H!xV-T!su$!x[%!uc3!uN?:!uNB5f1!uN%M!uN+4L!uN&N!xL,;!{7:;!xI%OQ3x!u^,O!{7$x!u^@4L!u^+!xa+;!#4|4w!uj'!xk/;!{G=!{?Q=!{?G>!{?+P!ut3>!ut%Q!{?0Q!{?B>!{?%R!{?9>!{?3S!{?E!uT:<!xiB7f3!xi%T!#;2/~O1S4U!xq&V!v+$!uo-4QQ13Q2xO1S4W!uk/1:Q4W!xaAU!{A,R!xU02x!{A+!ue0!zO'W!t\$!wY,?!zL:?!wV%X!tq$^O1S4Y!tq,X!tq$Y!tqAW!zT5?!zT42^!zT7?!zT;!zRQA!zRGB!uw:B!uw%Z!zO0Z!zOBB!zO%[!zO9B!zO3\!zOD!y_%2EO1S4]!x%2A!u0:A!u0%^!s`$}O1S4_!u8,^!x%$_!x%A_!yt,[!wu0!#Me'=O2S4`!z%+!u?-Q!#eD&!wiHD!wiGE!#3='a!ub3E!ub%b!wl0b!wlBE!wl%c!wl9E!wl3d!wl?f=!#g`,!u^=C!u^3!#3G1>!#;Z&eO!#GS6>O2S4fO1S4g!xs2D!xs:D!v7%h!sm0?O2S4iO1S4j!vL,h!y$$j!y$Ag!~'5D!~'44i!~'7DO!#AzCf9Q2Y!vZ<B!vZB=f9O4S4kO2S4l!v]8!zl$mO1S4n!v]2C!v]:C!v]%oQ4g!vH,o!vH$g!vHAn!vH5C!vH5f!vH7C!vH=g01GQS4p!v-'4kf5O3g01ICS4qp,1X!}O%!$@t%2IS!sP&f=f9f5O8!#Z0$JmS4r!}y/s!zs$!#WO&9O2Q3Rf9Q18Q4`!uX$2S4t!u1$G!tI+3Q4`f9O2S4!$8Q%!}f$!s}'!zi$v!s}0:!s}%:Q18!#3H+!sN$w!t2'x!t2,C!t2&wf:O2S4yO3!#:\+j!x,+!~i/4bQ13Q2QO1S4z!~e/1:Q4z!wuAj!#5A+c!wi02Q!#54'!~_0f!ub-@O2S4{!#:3+!#sa,B!#sa&S4|!v'0!un$}Q3Rf>!v-0BO2S4~!v-&50!v-,G!v-&~!sa$51!v--!{J/CO2S52O1S53!{J2I!{J:I!{J$54!sm0DO2S55O1S56!vh+54Q1:Q56!vh@53!{_5I!{_455!{_7I!{_=!s-%!#SH$!v}-DO3S57!vw0A!y|%A!vt0EO2S58!vt'9!vt,J!vt%58fAO2S5:!vt$2qfF!#:^+!t=-G!#xw'2!#I[%5;!tK$!#v9&F!#r@$!#~R%!#qK,FO2S5<!t_,!s6$=O3S5!x<$?!sl0G!sl'S5@!so3GO2S5A!so,!s6$BO3S5C!x|6HO!xy$D!xy2N!xy:N!xy%E!sj0IO2S5FO1S5G!xy,E!xy$G!xyAD!xy5N!xy5F!xy7N!xy=f!vH-I!vH,H!vH3JO2S5I!vH,!s6$JO3S5KQ1w!sQ-IfKO2S5L!s9$!va&f0O1!#I#$5M!vV,R!vV:R!vV%NQ13f1O1!vE,NQ1:!s;&!vI@!t?'PO3S5O!vP0R!vP3!ss$3YO2S5P!vR0R!|M?012HQ2Y!y7&5LO1S5Q!y,2Q!uU:Q!uU%R!y,-IfLO2S5SO1S5T!uf,R!y,$T!y,AQ!y,5Q!y,5S!y,7Q!uY;f?f>O4!xk,!x@$U!$4]$!#~l$L2_!$4>$L!#~kB!sL%!s+$!#~-$2!sX712F!$36&<!$#eC4!$$M$M2C!wQ%Mi2N2C!t+%N!sd'11!sd5012<i2O2Hs!s2$O!sRC!#B#%!t^'1!t~9!s+$F!sL?2127i2P2Hk!sR$P!s+$I!zi$w!wk$a!s+$Rf0Q3b!yv&8f6!{+%!#ve$'!#ve'g01LYf0O1!wT&!#vV-ZQ3BQ4>!zH&!#u}4'f3O2S5VO1!#uz$5WO1S5XfEf5f4!#le$!zm$!#;p%f4!$&B%5YQ1mO2S5Z!#6Y%5YO1S5[!sP'!#n]85!$-O?4O2f!{6$!{W&!#3s,4O2S5\Q3i!{W%S5]!|U&qQ1v!{N$!#MO-'f6O2S5!#RS&S5_!{F$SQ3lQ!s<%m!}\$^O1S5`!|&$!#wN$f0!u`,6!u`'a!s7&7!$7F%5bO2S5cQ10Q2jQ2d!tM-}!t@+d!t@,!s<%!t@$1}O1S5e!t@-S5ff0Q2uQ!$U#&m!vO$!v`<<!$\@,!v`50O2S5g!$LX$O3Q4<!xa,4A!xO$!#<%%Gf?!uD'!#{V,5\O1S5i!u9&j!vS-\!vS,!sJ$k!u9-!#3$$i2Q3HmlpB112Qi2R2H!#}{$R!s+$!}A%F!uO>;!uO0S5l!uR-`!$PS$O3Q3BQ16!{365O1S5m!{%&nO1S5!$Zl&>!u^%Q!$Y#L!tU0p!tU0>!wy%q!#u[%SQ5m!vK&r!x^-!t[$s!vN$6!vF1!#5H'!tP=!$R+-!tR&!$:_-`f=!|0'w!$OV$sc!#31$Q!tR+!tJ$!$>p$!tI+0128!$Hh&6!sW$!$G?%f3!sj$fRO6Q3B!sv%!#=/$u!sV0!{~&2f0!$hR%Q1>!t#'!$iO%!so%SO6!sS+!s8$!$i&&5v!sY$!s|'9!s|&5v!t#'Q1=!#9h$!tf$0Q1=!ss'!sJ'Q1=!sK&!#5~%1=!us33\f0!#;f+Q3m!tM%!v&52g01NES5wg01NeS5xO1g01OQS5yQ!s3&P1S5zQ12f1O2S5{g01POS5|Q12!sE%mS5}g01QQS5~!s;'R<S60g01R[S61Q61g01S;S62g01S[S63!tG%TFS64!u7$<O2S65g01TiS66g01UPS67!sL%V3Q12Q!sD$VVS68!sW$!#vu'69O3Q69O3O4g01W9S6:O7g01WYQ!t]&Q62O2S6;g01X;f0f2Q2ZQ3pQ3r!#>L$3pg01Xmf0f2O2Q3rO3dg01YY!t6$Bf1O3O4S6<i2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x!{P%V!sr$!xN&3\Q1:!we0!#@W,!|,$Vf0!$ny$O1i2W7__arith!s~$W!yi'3cnt!sq$=!v'/=O!$`I$!sG'!y,1f0!xx<g01Z8!sR/!t0'!sV4Q!$%o6!}f$!#i'-S6>g01ZSS6?Q39O1O3p,6QG_mapf6O1O3Q6=!$ON'<Q19fTO6!}v5!tK3ei2X!|t%B212X!s+-RQ16fR!#>:%1f?!$MG,!#?p$Q!s+$R!sF&:f0f8f7f6O9!sJ%!#B<>!$Pn&!#={&aO1S6@Q10Q2!$13$sQ5^Q3wO3O2S6AO2S6BQ!$Gk%oQ!#:z$!$GLA;!$GL1>O3S6CQ2_O2!s_A<!s_2CO3Q2F!#:l+2|!#<|&6D!#7D+!s<%mQ13!s1$S6E!#>>1!t><>!#@K?=O2f<!#7A$S6!#;/$sQ4fQ4w!#7R%!#L~,?O2S6GQ1s!t{+!#C_$YO2!tw+!s8%m!#L%%!zt3H!{R$sQ4i!t#$!#;Q+!ws%BO3S6HO1S6I!sU%f;Q6G!$^W$!#;},6G!sS+JO1S6K!s|&2Q!xG$M!sb&=Q2Rf1O6!#LK%2RO1S6!#vq$fGfBfAf@f3f0f1!{;&R!s+$QQ4i!#J?-Y3Hb!yh%Y!z0C!s+$A!#Gf6!zV3!sD-2!s/$!s'$!tN$3!{b5!s+$!$J}$!$J&71Q3pQ!$;q%'!#5j'fD!#G0$f1O4S6M!#G5/3!#DS%6NQ1k!zo&lQ6N!|@%!$68%sQ5VQ3e!#F9$O2S6OQ1nQ5ZQ5]Q10Q3s!wX,1t!wX+P!t^'tQ13!s?$O!$<v-6P!$<vM9!#ll6!#DE$;Q3vQ5eO!$<\/!s-$!$<W+1lQ6P!#Dh%2Q5_Q3yQ5`O!$<W/f0Q!$v&$5aQ5b!uN32m!uN+Q!uN02m!uN3Q!uNN;!uNB13Q2]O1S6R!uVDQ!uV,d!uV$e!uV1S6Sf0Q1y!#Hw;!#F0-5g!#F0&S6T!yn31!yn&!yY&=!#HW%6U!vS&5W!v@05V!v@25W!v@NA!xhC`!v8@5X!v3'j!v3$kO!$B<5i2Z2SDpB112Z!#IdI:!#L5:`!$p=$O3S6V!vW2!|y$2S6W!v&$S6!ti%!$X^$!v_$Y!#I[;!#I=1!#7N'Z!w9'n!w9-6!w41n!w4N4!zNC6!w4Ao!w4'rQ3y!sT&!w40!#J_7!#J?1;!zm%[O3S6\!#JE1!ue4!#9]$!udX!#A0-!#Kp$6]!ui$S6^!ul/f3!ukN!#`n$!uj/!#K#$6QG_stdf2!#6X$!u;1!#Ab%!u>&S6_!s{2!#B&&!s~&S6`O2S6aQ10Q6_Q6`!s/&!uv>!uH1!sv+!uK3S6bO2S6c!t6'dQ!t9%eO2f!t:'2Y!s/$e!$_#$!sI$Q5np,7QG_nes!wX&!wK=6>!w'&fQ!#`q%DQ47O2S6gQ!{z&!$Jh$!tu,S6h!vp2GO2S6!$TT$0S6jO2S6k!tC&6jQ6c!#lx$6i!tN9!$>?'RQ3N!tK&l!tK-u!tK/!tH3S6m!t/&!s{2!$9^%48!sp,4L!sp9S6n!sb1MO3S6o!tb&4L!tb$!t_-x!sm7S6p!tW&!sm+TO3S6q!sm'U!sm24W!sm9r!sW'W!v&&s!sZ-Y!sZ5S6t!tG%3RQ4]!sZ&u!sZ,13Q!$'{$!s_5v!#pF%6b!$%H76]Q!$$i$!tJ%g!zj7!#~D-6]Q!#}b$!sV%n!sV/Q4p!~@$!#{J$S6wQ!#{H8p,1p!#{E,Q!#{3$!#zm&!si%!#z`-v!s+$x!sE/!#ys%!tS%j!tS/f0Q!#xH'!#x0$!#wZ&!s`$!#wM&!~I%3!vP5!{-%!#tq$!#tF&!s`%!#t9$5;Q!#r{$5@Q5C!so'D!tQ25HQ!#o;'!#o-%!wo&!}c%!tD/012Hf>fWO1Q!#j?$i2[3MR!%<g$[!s+$!#j@20!$~q$0!#j@1i2\3Hb!s_%\i2]2!s2&]!se6!#jM>0!#jM:^2B!#ky$^!te8!#He8!#jA+!sL?!#jAH0!#jAD_2Z!sX%_!$mz&`2Q!w,%`i2a2Q!#;V$a!#m9BQ16fP!#S&'=f0f2!#S&/Z!s@&9f0f7f6O8!vi8!#Rz9!{9$6@Q6AQ!#DT$zQ2y!s:$CQ2_Q!#G22D!#G2'!{l$!#G2+DO1S6y!#G50x!#?eM?!#?eA4gO!#G,Bx!#G,'6DQ3yQ6EO!#I]2!$s2'4mQ4`O3S6zQ1[!#Fa/>O2Q3p!uS%f0!uE$!t:$2f;!sK'!$,q$6{g01[5f>!#~N7?!s]+?!$xGF@!$xG06|!#TR2?O2S6}f!u?$!t%&>f=f1!$xK$O6!wT&6{!#Hn%!~O$!#TW$!x2%6H!ww/!#TG$!ws/H!wsND!#L&Cf3O1!ww@6I!#4`&PQ3y!#{d&!#<b4HfDf@f?f>f2f0O5!uC'J!z<06G!uD3J!uDNC!$HG0!$fh/!#NH%4~O1S6~!uHAK!s\'!#Za$RO1S70!#Xh%yQ6L!uT1!|i070!|d%71!uN,6L!uI071!wgW!uI=!#Zp'CO2S72!wuB1lQ71!|n+!uX&VO1S73!uX+13!s9&4!u`/!u^13!u^&5!u^,74!u^15!u^NE!#SKD!u^+DO2S76O1S77!uaD5!ua2!xn$78!x;,~!#3a3!uZ,8!$h9+!x7%~!uW0!#6K'72!#6K&79!ujNG!xJE5=O1S7:!u]D9!u]2!v=%;!u]+!vH%!x8/!uY&;!u-&<!u-NH!u-5S7=!u14BO1S7>!u1D<!u1258O1S7?!zK/!s9%@!u9,!zI1?!u:&A!zI-@!zI1A!uUNI!zINHO2S7!u_$C!u_DA!u_3!xJ$D!wj,:!zI4!uW&D!zF%!u9MJ!#3<MIO2S7EO1S7F!u9C!{W+5B!{W&!z53!v%$G!uI,C!wz-2Y!wz-G!wz&!#:j,7C!wz1!#:fNL!#\PBQO1S7I!uU=S7J!wk$H!uH3EO1!uE,F!uE,S7KO2f5Q2YQ7JQ7KQ7H!%;$$!u+W!#>j$7L!wp2!u#9!t/NM!xvB5T!xa7!t/NN!|:NMO!#::;f0!t<HO!{=NNO2S7MO1S7N!tB1!t5EP!t51!#Vg$!t5%N!t53O!uK3!v[NR!v[NQ!t6%S7O!v^;!t6F!uF&J!uF,nQ!sw%!sb<S!sb2M!tr,L!tr3R!v&'!uzNV!uzNUO2S7P!u}%Q!u};!t37U!u;2!$?s+4UQ7QO3!$\wA!sr/Y!u#NXO2S7!$C~$7S!u#5f9!$[V8!t=/X!t=1!$Wu1:!$[Q$!tQ+6R!tQ3WO2S7T!za1!#4d$!t=8W!t=@9f5O4S7!wN$V!tC+13Q2wO1!tH3VO2S7W!y#&4pfWQ7Uf!s2$!#Z`7fWf9f5f1!#Z^%!$S=&9!zZ&!$Nx&5O2Q3Rf5Q18Q2xO1!#HO$1Q1GfWQ43Q2xf5!$E$&!so0:!so26!so%6!so$^!so0X!so$^f6!so%!vz'yQ7S!#[S$!sz'<!#73-!#PA,>!#PA&Q!#\T,f\!#\R5!vP0\O2S7X!#MS-f!$R&2@O3!u<0=!u<%=!u<$V!u<0_!u<$Vf=!u<&2qfB!#R?7CO!$Qg1!t0$!$MT&B!$Qd:BO2S7YQ4~!#3F'!sY'C!sY252Q7!zb,56!un3aO2S7Z!un%f!sn-E!sn+5>!#^7&B!#^75!ss0eO2S7[!vc'!#^G$Q5A!#~C'!#^<O!s+$\!s+$!#^/kb2E!#_%$!%l^$!#]a~!#]a3!sL$!#][%!s2$`i2c2Q!~v%c!tXHa!t27!u^/Q4i!$&c'!#]g$?!s+$!$&O~!$&O2!#_/%!s+$!$&I12Q3{!$Kf&\Q3p!$:C$\fS7\g01]DS7]p,2scf1O2S7^g01]aS7_Q6WO1S7`O!$7A'Bn!xW'!yP$Q3}O!t,%Bf0Q40O2S7a!tC$8f4!uK%Q41g01^?!t-%2O2S7bg01^aS7!$b-%!s@'3Q!tT'!$'3$7d!s7+3O2S7eQ3pQ!s[14O3S7fQ3B!uM+Q7\f1Q!u%@!%>M&6O2S7gO2!u-$f1!s~/5O3S7h!$:4&!$C/&B!sb,0!s]&!#4C+1O!u|$!$Xj%7iO2S7j!th2Q3r!ti?S7k!t0,!uz$!t2$!$H[$i2d2S5!s2$d!w$$J!t_/!#i}$2S7l!te1!s>+mQ5uO2S7nQ6WQ3p!$?5$!u=$!#KQ$6Wf0O3S7o!w'$o!#w5<f!s+$!%EI%f4!#`>$!#u<6!s-$!$c#'!sV&!$&^%6a!s<03g01_DS7pO3!%C<$_dS7q!uP2rQ1;Q3!zO$sO2S7t!si&!w%0_f4O1!xh;7l!vp&i2e8QG_smal!$Le$ei2f!#{-%!s6$fi2g!#xd&!s7$g!$&B$f1Q6X!v:JQ3r!$%e$7u!v>G7u!v42!yC$pO3Q!u`+12Q5wQ5xO1Q!$Fh%Q5{Q!$FT+aJS7v!$Dp+0Q61!s%$2Q5}!s=86!$E|+anS7wQ!$F#$!}~%xO4Q6:O7Q6?Q61O1!skB!u~$!$Fg%BO2Q6!|R$yQ7wQ!sq+O8Q6;Q6!%gM$S!s+$T!s+$U!v'$VS7z!x4$a!xC&!|e%S7{!{n'00!%E$$VS7|f0Q7lf8O!%kW$W!xv2Q3r!xwF!%t+$!s+%f!s+$!#:D$!$9H&6W!wI%!x`J7p!x`&}!x`H}!x`37p!x`1!%k/$!s?$O2O1Q7tg01bU!#Dx-1L!#D|&LSp,3INV!|?%7Q3RQ7lQ7rO2p-0!u%'2g01dBS7~Q5xg01dbS80g01eNS81!sD%f7S8!sO&f`S83Q!s%$g01g?S8!%Y;$8!%Fu$!sX$Q!sS$Q85!s733Q!sT$2S86!s9'4O2S87O3O3S88O!sz$^S89O!{=+O3Q!$O%+hJS8:!s^$!s+-!$O;$3O2S8;f3g01hhS8<!zS$O4f2Q!s2,1!s2,!|1'Q!|+X4Q12!%P,'2S8=g01iFS8>!sA'UO2S8?!|<3!t:W8?Q!};+7sO2!szIg01imS8@!sB:jQS8A!sB7f5O6!~xCQ8>!~3';Q3VO1S8BO2S8C!~0'7S8D!#3$O5Q8=O3S8E!~x2O8!~|Ci2h4__x!|U%hi2i4__x!#A1$ii2j4__p!#A3$j!{W/Q3Rf1!$D@$Bf3!vu$Q10f5Q3Rf2Q8BO!sA%Q3\f3f4!#<a+!#3q$!s+/12V!s+$h!s+$i!s+$j!$+z$!$R+%!$R_%2S8FQ7rQ7l!s7%f1f2p,3CNTO7!#4[$!s+$;!s+$<!#4g27p!#4g^!&&u%1020101f0!$4L+!$70'p,!#;C'O4!#F0&212!u}&Q7k!t63!$HS$df6f0f4f5!#}9%!%wz'7hO1S8GQ7zQ7|f!#B@,7!&6^$!#7G6\Q7p!#C,?!#Bx'!tQ%!%mk%k1rn10212212k00!%mh-!u:%!s+$k!s+$d!tW''f1O2g01k5f1O!$k1&!uJ%J!#7{%1!$Je&12Q4>!$q=$6MQ!$If-35Q1GQ43Q1t!#;$$44!#Nx$!$Gb,!sJ+2m!sJ,S8H!$EV56TQ4@Q6U!sZ,5V!sZ,!z3%i2l3H63!z$$l!$B~/!$BA$12Q16!t{&!$Ay16Z!u#-5!t[/I!$?s/6\!$ab01!$[6%PO3S8J!sK$8f!#G<%P!#}>$!#G9&3PO3p-0!|{&7~Q5xQ80Q!#9?&la!s-%mJQ12Q2M!$\#&86O3Q87O3Q!#8I8!#8>&!#7d$f!s6'5{!#7y-!#7{h~O2S8KQ66!#5:%3P!#6rJQ!#6m8Q!#6h93!#6hB8K!#8H+3H!tT+!tV-!t$:4O6!#68D!#5l$i2m4__p!#6>$m!x$,8JQ10f2Q7iO2f4!#5K9j!s+$mf0Q8IQ7!$]z$f1p,3HscO5!#5+,l!t,$!$1_6!s@'!$1_@0!$1_C!|]%!$1_0!}/,D!}S02{Q6z!#Y=%4!s+$!sP'f0!||/!$Z7-fQ1sQ5O!s;%f;Q4w!&9N-3Q4wO!%#w$fB!$'b-!ut%Q4f!$Y1+!s+$Y!uWC!s+$!#UY20!#UY?0!#UY9!w%&!s+$!$X|:!%gnJ!#d;%\!#]Z+i!#~X+!#dr36!#dr046O3fGf7f6f5!$z$&5cQ6BO2Q1nQ2kQ2pQ3RQ5`Q47!$wd'!&K@&9p!%}T,2u!s<&:!$rn%3RQ5e!$BZ$8Lf0Q2?!$w%J>!$Qr95g!$Pg&!ua&3TQ4:!#x<%!tL&@!tL,4g!tL$!|2-_!#7C/!tO==!tO16[!#Jz$5h!$R^J!&=O,!wJ5!%CL@?f>!#jU%3RQ4z!u9$i2n3Hs'!u4$n!#8f/!tQ/tQ5q!tB+6]!t#3>f=!t#%!$Lx,3O1Q!$K^-3RQ13Q2UO1!x^+!$Kk,6m!sG&!#e>'EO2!sQ-2Q!$JT$6oQ6!yM%G!sB'6qQ!$I<$6sQ6t!sm3M!sm/6uQ6vQ1[!u<&3:!uH%f0!uG3QfPO4S8MO2S8N!~|&3fAQ4lQ6w!$9b%:Q4l!s^3PfO!w$&2HQ39!wb'8!}0+f0f1!~f$12K!#eT-i2o1t!t5$oS8O!vx/:O4S8PQ8M!sy$:!sv$:Q1!t,$39f0f0!xO/;O4!&Ef/!#3E+o!tz&8PO2S8QQ8Ng01mkS8RQ3:Q8QQ6>Q8NQ2c!v;$>Q8Qf6O4Q!sE%!s6$Q8Nf6f0O6!s$%!{|&>fQO!&F4&R!zy&3:!v730f<!#k%$!s=1SfRO4O2S8S!yt,>!sK31!yt'Q6l!xM3V!xM+S8Ti2p3C2!#Ac$p!s+$O!{>%i2q2g!u}%q!tn9Rf;!tn7RfQ!tn%U!tn>S!uR%!|e%!#kZ-T!tk+!$N=>Uf>!#r]3U!#ql'!%FF,7P!#oO-!$N<$3Q7Pf>!#rX7VO!#rX0?!#pB$?!sq$W!sq8Wf?!#pD%!w,2W!|T/!t0+XO2S8V!#ri7Z!#ri-!tQ+C!tQ%C!%Dn/ZO2S8!t^88WfC!t^9[!t^+!#Xu'!tN1\O3S8X!tK0F!tK%F!tK0]O2S8Y!tK8YfF!#sI+^!#sI7_!#sI?^!#sI:^O!&8Q,^!#vl&!s`-_!s`;_!s`/_O2S8Z!z53'f`O2S8[!#6;,!s}'a!%CX'8\!t$3bO2S8!&I:,bO!%,~&!$uR,cO2Q!$uO$!#t3%!wH%012HS8^f>!su,cO2!#t%~!#t%H!sL$!&,O$!#CR$nf?f0f1f7f3O9!#T&$!s+$n!tJ-p!#C3G!#tm2!sL4i2r2i!s2%r!#C_6!#ts3q!sL?!#ts'!tx%1f@f0f2f9!#Gh&!s+$_!sB&<!$~c$!#H+P0Q!&fV32t!&]{$2!$H}'2vQ2yQ!#BQ$AQ3!|k$6FQ6zQ3RQ6E!z/+!sj,!$O--6}!%6B$O3Q2S!$zL&UQ1sQ6!$Wq$Hf<Q2Vf0O6Q75g01nI!#63/LSfBfCfAg0201!s@2p,2IG!sE%f2O8f0O8!$0\ME!$5w6!u>%Lg021XS8_Q1LQ12g0225S8`Q3CO1O3S8aQ!sA'fEO3!s^%3Rg023\S8bQ76O1Q3\g025BS8cQ3Cf0O2g026jS8d!sl$S8eO2S8f!#7U+BQ77Q3DO2Q3I!#4E%2Q8eQ3SQ3^g028QS8gQ3DO1O2O3S8h!vt$!#h52!$;9PF!uy>Q!u\/F!u\,Q8bQ58O1Q!u32@!u3-!tk;!#4c%7Y!#D>/!tu/7=!tO9H!tO2B!tO5>!tO@!v'EI!$:h6!tZ+!tW&Q8`Q33O1O3!tj,I!tj17B!xl$Q8cQ33f0O2Q8d!&Di$8i!|b'!u%&CQ3NO2Q3d!x_,i!x_%Q8gQ3NO!%OW'!uA,!vb&5<!#GO/!uK;K!$:m6!uK8i!uK1K!w72J!uK,i!uK+iO1S8j!uK113!sS&nO2Q4K!uP,j!uP-n!uP1!u5,7L!$;}%!tr71u!tr1L!tr2L!tr+1uf1!tr%1uO1S8k!tr15QQ4LO2Q4N!tm,k!tm,4L!tm/!w7'I!w7-!w17N!$<#6!u=8~!u=1O!yV2M!u=,~f4!u=&~O1S8l!yV2NQ4UO2Q4V!u=,l!u=-U!u=0!#Lp$!u'2P!$=81!#M3;NfMO4S8mO2S8n!#M3'IQ7VQ4pfP!$:N%!#M<'7V!sg3MfL!#M<&Y!t{$Gf:fNO3S8!$xH%f6fMO3S8p!#M]+!#M'-:f6O4S8qQ8m!#M'E;f7!#M'DqO2S8rQ8n!#L_%8r!v=3Q!xB0S8sQ8n!#MD%8sQ8rf2!#MD'!s6$Q8nf2!#MD&S8tO6!uC'2!s{$!#Oz'2f0f0!#Oz6!tp&!u^%8tO6O4Q10Q8oQ8p!|7+1Gf;fO!#Kd$12f7fN!#D?4P!#SQ/!sZ$=!#NtI!#M+$!#N],!$A/:I!#Vo61!#M0'!tl%=fTO3Q8T!#Y-,!#N`%!ub$!#NZ;:!tT%U!tT;V!tT@S!u<%!tT+<fS!ur&2fT!wI$!tD7V!$DR$!s=5U!#Ox$u!t[;Z!t[@W!#JG$!wk5X!#LA-!v61r!tp9UfT!tY%vQ8v!t\;Y!t\1!u,$!$Dx9ZfW!ul$!#QA0W!#3m+RQ1BfV!#M]$VQ18Q7T!$Aq/ZQ43Q7TfV!#QF-8V!se0W!se%W!se$R!se0[!se$RfW!#OZ8Y!#Q:7Z!#@t-8X!vN$!u#1[!t@%[!t@$X!$Cr47Xf[!t@9]!#PtB^O!$E,0^!t9%^Q18Q8Z!t90bQ43Q8Z!#OU'2qf`!#Pb7a!#Pb?`!#P$18[!#N\+`!#PX+!#OF4aO2Q7!#P;+8]!#P-5c!#Q,:dO!#Q,,d!#P$,7[Q8^fifhfgfffefdfWfUf>O!#Sh''fe!#Op~!#OpO!#Oj&=f0!vz$!#MR-!sB'>f0f4!#nXH!#PL7!%gk2!#PL8!#Oxk2!#O\&!#n#~!#n#8!ul%!#Q&%!s+$G!s+$!sj%!#n9/O9i2s2S!#Qx$si2t2S!wX%!#cx$di2u2S!$H#$ui2v2S!t0%vi2w2S!#Fj$wi2x2S!t6%xf6!%ho&!u@$7i2y6sg_clsi2z6sg_misi2{!s0$api2|6sg_stdi2}8sg!$%-$i2~5sg_63i307sg_host!vV/7112y12z12{12|12}12~13!uw%BQ2YQ1CQ1Ep,3LKc!#<y&2g02:8S8wg02;gS8xp,2s!%I2$8wQ8x!#7-'1S8yO3S8!#Sx%g02=IS8{g02>jS8|Q!s`0|!s`2}O3S8~!t?+@YS90!sX0!s5&!sX+91O3S92O2S9!~}'zQ93Q1Cf!s1+0Q8~Q92!s:&!s1%wQ1KQ1LQ1MQ1Pg02BHS94O4S95g02CmS96!tB&Q95Q11Q95f0Q96!tH+!x4%0!vB$rQ96g02ES!sY$p,2scp,1mp,1p!$+,$p,2aiO6S97O1g02G=!sOB!#E5$95!t?''O1!tJ0S98eQ98g02Ho!s<%!#4>%0Q1wg02JZS99g02L=Q1]!#Ou&K!s+$NQ1QQ12O4S9:Q1^!sC&9:Q1_!sF1O4!$%=%\g02Mg!u$,!$-R&O2g02OI!wd/O7!s4-2S9;Q99Q11Q8{Q8|f0O1Q8}!$T0'2!s@+Q9;!sA&eQ8xQ97O1S9<g02Pm!vpD=!vJ%!sn%!y0&'!yr%}O3e!'#j%2g02R[S9>!vm,>!vm,Q1wQ99Q!t}+12Q8w!t}%y!t}+7!s@+!t}&yO3eQ9<Q!tQ'!sB%!tQ/S9?!sM$S9@eQ9@!t5690!t5$9!$W>+!#wI&90!t5%91!t55!{j,!t5&A!sM$S9BeQ9Bp,1QQ1A!#A<+!#x5%!s81!{s%1G!$Y1&HQ1s!#ww+s!&uT/1sO4S9C!&uT/!s:%Df1g02TCS9E!vm+!#yo$sf0O2S9F!#CA$!~]$UgS9Gf1O1Q6?Q1G!{/%HQ1n!#=;%!sK$WIS9If2!sK/O1!$$d$f3g02XlS9Jp,1XO!$cC%!#7`$1000i312mrpB1131pB112HQ!%\t$1;!&i9&bQ!&v#&O1S9K!xt/2S9LQ3\!{V%ZTS9M!sA'Q8yO!$I+$O2Q1LQ9!yj%HQ94!vP&!s:$95!v?$!#3Y%Q!#3T$Nf!}p0!v:$94!v:%OO3S9P!#5y$\=S9Qg02]aS9R!'?V$2_DO3S9S!u;&9KQ1:g02`hg02aES9Tf2!sM$bgS9UO!$?h$!&kl'9VO2O2S9WQ!u>,!$=N312ki323rid!vS$!uS'!tb$Q9QQ!tX+dHS9XO3S9Y!#\M0!$=s-!uJ%Z!%}q$9!#DL+2Q9Tf!x2$Sg02elS9[Q9Vf0O2Q9UO2O3S9\O2i331jpB0133!tu7!tn,!tq&!wI<9Nf3!w87!xO$]O3S9^Q9^!uW,3O1Q!uR%_Q9_!#D]&Lf7f6!#D[$l!u<,6O1Q9Tf5!zS%!$A;4S9`!zN142r2!u1$4i352r!zT$35i364rid!s@%6i374rid!sB%7!vo-!vc$!xk/Q!vX$!s=%!%mu+!%e/&9V!xY0Q9KO2S9a!vl'g02fI!']@,!~a$!~\<9CQ9Df1Q!~5&!#Y'$!~'$9HQ1[!sF$EQ97O1Q9C!sh>!'Z[+sf3O!%:9&0f1Q!'Z?%!sO$!'Z:%!s2%_!#3j0O4p,1mg02gn!#8U&!#8Q-Q14!#8q%1mO2S9bO5S9c!u-$!#9|$7S9dg02iX!#<aG!u=:3Q9d!u>+!$,x%!'Ys$mO2Q1jQ5YQ5[!s1%1oQ1r!#5'-Q9If5!#4~76Q9J!wY$!#4z$f0Q5a!$1b7!ta60!ta/7O2S9eO3!tE38!tE1S9f!tH&1!tH1i382Hx!z@$!#J:$F!tH=!ti$9dO6S9g!tM&6O2S9hO!'Ux'sO1Q9g!sf,!sq+!#_U$1sf8O2S9i!#_E&S9j!s@'Q9cO2S9kQ!'U{$!'?AAs!xW,!te%c!'TH-!tU$kQ9!%PF&!s9,!t`-!'TH$sf:O2S9l!va5;!va3m!va%!t>%!vc,S9n!#SP-!tP1i!tP5!tC$9O2S9o!'NF+!vL$s!s1,H!s4$sf0f0g02kHS9pg02lkS9qg02n!'0_'g0309Q1=g031d!t&$Gp,1pO2S9rg033JQ1:g0352S9sQ1=O1Q9s!{^%1O2S9tg036X!s:,Q9b!#dz$!#9:$uO1Q9IQ!s-%G!s-$g038@S9v!s3'9dS9w!sH%18!s;';HS9x!s;&a!#D{%PO2S9yQ3T!s>$O9!'P-1H0!#Lt$7!vU$l!$??'sQ9cf:!vd&!s3$;!'P+'!s5$<!z<&sQ9c!vS$!x410!}62!ws%!$@d,!s\&!w}1!#5F&!sr0Q9c!ss6S9zp!$;0'!|S%31!sv3k!#AC&!ve$!sm0S9{Q2eQ9z!sG'r!sB,Q1[!s9&8{!sv$Gp-!y$$3<oQ2f!#f|97g03=K!sl'!vh$2fQ2eQ2ff0O2!#U9&012_!tc-pQ9q!s+Cb!x~&b!x~&b!yf/Q9w!s8%18!s@&x!s6&3!s-%3T!s-$O9S9|!so&|!so&!s-$v!s-&t!sh$|!sh&|!sh&|!sh&|!sh%}!sh&!s-$r!sc$}!tR&}!tR&}!sh&}!sh&}!sh&}!sh%~!sh&~!tR&~!tR&~!sm&~!z|$Q1=Q1dO2!sp$~!sp&~!sp&~!sp$:0!sp%!s-%G!s-&v!s-&w!s-%18!s-&a!#=|'!&+a,3!sC%3T!s-$O9S:1!sz&1!sz&1!sz&1!sz&1!sz&!s6$x!s-&!|m$:1O1O9!yy/Q2f!za%eQ9{!s3,f0!#DH$!#X>&38f=f1f5f;O8f!&'V+:!sH$!'Sn,!s6$!'Si900!'Si&!#8N39o!#6b4:!#6b1:2Q!#6L+!#8q$Q9i!'Rw-!|`$oO!'Rw/!}+&8!'Rw56@!#:9-!#<817!#<8%!t|8e!#ra'3!s^6!#?L'6S:3Q!'RlG!#:Q1f7Q9!$wY$G!s5%O3S:4Q!'Rf&m!'Rf&yQ2g!ua$!'R9,:4!'R91sO1Q:3Q!#<y2!u-28!u-/Q!#<i$!sH7!#Gg&S:5p,3LKmf8f1!%VK&!t=+5!vB$f?f9f8f0f6!$L:$!#?O'9Q!#Nl-!xg39!#AM7:!sZ-Q1nQ:!'8C%f;!#Af3:2Q2WQ!#=&&f<!#=$/:6f0O3i392N!y\$39!x{$!sr/!t3%p,2XIf<f0!tp%2zQ:6O!&QC'!%zg$mO3!s`&=!t3/!uH3=!uH8>!tf1!#tZ->!t&&!#C}L!#Sp4?!#Eh$!#i`&!yo$!tL-2!vn2!t~/B!}138!#Sr&!#DP2:2I0pB113:pB112A!#D\N!u%5>!u%0!#H`%mO3S:9!u-'!#B@'!u0&!'aj&mO2Q:9Q2e!y2$8Q9nO2!'[N&!|1,3!#4_$A!~r&?f0f6f8!$:y$!$8#':7Q2i!v-0>!x-8?!v'/!yk%;2I1!t&$;!#gw%!$eu'!#gw$0!#gw/3:!sL40!#hE2!#4p$!#4v&!$fP$!#|$%B!$fI5D!sR-!#7_%!s+$!$Sl'wQ12!#Oy,Q1!#P[,!#^G+!#PN%\f0Q9?!#X5'!sj$8!sj'>!sj7!|<$!sa$!t3/!sj;8y!sb&!#Y[&!s[-!}-%!sZ-f4Q9?f>O6!tv-f?O6!sZ''O1g03=gS::O6Q1w!#dX,!tR$5!#ZD@9Nf1f2O6Q9OO3S:;Q!#YZ$!#Xz+'!#Xz8!#W'$!tq$0!v}8!#Y5'!sw'f4!snB8f3!tC-Q!uF$!#fr+f@!uU@:;Q!#Z/4!#Yx'AO2O2Q9\!vs%!#YM>!uH1!u@2!t/;!'~W$!t-M8f2Q9Af=!uWL!#[/Ff4O6Q9]!#Mt'!sK95!sK'!#Z=0!tk$4!s+$5!s+$6!s+$!#>v$0!#`F+!tv-!|_7!#ZL'A!#ZL8A!#ZL9f!#ZC&!#@w/8!wM0!w2$!sx2f!#[E2!#[&+!w/&0!w/+!yp1O9i3<2Q6!wv$<i3=2Q5!s2$=i3>2Q4!s2$>!sk$`!s+$c!s+$a!#t>/6i3?8qmm_leaki3@9qmm_pagesi3A7qmm_brki3B!s1$leni3C!sU$disti3D!sU$shiftn30!#t?+6113?13@13A13B13C13Di3E1qpB213Ei3F3SH'!s3$Fi3G3CK!s3%Gi3H3AP!s3%Hi3I3RG!s3%Ii3J2C!#6{$!$q^$M!#y6GN!#|\C,3HAQQ!+=,%I!+=,,!s:5Q1E!$?]$3{Q3Rg03?W!&bz$1O2p,1P!'~Q$!|@-J!sS+Q!%7G&f1O2S:<Q3\g03A;S:=!s`&!$}4&S:>!sh0!t7$B`!'Rc$1!tU$3P!#87$R!z}-g03DES:?!u2$!yj$!{5%B!t,$!#<<%112Jg03Ek!y_%!uO+f!$s#$!%A'2Q7^!$zN::<!t1'!&RM$!u=&2!u=&S:@!#8L'5!wI%Q:>Q7bQ7dQ!%@%'7f!{v$!t<&f!$~F<!vZ'6!}%'!t=&6!vT+f1Q!%?h4!w<-0!s^00!s^+Q7j!tR%!tJ&7!'\-,O2Q!u=%112Ri3K2A!#fb$K!uO$J!t-$r!s|,!#vL%S:A!t&+n!%&y/!$y&+8!$x[@!%1m$!xz$Bf1Q8;!$xND!%,m,!%0YW=Q!%1X'!'gq&2S:C!%:sO8E!sk$7Q12Q:CQ8CO3!%-n,!$wZEh!s+$!&7T$!%-T010f3!z&%!%-A&Rf2f!$4u%3\!s2'\f4!sG&!#:[3!%-K88FQ:AQ7r!#gb&3CNTp,4ROOM!#S/%W!t\$RpB013K!%+A78!$@i%!%?T3!x;%!x1%!%6[h5!w#,8=!w#$S:D!wjP7yQ8>Q!s[+!w]I!uV&!~J&f1!wK,Q7{!wE$!w<3!w6+f0!}&'7O2!|l,!%/Q$3!w$-!#GF$!%-kI3K!sq'!%-k%3GQ!%-k4f2!#={9f0Q!#6#+!#4T%1!#<M2f0O8i3L2A!#<C$Li3M2A!#<C$Mi3N2A!#:'$N!y0%i3O2A!#J`$O!#<M,5i3P7aq_livei3Q8aq_slotsi3R6aq_bigi3S9aq_carvedi3T4aq_P!#<;/5113P13Q13R13S13!wg%6O4O4i3U4GR!#;v%Ui3V2E!#CE$Vi3W2E!t^%W!#;IBo").
Qed.
End AGTQ.
