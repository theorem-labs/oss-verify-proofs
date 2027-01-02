(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WCreate2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc KInv MI_Inv MI_Kit MI_Arith MI_Geom MI_List MI_Ext MI_Shadow
  MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_Read MI_WFree2 MI_WGroup MI_WCreate MI_Cnt MI_TF2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WCreate2 () := KReplay.lz_vm "#%>pC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec;MI_WCreate26AG_TOP9top_factsC56Stdlib6ZArith6BinInt1Z3mulC9!tTm6M!s>$4UNIT!s~v:size_classI47Corelib7Numbers7BinNums1Z00!tJwget_stride!tJ,4Init5Logic3and00!w0<2leK!u%?2!sD=8positive03!sKG2!tm82eq!tl>3div!sC=add!sz9or00!taG1!t&=sub!v6@!sa=2lt!s}=pow!sC<6modulo!y:v;round_up_pgI!|evmeta00K!t${1K!xT19Datatypes6option02!#33vaptr!tHD1!tHv9mask_upt!xzrI_Inv4INVL!s~sTF23TF0!t}v2MRI!wJC0!{:wghdr00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#8c=N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!{Pv8s_groupsK!x0{!}Vw4optr!s~v6active!{4v5lhead!#?fw8get_head!v/ws_tick!#Ef~TOP8top_INV3I!#4mt5inv_R!#4Pr!t%,A!t%}M!t%}L!t%}G!t%}S!t%x6!t%$H00C!#FI68eq_ind_!#3uo!{j/3agG!}pv<m_set_maplen!t-v5meta0K!#Jp:1!#39~TOP7top_MR4!w\~t!t&{8agt_MR_m!#C4rCnt=c!t2$d_mask!#U5<6shiftrC4!sF&9micromega9SatDivModCZ_div_nonneg!s,&!sw<>pow_pos!sN&!#O|74True!#Pz=:pow!t6'!tgBmod!tg1!#JE;4list01I!sw5:ZM!s1';!tX%!wI$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!wj8!st13Op2!tg8!sp2!#S=<!vb%!t[F4!wl<8B!uJ&!sH6!{A-CZ!sT$Checker_sou!xI?bool00K!sFA1!t@A=!t@0C!{9<4find!~k<7testbit!#3P75Fals!#3Q>5ldiff!x7I6!#\7<!#8Rp:!#8R+;INVL_!#7R$!#<28or!w--5Lists4List2I!#=dv6m_prev!t$ynext!#?hw_mem!t#v:m_freeable!#Nmvm!#Bs|:m_last_idx!t+v;m_sizeclass!#GR73not!}&I5!tmv7m_avail!t%yfree!#Shq!#aD$tbit!~a83and01!w/86!#K[$!#6;<div_mo!sG==mod_pos_b!#8^?:comparison!#8d=!sL/2K!#D$<!#[Pj3Lib9LiaTuning9zify_done!#>hE6!#<`D!#?{F7!{LI!#=vE7!#oJ=N!#?q7!sg23C!w];3sn!zow7x_fresh!t%v6x_idl!#;W<2!tByzomb!~8wone5!u$ype!#CK>prod!#CK>!sF$1!yN=fs!#v><;le_gt_cases!uRo!#U9/one5_A!#5P79False_i!{Aq!tL5B!#{r9x!#vdw!#gD%1!yDyorph!#iIu6region!#iJw9s_!t+%s!#kRvrkin!#kRx6r_kindK!u'|3!u'v5r_!#Eex7s_slots!{=v5hos!t#x6sstart!u%wknown!#6X;4la!#=Fxbyte_of!#f%9x!#wGw2IB!#7Fz>!ve$_noshadow!zuwr_cells!t%v!$8:$!u/%!xw+N!xw+Nat1N2lt!#7Tv!tD%!#yxxs!uJ'!$$H%!$+F%;from_!s2%!#?U;2i!#zWv7!ue&!$+m/5empty!$&=/:gmap_!s>08fin_maps<!$&T$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!$+@5finmap!#7[xmetas!$0G0insert!vA4:map_!sB&!tYu<get!t[$_rec!zvwupd!t-$!uN46!y+$q!#75rKit;aptr_!$2d0!w%%decide!s:0:!s:%_rel!#Ef16Specif7sum!#f2$!s^'7tactics<f_equal_help!uV4@!{A&!x%%_eq!sHCne!#W/;sym!vFv@!zE&_!wj+!#9Fy9ag!y{%!#L>{9land31_id!#tTA!#UE6!#tT:!#ndD5Psatz!#XA7!sO82!tl<3nat!sEC1!u2N1!w0{:agt!$:-%!#9f;4andb!#<k;3eqb!$Is<le!sC>!s`Atb!{#~t!#H6v!s>$9hdr_havoc!$C%varea!#?xw7s_area!#CIws_next_r!#@Fw8s_secret!u0yreserve!u0xc!u0}5s_ct!#o9wc_init_don!#rJv@c_free!#@R$!$BAy<c!#o]$!#;ks!t-&B!t-/!$K'$!t4vG!t40are!t9}Bc!t3&!sK$shift!xiy!uA,!xiz!t20t!#uQxB!w_4s!#3Cx!$MQ$!~Byunmap_s!#IGr!s>$9c_bounce!v6w5c_seq!#<iu8brkstate!#<mw5c_brk!t#q!$H:%a!#8Xy>c_mmap!#3|$e!$Usv5usag!{Gp!#D43!t0t!u1&7c!t%%!$hIwctx!zCx=se!v0&_!#Xxq!w>/7agt!zQu!{S$=ia!u6&keys!u7~t_!$fyuTF28TF0_ctrl!#v1|!#~QsCnt=nest_ok!$@{$!zXxize_to!$yg$!t/o8MI_Arith@!$zo+!$1Z$!#QQ;8sub_diag!#4H{land63_!#MFr!wr%!u^-le!#W&M3!$AS'!v/&4Zdiv:!$P%$mu!$xQ=8mul_comm!$FeA2!$6]<eqb_neq!#WJ<negb!$XPz8CREATE636c63_ml!t6~!t6%:c63!%$o%!yz{3F63!u>~!u>%5c63_F!t5~!t5%7c63_MRg!#4#u<g!#H5%_idx!u?~!u?%;c63_nogro!$t%w@!t#$!uG/!t2u9pu!#b/%!$5$<!$Pw%_0_l!~P=!$@q$e!$A:G3!|4{!$4I$E!tt=mul_0_r!#lY77!#mg%!w+wadd!$+XxKit!#o/&!t2,!{^~!{^$8c63_rec5!#k@J4!$C,=3Pol!$[O-!%4853!x?=add!x?$!#Cbt=TF0_!#gC'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land31_id x : 0 <= x <= 31 -> Z.land x 31 = x.
Proof. intros. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land63_id x : 0 <= x <= 63 -> Z.land x 63 = x.
Proof. intros. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land52_id x : 0 <= x < 2 ^ 52 -> Z.land x (2 ^ 52 - 1) = x.
Proof. intros. change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma one5_A (A B E : Prop) : A -> ~ B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_B (A B E : Prop) : ~ A -> B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_E (A B E : Prop) : ~ A -> ~ B -> E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.

Lemma cell_read_shadow0 o : cell_read shadow0 o = Known 0.
Proof. unfold cell_read. cbn. rewrite !lookup_empty. reflexivity. Qed.

Lemma known_noshadow st rid o : s_shadow st !! rid = None -> known st (rid, o) 0.
Proof. intros H. unfold known, SHd, get_shadow. cbn. rewrite H. cbn. apply cell_read_shadow0. Qed.

Definition agG (sc : Z) (p : aptr) (cnt ai : Z) (r : meta) : meta :=
  m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
    (m_set_mem (Some p) (m_set_freed (mask_upto (cnt - 1) - mask_upto ai) (m_set_avail (mask_upto ai) r))))).

Definition agt (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z) : mstate :=
  let st0 := hdr_havoc p st in
  let st1 := set_usage sc (usage st0 sc + cnt) st0 in
  let st2 := upd_meta m (agG sc p cnt ai) st1 in
  let st3 := put_group p (Some m) ai st2 in
  add_slots m p (get_stride (get_meta_rec st3 m)) cnt st3.

Lemma ag_tail_eq {T} st sc m p cnt ai (k : mstate -> optr -> M T) :
  ag_tail full_lay st sc m p cnt ai k = k (agt st sc m p cnt ai) (Some m).
Proof. reflexivity. Qed.

Section AGT.
Variables (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
Let mr' := agG sc p cnt ai (MR st m).

Lemma agt_metas : s_metas st' = <[m := mr']> (s_metas st).
Proof. reflexivity. Qed.
Lemma agt_MR_m : MR st' m = mr'.
Proof. unfold MR, get_meta_rec. rewrite agt_metas, lookup_insert_eq. reflexivity. Qed.
Lemma agt_MR_other x : x <> m -> MR st' x = MR st x.
Proof. intros NE. unfold MR, get_meta_rec. rewrite agt_metas, lookup_insert_ne by congruence. reflexivity. Qed.
Lemma agt_groups : s_groups st' = <[p := mkGhdr (Some m) (Z.land ai 31)]> (s_groups st).
Proof. reflexivity. Qed.
Lemma agt_rec3 :
  get_meta_rec (put_group p (Some m) ai (upd_meta m (agG sc p cnt ai) (set_usage sc (usage (hdr_havoc p st) sc + cnt) (hdr_havoc p st)))) m = mr'.
Proof. unfold get_meta_rec. cbn -[agG get_meta_rec]. rewrite lookup_insert_eq. reflexivity. Qed.
Lemma agt_slots s : 0 <= cnt -> 0 < get_stride mr' ->
  s_slots st' !! s =
  if (fst s =? fst p)%N && (0 <=? snd s - snd p - UNIT) && ((snd s - snd p - UNIT) mod get_stride mr' =? 0) && ((snd s - snd p - UNIT) / get_stride mr' <? cnt)
  then Some (m, (snd s - snd p - UNIT) / get_stride mr') else s_slots st !! s.
Proof. intros Hc Hs. unfold st', agt. cbn zeta. rewrite agt_rec3. rewrite lookup_add_slots by assumption. reflexivity. Qed.
Lemma agt_shadow : s_shadow st' = s_shadow (hdr_havoc p st). Proof. reflexivity. Qed.
Lemma agt_regions : s_regions st' = s_regions st. Proof. reflexivity. Qed.
Lemma agt_areas : s_areas st' = s_areas st. Proof. reflexivity. Qed.
Lemma agt_next_rid : s_next_rid st' = s_next_rid st. Proof. reflexivity. Qed.
Lemma agt_tick : s_tick st' = s_tick st. Proof. reflexivity. Qed.
Lemma agt_secret : s_secret st' = s_secret st. Proof. reflexivity. Qed.
Lemma agt_reserved : s_reserved st' = s_reserved st. Proof. reflexivity. Qed.
Lemma agt_ctx : s_ctx st' = set_usage_map (<[sc := usage st sc + cnt]> (c_usage (s_ctx st))) (s_ctx st). Proof. reflexivity. Qed.
Lemma agt_usage sc0 : usage st' sc0 = usage st sc0 + (if sc0 =? sc then cnt else 0).
Proof.
  unfold usage at 1. unfold ctx. rewrite agt_ctx. cbn -[usage]. destruct (Z.eqb_spec sc0 sc) as [->|NE].
  - rewrite lookup_insert_eq. reflexivity.
  - rewrite lookup_insert_ne by congruence. unfold usage, ctx. lia.
Qed.
Lemma agt_active sc0 : active st' sc0 = active st sc0. Proof. reflexivity. Qed.
Lemma agt_get_head h : get_head st' h = get_head st h. Proof. destruct h; reflexivity. Qed.

Lemma agt_TF0 : TF0 st -> TF0 st'.
Proof. intros H. apply (TF0_ctrl (hdr_havoc p st)); [reflexivity| reflexivity|]. apply TF0_hdr_havoc. exact H. Qed.
Lemma agt_TW P : TW st P -> TW st' P.
Proof. intros H. apply (TW_ctrl (hdr_havoc p st)); [reflexivity| reflexivity|]. apply TW_hdr_havoc. exact H. Qed.
End AGT.

Section AG_TOP.
Variables (idle0 : list aptr) (st2 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m : aptr) (rid : N) (r : region) (sc cnt needed ai : Z).
Let X := mkX (m :: idle0) [] None (Some rid) None.
Let X' := mkX idle0 [] None None (Some m).
Hypothesis INV : INVL X st2 L BL LS.
Hypothesis Hr : s_regions st2 !! rid = Some r.
Hypothesis Kr : r_kind r = RKGroup.
Hypothesis Lr : r_len r = needed.
Hypothesis NS : s_shadow st2 !! rid = None.
Hypothesis GRP : grp_ok sc cnt needed = true.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hai : 0 <= ai <= cnt - 1.
Hypothesis Hai0 : sc = 0 -> ai = cnt - 1.
Hypothesis EMP : LS (LActive sc) = [].
Hypothesis TF : TF0 st2.
Hypothesis NIm : ~ In m idle0.
Let p : aptr := (rid, 0).
Let ml := Z.shiftr needed 12.
Let MC := fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c.
Let st3 := upd_ctx MC st2.
Let st4 := upd_meta m (m_set_maplen ml) st3.
Let st' := agt st4 sc m p cnt ai.
Let mr' := agG sc p cnt ai (m_set_maplen ml meta0).

Let IM := proj1 (proj2 (proj2 INV)).
Lemma top_MRm : MR st2 m = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.

Lemma top_INV3 : INVL X st3 L BL LS.
Proof. exact (INVL_mmap_counter X st2 L BL LS INV). Qed.

Lemma top_MR4 : MR st4 m = m_set_maplen ml meta0.
Proof. unfold st4, MR. rewrite get_meta_rec_upd_same. f_equal. exact top_MRm. Qed.

Lemma top_facts :
  let size := UNIT * size_class sc in
  let stride := get_stride mr' in
  1 <= cnt <= 32 /\ ml = needed / 4096 /\ 1 <= ml <= 256 /\ UNIT + stride * cnt <= ml * 4096
  /\ (stride <= size \/ 28 <= sc) /\ (cnt - 1 = 0 -> 27 <= sc) /\ stride * cnt < 2 ^ 20 /\ 16 <= stride /\ stride mod 16 = 0
  /\ ml * 4096 = round_up_pg needed /\ 0 < needed
  /\ mr' = mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml.
Proof.
  unfold ml in *. pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G.
  destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  assert (Emr : mr' = mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml).
  {
    transitivity (mkMeta None None (Some p) (mask_upto ai) (mask_upto (cnt - 1) - mask_upto ai) (Z.land (cnt - 1) 31) 1 (Z.land sc 63)
                          (Z.land (Z.shiftr needed 12) (2 ^ 52 - 1))); [reflexivity|].
    rewrite land31_id by lia. rewrite land63_id by lia. rewrite land52_id by lia. reflexivity. }
  assert (Es : get_stride mr' = (if (cnt - 1 =? 0) && negb (ml =? 0) then ml * 4096 - UNIT else UNIT * size_class sc)).
  { rewrite Emr. reflexivity. }
  cbn zeta. unfold ml in *.
  assert (RU : needed / 4096 * 4096 = round_up_pg needed).
  { destruct (round_up_pg_spec needed) as [A B]. pose proof (Z.div_mod needed 4096 ltac:(lia)). rewrite G2 in H.
    pose proof (Z.div_mod (round_up_pg needed) 4096 ltac:(lia)). rewrite B in H0. nia. }
  rewrite Es. repeat split; try assumption; try lia.
Qed.

Theorem ag_top_ok :
  INVL X' st' L BL LS /\ TF0 st' /\ MR st' m = mr'
  /\ s_groups st' !! p = Some (mkGhdr (Some m) ai)
  /\ (forall sc0, active st' sc0 = active st2 sc0) /\ (forall h, get_head st' h = get_head st2 h)
  /\ s_tick st' = s_tick st2.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate2 ()) [] "#'oxp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001YS10g0026S11g003NS12p,2scO1O2S13g004lS14g005JS15p,3mr'O1Q!s9$6hS16Q16g007CS17g007_S18g008=S19O1p,3cntO2S1:Q17!s4%Q!sG%bS1;Q!s%09O1O1S1<!s,%=O1S1>O1S1?O2S1@O2S1A!t;%9GS1BQ14p,2mlg009aS1Cp,6neededQ18Q!t%3!s%%>O1!t&%D!s/%!s3%EO2S1FO3S1GQ!uE$Q17!sj$!u6$2mlO2S1H!u5$2ml!s@$DO1S1IO2S1JO2S1K!s[%g00:>S1LQ11Q10f0!us,MO2Q10!sf&!t>$NO2!uB%:[S1OQ17f0f!w9$P!tL';Q1;g00;5S1QQ1Q!v=+RO1S1S!s2%T!wr%2S1U!sv$Q!v5$g00;ZS1V!w5+!sb%2S1Wg00<7S1XO3S1Y!t8'!t,%;!t3/Z!v;'[!t0+\pB1000S1]!u/%<US1^Q1Mg00=1S1_!u''!sh&`!wM-Q!s?/a!s,%bO1S1!t#$d!u1&!t[%!xe$ef0O2S1f!uI/=NS1gf0Q1eO2Q1XO3!sC+Q1Ng00=nS1h!xs+O1O3S1i!sJ$^Q1X!s?,2S1jQ1Bg00?MS1k!{8%g00@gg00BAS1lg00BcS1mO1Q1lQ1mO1g00D;S1nQ1mp,1pO2S1og00D]S1pp,2aiO1Q1VQ1pQ1WO1S1qQ!s>+O2S1rQ1W!yh-sc!ym%9S1sO3S1!y9$uO2S1vO2!s$3i206stridepB2120i214siz!s4%1!uV$A!s+$!z{%!zI&Q!zD'Q!}j,!zM,wO2Q1NO2S1x!sU$O!sX$!~;-3O2Q1UO2S1y!sG$]!vf'wQ1!v`$z!t5'e!s^-O2S1{!w\-g!sz0eO2S1|!x$$S1}Q1vO2S1~O2S20O2S21O2S22O2S23O2S24O2S25O2S2!#3g%F:S27p,2X'p,3st'p,1Lp,2BLp,2LSO5S28!sO%GRS29!sJ%O1!t\'kg00HiS2:!sc+mO2!tj&3S2;!sN%g00J?S2<g00JaS2=!xg$L;S2>Q1mQ2=g00LOS2?Q1mg00Lcg00MAS2@g00M_S2A!zg%N8S2BO4S2Cg00NQQ2@Q2Ag0!u\$DQ14Q2Bg00OPS2EO6S2FQ2=O4S2Gg00OnS2H!t:$CQ!s?+Ip,1pg00PGS2J!uO'O6Q1n!ta%QcS2KQ!z['mO2S2L!z;%2S2MO2S2NO3S2O!uZ$4!u]%S=S2Pg00TUS2Q!sz%f0O2Q!s3&2!}6$2RO3i223sc0pB1122S2S!w&%UoS2TQ1BQ!sk$WJS2U!sk/U!sk,O3S2Vi231h!si$3S2W!s^$@g00XfS2X!wp+!s1&2!}p$2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_f0Q1AQ!y2$Q1GQ25Q!s:%!s1$!{n%24!s:&!s1$16Q1xQ23!s:&!s1$16Q1yQ22!s:&!s1$!{T%21!s:&!s1$16Q1zQ20!s:&!s1$16Q1{Q1~!s:&!s1$16Q!{?$!s:&!s1$16Q1iQ1u!s:&!s1$16Q1jQ1t!s:&jQ1tg00Z@Q27p,1!u}%3!{F5`f0Q2`!wG%[h!sP1O3S2a!sA%]CS2b!s@%!{f$g00^^!sT/2LSO3S2c!sB%`9!s>/2S2d!s>%aT!sZ6e!sB%bo!sB0B!tM$fg00dJ!s;/2S2gO2S2hO2S2!zL$jO2S2kO2S2l!us%2aQ2lQ16Q!u%-2k!sB&!s9016Q2cQ2j!sB&!s1$16Q2dQ2i!s:&!s1$16Q2eQ2h!s:&!s1$16Q2fQ2g!s:&fQ2gg00efS2m!~y%fDS2n!#7@%1p!#6#$!|Q$Q!#38%4!|h'oO5S2pQ1k!#3]$f0!#3K&i241mpB0124Q!s}'g`S2q!#@3&i@O2S2r!sa+Q!t@9f0O5S2s!sD:Q2rO5S2tO3!t9%g00jYS2u!sv$tO2Q2og00k3S2vO!#5P%Q2p!tr'eQ2:g00lZ!uJ'!t/%m!t32O6S2w!ug%g00n6!sTCO6Q2;eQ2;g00oW!tv%1Wp,3HaiQ2uQ14g0118!#C#3ZO1S2xO1S2yO2S2zO2Q!#C]+Q2zO3S2{eS2|Q2{g01!#=[,!#A{$2}Q17!#=r0!s7%!sE$!s1'FO2!#@H$!#@N%2~g012IQ1`Q1cO2S30!#>`$Q1`!s[,cO2!s<'d!sf231!sK'`O2S32g0131S33g013M!s|%f1!wf$000i252Ha!wr$5S34Q32Q33!sf'!t$/!sF$5g0141!#;|336!sX'!#<Y,!s9'!sG$7!s4'|O2S38!t~19p-0p-0Q14!wP%4bS3:g015BS3;O1g015nS3<Q!s3&6NS3=Q14Q!s+$g016lS3>Q14f2O2S3?f2g017JS3@Q14O1O4S3Af1Q!s5-Bg017hS3C!s8$g018FS3Dg018jS3E!s;'9US3Fg01:4S3GQ3Gg01:TS3Hg01;4S3IQ!sQ&Q3FQ!sG$Q!sB%XS3J!sB7f4O6S3Kg01<<S3L!se:<`S3M!uN%=KS3N!v4$9O2S3Og01=nS3Pg01>US3Q!sA$?O2S3RO4g01?8S3SO7S3TO7Q1lQ3GO1Q3D!t77Q!u59Q!te9Q!t`$Q!t@&XO2S3UQ3PQ!tl&<O2S3VO4Q!tL%WQ!uv:5O6S3XO7S3Y!tm,!t?>g01?XS3Z!tJ$O!tM'!#JK'3[O3S3\!tW$!sA+!#JI$RO1O1S3]O1S3^O2S3_!tl+`O8O8g01@;!tG,HO2S3ag01@]f0f2Q2ug01AOS3bg01AoS3!||$BQ!s6$BOf0f2O2Q3cO3dg01C;!v5%f1O3O4S3di264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!};$9i2:4__x2!s4$:i2;4__p!sB%;i2<4__p!sB%<!|D/Q16f2Q17f0!y$&e!#Kz+X!{~%ff4O2S3g!s:$Vf2!vh/hQ!vE%i!}O/!~S$9!s+$:!s+$;!s+$<f0Q1^p,2sc!#MX+2x!#NN%3jO2S3kQ1:!#75%3cntfzp,3HscO6i2=7__arith!us$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B6heq_ml!s6$BO4!#LL+!v:$VQ1qf0O2!vG%!v3&!uo$l!s6,0O2S3m!s6$4Q3m!x^+CZS3nf3f1!xa&S3oQ17f2!#F@&3p!vS/i2C1i!vF$C!sq2Q3nf2!sl-q!sl$Q1WO2S3r!w?4!se-3o!sh,3!z9+g01D;S3s!s`2!sf316!wt%ai!uX%t!y<&!tE$uO2S3vQ3q!s_93m!sS$!u`&O2S3wQ3o!sR1BQ14f0g01DXQ!#Pe13xO3!#P:2D5freed!wo$Di2E5avai!w~%E!wR+!sl1y!s>-rO2S3z!vx5!sX,!w$-{Q!wb1!u%%S3|!sf7r!s_-}Q!wW7S3~!wZ-{!sb0!w['Q!wV=S40!se'vQ3}!sA11!sA'wQ3{!sA1!#?Z%Q1rQ3xO3S43O2S44O2S45O2S46O2S47O2S48O2S49!#Dr$3yQ49!x2$zQ48!s:&!s1$16Q3|Q47!s:&!s1$16Q3~Q46!s:&!s1$16Q40Q4!#L#%!s1%16Q41Q4!#L#%!s1%16Q42Q4!#L#%!s1&|Q2{Q2}Q2~Q30Q31Q34Q35Q36Q39!#4c+3:Q3;O1Q!#=r%Q3BQ!#=&%!#:U;!#:>EeO2S4:Q3PQ3O!#8E&4;!#;WZWQ3KO7S4<!#:QGQ3Og01E7Q3U!tI&O8O8Q3aQ3!{Z%6!#8Q$!#8H$!#8@$!#88$!#80$!#7w,f!w\$ff!x]$=g01E^S4>f2Q1X!#Cw0!#7N4f0Q3k!#7H%!#Bp'f{!#7'%!#64$=!#6m$!#6b$!#6W$!#6L$!#6B$Q4>!#Cm/XO2g01F:!#Mn$!#X3&3!#R{$!#Oq0!#HQ+2ai!sh%fhg01G]S4?!{3$m!sI&mO3g01H7S4@!s;+5idle0O3S4AQ2u!#V1'O3!#K{$Q1s!#Kg%2Pg01HNS4Bf0!#^G+O3i2F3mr'!vn$FQ2uQ2P!sC+2S4C!sb%Q4BQ1s!s^/e!ty&iO6!t98IhS4D!t91!t2&!sz,D!szRKBS4E!sz%o!su+!u%&o!#?Z$2PQ4E!s}&o!sx@14g01L[S4F!sx%!#=u%!s}-!#Au-!#3\%4F!t&&!sT'!t/<7Q1Xg01N9S4Gf0O1O2!t#'!~KB!~N`!#E}V[!~Z2H!}y&I!~bD!#EnHQ!#F|%!t0,JO8S4K!~GPB012<S4L!#CL1!w-$!wR%f0O2S4Mf2O2S4NQ3gQ3f!~P%S4O!~Y;!s+$<S4P!~b$Q1J!#fM+p+01Q!#Bg&S4Q!~eH!#<f$4G!y<$S4RO2!y7<6!y:+OUS4S!y:%Q17Q!s2%Q3^O2!yKL!yHs4HQ!#M,F!#85-!z9W!y/%\!y/&Q3`!#8O]6Q4MQ3eO2Q4=!#A9+3hO2Q3i!#8QL!#XX%+01Y!#8OO!t@+4S!xk&T!x=&T!x9&!xxC!#GH&4U!#tJ$ai!xy&!xvK!xs;!#UT$?!#U'/4V!y0[J!#=hB!xB$!#Q<$!#RO$!#s2%2S4WQ3[O3S4X!#>+&7S4!#3K+4Y!xiI!x`,!#H@%Q1Vf!#7:+2S4ZO2!#O7$3lQ17f1!xu$!#Z</!xl&!#w{&!#<k&HaiO3!x^K!wo/T!xP@!#9d%Q3S4[!#9d$XO3Q!#^[&!xW%1!#9s$!tp%012Fp,4Hai0!#9p&[!ym&\!sc5T!s_'!tO<!#mC$!za+[!#3t&^!s2&Q3jO2S4]!zq&G!ts%I!ve'!tQ'!#;p'QQ3]O1O1S4^O3S4_!sK-S!uW+g01RRS4`!s@'G!s@+S4aO1S4b!#LU$!#>V&?!ts/!#zF%Q3kO2Q1J!tV-!#C0$!tG%c!s<$YQ!t3'!#}%%!t1$dO1S4e!u9$!#6=Y!|3\3K!|3A4W!#Y},IO2!#;`'f!#\y[!}NEg01RkS4g!tF&3j!tF+O7S4h!#7pB4hQ4f!#7F^!#Yh$!ym/3lQ1^f!z;%O2S4!#}u$6Q3fQ1^f2!s>&Q17f3!s\&!#7lC1H!#=S$,2sc!#=X-!#7kGO3!|84\!|4&\!|0&j!|0&R!|+5\!zR&k!s:-T!zJ&l!z`+!sa$!s:$mO1S4n!{i%!#>dESRS4o!}n'!s=,TmS4p!s=-!#Z'/VHS4qQ4of2!#U@-4r!#U@7!se2Q4qQ4p!s`2s!#Y|$4Sf3!#FQ$!sk=4r!sn03O1!#UMF!yA%Q!#Yn&!#5n%2S4tO2Q4s!sQ/O!#Xv'!#3G$g01W`S4uQ!#XQ$!#XF$!#Wd$!#W1$40Q4!sr$vO2S4wO2S4x!~{]!#B:D4J!#AvM4J!|h[3mQ4=!#Fk'!#@pD!#[C,P!#RBPuQ3zQ4x!vPK!#?rA!s1%>Q14!#Tc$yf3!#@/+O4S4z!#X,`U!#?o,OQ4WO3!#6e'{Q!#l^v!#lS-aO2S4|!t?+}Q3XO7S4~!x^,{!x^Ki2G4__x!#QO$G!#6V34!#4Y%1V!$9%$!~}-!vv$50f4O2S5!#u='Vf2f3!#6KCG!yM=Q1qfL!#M0&!yPL|Q4wf!s1%~Q4vf>Q4u!}I%f:f6O4!s$'!}f$!}x-!#4A1!#c@552!#4~J!#c=-53Q!#gn@52!s_0!#4kI3vQ53!#4U8e!w_+Q4o!#CT$54!wu-Q4p!s<&5!#7s3Q4qQ54!u4-6!ujK55!s\-7!#7f%T!#7b@56!sf0!#7^UTO2S58O2Q57!v':!#;894!$9R$!$9y%f1O!$:T$1Q12Q4[f!$C+$!#>T$Q1T!s9'!#<x0S!s]%!$>R%!#EW-2!s>&O!{t%[Q4[f2!#Mx&100!#~z$0!tH+L!ss+!#J{'59O2S5:Q1d!#9s&!uU%012FQ3kg01X;S5;Q!$?1&!#=]&!uH'0O!$<?,!s@$Y!tt$eQ1\!st'S5<!tW,!sW$L!$>q,O2S5=O2!tP-0124Q4uQ!$=5$!sc-!#bp'5=O2S5>!$=E$5?!#;=Bg01XWS5@!$'$15A!vl,1E!vh+!#HH$!sP+L!tJ$EQ1FO2Q1g!sj3BO2!#Kv&S5Cg01Y8S5D!sL/!#yH$Y_g01Z!sY$E!$'C&EO2eO3S5F!|C,5B!#C%$5B!sE$O2S5Gg01ZkS5Hg01[GS5I!tQ3JeS5KQ5JQ5@!$&|35L!uZ-e!uZ0!sR0!u\%eQ1C!si3O2Q1|!u[/MQ5D!sK1Q!uI,e!uI&N!|N$8!s=$|!sn&S5OQ5HQ5I!tt5PeS5QQ5P!#8X0!#<`;!#<[,4O2S5Rf2!#Ud,5Sf1Q4yO4!#<`Ag01\f!#;`UOQ3Pg01]JS5TQ!#Ln%!#;n$Q!{8+UO3S5!$%M&!#nxGTO2Q3PQ!$&&'O7S5WQ!#nw\!$&e86O6S5X!#NV,5W!#C0OGi2H4__x4!s4$H!#=V64!~|%f0Q10f1f!xg$Y!#59&!#=B$!{V+!x,%Zf5O2!s\&2Q10f3f4!#5l+f5O!#=uHH!#={4!$UE&Q1!$4#-p+01!#D[&!u_%=Q1yei2I2H!$#N$Ii2J2H!#Y2$Ji2K2H!$$0$Ki2L2H1!s2$Li2M2H0!s2$Mi2N1H!s1$N!#>|D5<Q5?Q1YQ4u!#6$$!#je~Q!#iqNg01]m!{yWg01^QS5[!#uR,6!#IyQB012<S5\!ue0!#ir$1BQ14!#uT$!#=M=!#j&65]!#j&8S!#CxO!#c/@5AQ5CQ5FQ5GQ!#7/%LQ5MQ5NQ5OQ!#5-&!x1>!#4}$!#4n$f1Q3A!#4iC!wUBZ!vY$|!#b~$5^Q!w^/S5_!x~D!s=9!s_/!#5#E[!#5#%!#p8'5`O8!#Kqw[Q3PQ!#Kf'Q3K!#\f_XO7S5a!#5w+`O8!s$%!{2S!#r<0!#C;$Z!#cv,Q3h!s4&7Q1[f!#C<,!#rh/3O2f!#H#%50f6!#5m%[f4!#5k3!{uD!{r&@!#gM'scf<p+01Mp+01a!{z&8!{z%Q1\ei2O2H!#SV$O!s+$I!s+$J!s+$K!s+$L!s+$M!|PAO4!$D`$!#Ss]!#SGa!#=A$!#SA%Q4gg01_8!zl-`O2g01_[Q1bO1O3S5b!ye'!#XDB~!{|I!tO'g01`9S5c!x}$X!}Y$!t_$Q!t@+!#=#P!#<q6^Q10!#SF$Q1dO2Q51!s:&2Q1LQ1Vf3!#HL-d!s3,!sW&!#<[E!#sk3!#<N1B!#6_N!#S0$sfjO6i2P2_!#?>$PQ4j!#K3-!#P]%e!#MY,\!#MU0\!#?C&4l!s+$n!#M-&\!#M&35eQ1LQ4T!v#/fO2S5g!#Lz1!#cSAe!#LC%O!$6i'g!#LU'!$fJ&O2S5h!uI$FQ!#Mb1!s>&4!|#N1!#G=@4y!#G3-!#]1'5Rf4!#]#-!|[D!#a<Z!#\DE4:!|j4!s[FW!|,/!tSb4g!#H7+!sr`4W!#<K1i!#36C!$9DZ4}Q5XO7S5j!sg,!sP:;Q5i!vG%!#:XQ!#3T$!#IM93mQ37Q5!#9`/!#O^$f3!{e'f3!#:q+e!s=%!#Ia&7O2S5kf8!s:,ef5O2S5l!sa&6!|;&!#:t=!#IsM!#S+,|!$:h-1fpfxf|!#4M%:!#4MFQ1s!~]$!~Q+5e!~M/5e!~I/!#36-4u!#U,%1XO2S5m!#3%,X!$rI,!#E5@!~K4!}{%!}w,!#fEE!z^'!xw;Q5mf0!v%H!$8X%!uF$n!#cf$!uN31!v&,!xl+g01`\S5oQ2@Q14p,1pO3S5p!ve0p!sa1!#~12BQ2<!$t^%1a9S5qp,2X'O1Q2LO3S5rQ16Q4_!sN-Q!sI,5qp,1X!#=o$sO!#}</!s_&cQ5sO2Q2u!sd+2LO2!#vB$!sI&k!sI$!#`{1!sV,!$>f+5tQ1mQ4@Q1mf0g01bTS5u!tY&O3!y+$!uF$!$@-$f!td$v!sV&1!$@T,5wO2!#Z]&!s@$1mO3S5xO1S5yg01cnQ5vQ5wf0O3Q5x!vP$!sy$!tM-!su,Q3si2Q2Hx!|8$Qi2R1x!u}$RQ4Ap,3NImf0O!$V+$Qf2f0f1O7!s4$NQ5ye!xZ%!ts&Q5u!vo'Q5yO2e!s\%!su&2uQ3!wq+dH!sP&2!s>-Q3:!vK&!xU1!$/-&4tO2g01ebS5zQ4rQ4sQ3!s%$!xt0g:S5{!xQ'1ng01hTS5|!yz%O2S5}g01i4S5~!s9%g01iTS60!zC06!#^<$L!z>'S62!#c1%!#x{%O2S63O4O2O3O5!#42,C!yZ&!u'+3uO2S64g01j1f1!$4o%!#W}%!s5,!$SV%!#@F%OQ3p!s:+2O2Q5zQ!$QN53!#i&&!$PF-!s;+!v93!zI'Q1nQ5}Q!uu'Q!ua%!uV%5e!#Z%$!uO'f0Q17f3!tu&g01jV!tW74!#kC&65!tZ0!s>,6!tWU4!tW,S67f7f4!#X_M!#JIt!$7[$!#?V'S6!#?UC!#P=,!sH;!#=KDJQ68!#=K&!#IuSB012<S6!v941P!z[$l!#PP'Z!#PP$6Q5!x_%!wC%!#<UK!#YN&6:!#PZ%7f:Q1WO2!#YU&aif:f6f9!#PZ0!#9K@O2Q66f@f5!$J,~!$J,:4J!#V/0!$HYV!$HV23m!~&$!$H8B!va+;!$_9$6;!#TA$;f:!#MTNS6<f8!v[CQ69Q!w{'!t6&!wt%;f7!t=+!wtJf0O4i2S2Hf!uu$SQ4`Q66O1eQ67Q5;!~\4!#<@'<Q1mp-0f0Q3sQ33i2T1on10112T000210!s#$i2U1!#9G$US6=Q5H!#3EA5!#3E&f0O6Q3sg01l5S6>Q3sf0O2S6!u;%L!sy$M!t{$7O1eS6@O6!#:~$!#Nm$!#7+%3O2g01lTQ65Q66Q67Q65fHf5Q6<f0O3Q17f5!#7t&!#4U_!#o3/?f3!#a?13Q4yO4O4f3!#oQ%1O2S6!#aRc!#nh$SO2S6B!#n//!#Mj`VQ4gQ6B!srK!$,h[5!#FI+!#o,/X!#67^!#6437!$k4%1^!$,5$!~3$ff5O2f7!#6&R!{T&kf<!yL$!~A%6f8!}&O!s+$M!t{$5!{#$5O1ef;!#;oR!zCC!z8&2Q5RO4!#vCH!#<9C4g!#<9-C!y0Z5X!#T6C!$56'5U!#io$6D!tE+E!zQ~!|a'Z!$Dp'!#v{:7O6S6F!tY/!tB96CQ6E!#>IYH!{>@4Q1^!#aO&6f5!#vo$5dO!#w:/5O2S6Gf7!s:&^!#>c$Q17f4Q1Vf5!#ae-!#>yMH!#;A6Q1Xf:!#>|'3cntf:!#7,$!#?&+9!|0GO2Q!#7v0n2001000010211000!s'$!sS$TQ5zQ3{Q3}!#Ga4!#Jo-!#9k>!#J7%H!#F5&IO5eQ5zQ52Q5!#H`&!s;$i2V2Hi!tf$V!s+$!$2|'mQ58O2S6J!s^$6Q57!s^-!#K/-!#ba;m!u0<1m!%?F%6Kg01n3S6L!xo'!$Js$m!$E%'3!#dr&BQ1mf2!uh915f3!$b4$O2O4!#ZD$012C!xn'i2W1s!t|$W!s?$FQ1mQ6K!#>L-!tn,!#=k'1mf1!#=M'Q6>Q!tt/6!#pC$mf3!wK<!t]&S6M!t`/f0O!#}D$Ni2X2Hs!s>$X!s+$W!te&!t60J!uq+!sn1!wI-W!wI<!#>s$!$]2'Q1B!#RB&p,2LSg01nMS6N!$7T+!#RZ+!$X-/!sp+!#Gs$3EMP!s?$P!t1,T!t,5Q6N!#i{$!s|4!$XK@4bQ!$8o'5pQ1XO3S6!$OS$!yg$2@O1g01ohS6P!#Tm$Q1nQ2@Q61!yl%Q!sR1Q6P!z;+l!s8$O3S6R!sK,!xp+!sr%!$oJ&S6SQ6Lg021BS6TQ6T!sX,6TO1Q2>!tC$TQ2?!%JH$Q2DQ6TO4S6UQ2H!s:3VQ61g022^S6W!%AU&!%J&$6T!#D9$!u_$Y!t4%g024;S6Zg025VS6[f0O1g0270S6\O3S6]!vB,10Q4G!$;A$EO2S6^Q1hg028KS6_!xg$1S6`!#c}%!z^$5:O2Q6^!#5y$O2i2Y1r!x>$Y!s9'!#6r&4a!vD<oO3S6!sE7!w0+!vd'b!wU<!x-'O3S6c!sL6!wV'!wz'd!|&$m!|6$!|3'!s8+!se+5|!s5$4O2S6eO1S6fQ!%Om$6eQ2?!%Nb+6eO4S6gQ!%Nv-!s:%h!%Nv$29dS6i!wr2eQ5~!t-%f2f1!#6`&jQ16g02;?!sT%f0f!s=$!$V_&2@Q!#Zx&f0O3S6lQ6!uH$!u,%!$d++4S!%F6&3f2O2S6n!#5W$S6o!x_'mp,1p!#3|,lg02<XQ6n!#HR$pO4O3S6q!sU$7!#5{2!$A^%!s0$!#;o-!sN$pQ15Q6nO1S6rO2S6s!#<S%6!$b\%3O1Q4[!sH&tO2Q1^Q6t!$Ye$6uO!$C^,6r!#u^+6t!t3$3Q16!#51-g02>2S6v!uc%!#6D0V!~V$8!%]m+O2O!vW$!t0+g02?KS6wf0Q3^O2f!t-&3mQ1^f0!$[8%!{C%Z2v!$NO$Z!tp%!tA?`O2O!t&$iS6xQ1CQ1V!sA&!#gD&!x,%yO2!#g6%!w:$zQ1X!uY+!uHA!w8%4Q6xQ6z!s8-3!wv'XQ6z!vy&zQ1_Q1`!$?H%!s$,S6{!s71i2[3bp!%L2$[O2i2\2ip!s4$\O2i2]2!sB&]!s]1!#8'%!$fL$4e!u4$O!s+$Q!s+$R!s+$SQ6LQ!#5V'!#4N$!#4,/NQ6`O3S6|!z-05eQ5=!t|%}Q1N!tB0!#3n4d!s|$a!s+$b!s+$!~n$!~PD!}/$Q!|v%!|[%!|7%!{f+6}Q!{-0!$<&$!z|$!zq$!vi3!vb'!v\'!vV5Q!$JP4!vZV!vL2!$L4%!vP%!vM@!s8$4!$<L&!wK+X!#;n%!%70$!#6E+1nQ2@p,3ridO2S70Q70O3S71!sM3l!s-0O3S72!sI,!#Y#/!#8$+73!uU0!#;a66UQ6V!tM%Q!#;=-S74Q6!$O\%!v/21L!#q_'5>!v'&S75!v-/S76O2S77O2S78O2S79O2S7:!#XBBQ5\Q5]Q!$~_I4uQ6~Q7:Q5nQ4uQ71Q79!#pa%!vI$70O2!s?$2Q78!s?/!vb'!sD%3Q77Q5tg02ADQ6TQ76p,1rQ4u!vN/74!#>F$p,1r!~k+BQ6ZQ6[!s:$1Q6\O3S7;!xa-NQ1hQ6_!sF%O1O3Q75O2S7<O2p,2H!t2$7;Q7<p,2KrQ2m!$Ob04!sq2f0!sj+i2^1z!w1$^!$ut4!$qo$!%/Q%!%0R04R!%eq&!#z1$!sU/!#{&&!#sj%iQ75fo!t+5Q1W!#F-&!t&2T!t&+j!t&'!sS%!t$-!$-#O!#Vo;5Sf!$@G2!#]}&!w#$=!$,zG!$6-?c!t'$OQ5VO3Q3P!$6?&V!$7X&EO2O3S7>!#]I~!#Uv-R!#Uv+!#U[0!u<E!uB&UQ3OO3Q!$PD'!s=%6D!$8S%!u]%!uG+!#V;Vi2_4__x5!s4$_!s+$!$N\4!$e:$Lf0Q!$NV$0f3!$Vk%Q16Q6G!$?J'!#3o%f2!sL+LQ1Vf!%8W/!#AX00f5!sq&!#VOK_!#VU$!$+#-2ml!$9J3Q11p+01O!#_\SNQ75eO!$O=$N!~j+p,2LrO!$f#,!$f,+!#:Ha!#77'!#:<:e!$,e%!$wF'4n!t?T!#LD+R!#L@$7?Q!#L/1gO2S7@Q7?!tX=!tK$!#>P$!#?=u7@!#?=0Q4\!#?;_!$yN=!#Z-&17f0Q59!uR$!#E;:63g02A^S7A!~-$1XO!$iW/!#6O%!sy2=O2O2g02C4!s{&!sr&HQ7AO2S7Bp,2NSO!$Xd$!#[m3!sj%f!te=7B!tX6!ud/!wE%2@!vy&5p!}J%^!$CW$5pQ2y!vA%Q!#OF+4Q2@O2S7CO1S7DQ2>Q14Q7CQ2?!sB$BQ2EQ7CO4S7EQ2H!s:3Ff3g02D[S7Gg02F6!un+O2!#ON&7CQ5~!t6%!#ON+Q6>g02GTf2!%uJ&3O1!#D@$2<g02H0S7H!#A5'7H!#Up/7HO4S7I!#Up/7HO4!#AT$g02ILS7!%q<$!tT%2<Q!st$1BQ!uY/7EQ7Ff5Q!u2$JhS7KQ7HQ7Hg02KCS7L!s[$g02K_S7Mf0O5!uI74f3O4O2S7N!#<U%Tf0Q1l!sb$!x]%6!tF94Q7GQ!tA'Q!t<&Q7M!sc'!t=93f!$%y%Q5;!uC7g02M:Q7Eg02MMS7O!ww1O2O6Q7D!t_%f0!t'35f4!uB%P!uB2!y3$Qg02Me!sQ$!y2,O3S7Rg02NCS7S!s<0T!yE/O3S7UQ!t]-O3S7Vg02NZS7W!s<0Xg02O:S7Y!s<0Zg02OQS7[!s<0\g02OiS7]!s<0^Q2Bg02P@S7_!s?0`Q7Cf5O=!wY+7QQ7N!vj+7Q!vp$<Q7C!#z],!#zX4!v9$UQ5HQ7P!#c\'!#9O$Ni2`2Hc!s2$`!s+%!#4S%`i2a2Ho!s2$ai2b2tk!s2$bi2c1v!s1$c!w:%!#CQ2!#Y`-1kO4S7ag02PYS7!%xk$'!zc$R4S7cQ1!sa$!sG$RHS7d!s7+Q7W!sl1O4S7ep,1mf0Q7!%y\'O7!#D[+m!s]$!sz,Q!sV%Q2p!sW'4O1O7S7fQ7a!vo$af0!sW71s!t00S7gO3i2d1g!t8$d!t8>!%y/&2Rd!sf%!%TX%2S7h!sz2i!tS+!sp8!%zx:g02TD!t;/O1!s|&3S7j!t=&5S7kf0O7Q7g!v=&dg02U`!vp$!wd,O3S7lQ7S!s70m!#^T-O3S7n!{m$!s7-o!wb/O3S7pQ7Y!s70qQ7[!s70rQ7]!s70sg02V8S7tQ7_Q1mQ7t!s?&u!u~$!v/57kQ7iO7S7vQ7gQ1mg02WWQ!#j@$0!$?%%7wg02W!#n?$!$CC$mO1Q7t!sG&6O2g02XCS7xQ7wQ4`Q7wO1O2Q7xQ5xQ5y!#9\%1k!#7o$!tQ+!#a]-!{7%yf2Q7vO6!sM0!s<%gO6O3f!%CX$mf2!ti'z!$@U0!t8:7yf0!t#80!t#&i2e2k!}?%eQ2m!sk+1n!sR$kO2S7{!s<,!t4+f0!sx2!vs%gO6S7|!#6;&!sw51sO2!st6Q7{f0!s\'g02XcQ1k!sa1!s--7!~z$!&$~%!sJ%!#>O$!sH'!$Ae'!&&H/sQ1s!t2&4fmQ2oQ!&%V,!sz$O3eO8Q7|g02Y@S7}!y_$lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ!yr&!}<+!~J&O?!w54!v;%vO6Q!s{Ki!zc&O?O6f3f0!#xA%Uf0O1!z$$zO1!v}/!xM23Q7iO6S7~!x%Gf4!x{&!wF%S80!t$A!#3}+6S81Q!sU181!xN7!t?5!sk-!xi,!$JF&!so%O2!tK6gO6g02YbS82!weVf3Q1s!|Y%!s5%O3S83g02ZDS84!s<'4f0O!#w<&!&1k$3Q!$5~$2!#uU$S85i2f3HeqpB212!$8-$NQ4`Q83O1eS86OAO6Q7~Q!tt[7hQ!sk&!uy5vO6!s~Li!sv'k!sv&i2g2NE!u#$gf0O1i2h1nn200112W!$#'$12U1112!%y4$!#{-$eO?Q7bQ7jO1g02Z`p!#9#7!#?=%aQ7fQ7gO3eQ7bQ2w!sZ$\D!#;x$!#9}&!&2`7!sd&!#=m'!sl$S87eQ87!#LD12G!#7|%2=!s2$d!s2-!#>$,2=O4O4S88p,1pQ2KQ2LQ6w!#;C$3^O2S89O2S8:Q!&AL%!#=h$8;Q2G!z~$G!#=h'!t&%!so'M!sW'!#<l$8<!#;^&!#^[&2aiQ1!y[$!tx2!tY/f0O2S8=!tK0Q!sr+^!{u$GQ8<O2Q89g02]fS8>!#=P%!$5#Q14g02_HS8?Q3;g02_hg02`TS8@!sA%a=S8!&ER$2afS8BQ!s%-g02bES8CO1O1S8!&RV&2Q!sb$Q!s]$Q8DO2!s1'CO2O3O3g02bdO2S8EQ!tD$Q8E!#^e&!#Zd$!$em85!$em5!s+%7=!$es-!$f>-!$6~bUQ4g!$;z,!$cq_:!#^K,QQ1<!#q]%!#_c]6F!tAB|!tA$R!#^P&!t6E!$@IX!$fA-!#`fH3OQ5[Q5^!#`:'!uxZ!%awH!t6,!#cm[!%20;8O6!$:0D!%cnI!&5@&!$hJ-!$:`Y!#cC&B012<S8F!~X8!$hL%1O2Q5lQ16f7Q17f5Q1?!#XZ&14f5!$|a,!$:`$7!$rS,8G!#Yl&Q16Q5Z!$;,$8G!sg%6Q5kf;O!$;c,!#dJ$f6!%nP'1!$;D4!$;VN!#d,%!s+$<S8H!$;_%:!$vM-!$}D+!#nZ'!$;j$pf|!%kb%4Hai0!%f1$!#dP%=!#dPFO2O6Q2JQ2wO1S8Ig02cP!#:mBS8J!#:p$2GQ!&Sy+Q8<O3!$f305}Q1BQ!$,1$5}Q6eQ6gQ6hf0Q!$+`%'!#BH$KQ3bQ6fg02e3S8LQ!s%$g02eQS8MQ!$+6$2g02enS8N!%Ns$Q1VQ6yQ!$gg$!x5$OO2O2S8Pg02fKS8QQ1gQ8O!#y'%O!&%/$!sl$fhS8RQ1C!sD/S8S!#am&!$->0p,1mQ8SO4!#C9$!u<8!#D^%Tn!$?U$0020000!yl$!$;T+5}Q2mQ6f!ua%!uY%Q8PQ!tw-Q2pO1S8U!t{+Q!tv+8UO2S8!&c9%!tu<V!tu@4!tu%W!tu1Q6f!wk%f0!ti1LQ8M!$0_+1O!#a1$Q!wG/!$'v'1O3!wQ/!u3$S8Y!uS'X!$p>%!s>&Z!uN'!s>%S8[!#}j'!uK6[O4O2S8\!uN31!wE2]!uN-100S8^!#Nk-!#MI-!wK3!tv-15Q2sO1S8_!wK4XQ8_O2S8`!wKB`!wK71!wK2a!wK2!t{+4!#[i2!t{@!$?Y&!tw2!s?'S8b!t{Bb!t{$!t]=!%vaE!#xm26A!$tGI!#</$!#uo$\!#uX$!$MT&!#8}>Q!#ER$14f0!#t=%0!#t=7!}5%9!&m~'1!#5eFS8c!t'%!#t,%5=O3S8dQ5;!s:,!tN%!w^3!|=12!|=@2!|=1!%M:$!xE&e!|:1f!xD'!s>%S8g!x@Bg!|=%h!z@32!z@0!|:1!u@-!t>$8g!$H#$Q!sm>3!sm5!#IS-!v=0!~O$8[!u0-8\Q!}g3O2Q5=!#Ue$212N!$$U0!#66AtO1S8i!#666iO2S8j!vRBj!{l%!#5p2!t@;!wg0k!t;,!wg%l!#4{>l!wd%mQ!#8|/100S8nO3e!#ZY'!#7j5Q2wO1O6g02gE!#=8@f!%;lAQ4LQ!&1Y'@!$T$,p+01Z!%FVP!#6X-^Q1!#5{$!#4x&!$,?H!%KWU!%/hC!&AgK!%2$$O!$&PV!&Ae04=!#Eb%!$%1B!&AV9}!%n:O!w2&iO2!yJ+O9!|9+8KQ!ye$!tu$W!#Be+!#BG&!{7$!zw$8l!#z5&!zR6!#@P&!%$}17IQ7Jg02hg!z6&st3O2!#bz$uQ6U!$9z-!%&-$!#jf+g02jDO4g02k^!sK2@g02m9!s;3!#y:0!&d\%2n!t023!#{7&14O2O1g0303!sH-!$8V$14g031QS8og032mS8!u2%2!#UR$qQ8q!$Fz/34FS8rQ!sL1sQ8sO3S8t!sO&2Pg035eS8u!sO2vQ8vO3S8w!sO/7IS8x!sO2yQ8yO3S8z!tI/8iS8{!sO2|Q8|O3S8}!sO/:OS8~!sO190Q90O3S91!sO/<:S92!sO23Q93O3S94!tr/=`S95!sO26Q96O3S97!sO/?DS98!sO29Q99O3S9:!sO/@hS9;!sO2<Q9<O3S9=!sO'!$#y,1mO4S9>g03BNS9?!s`2@Q9@O3S9A!s`74O4S9Bg03CjS9C!s`2DQ9DO3S9!&U@$BQ!sO$EIS9F!sO2GQ9GO3S9H!v_/FfS9I!sO2JQ9JO3S9KQ1Bg03H?S9Lg03I]S9M!sQ2NQ9NO3S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[!{h'Q8q!{<%8tQ9[!s:'s!s:&wQ9Z!|K$PQ8v!s:&zQ9Y!s:'y!s:&}Q9X!sb'|!s:%91Q9W!s:&9!$BY%94Q9V!s:'3!s:&7Q9U!sv&96!s:&:Q9T!s:'9!s:&=Q9S!s:'<!s:&AQ9RQ2uQ9>Q9@!s:&EQ9Q!s:$BQ9D!s:&HQ9P!s:'G!s:&KQ9O!tZ'J!v,%9LQ9NO2!$7/2!$7;2!x6$Q8o!w^''O1O1!s6-3O!$Ce$!sQ,r!sQ2r!sQ92PQ!~\,!sQ&u!sQ=x!sQ2x!tO={!sQ2{!sQ=~!sQ2~!sQ<!~d,!sQ%!s6,!tz4!~f,!sQ&5!sQ=8!sQ28!sQ=;!sQ2;!sQ99>Q!~[,!sQ&?!sQ:BQ!~L,!sQ&C!sQ0S9\!sT0F!sT2F!sT2]!vQ0I!sT2I!sT2^!#\L$9LQ!~V,!sQ&M!u$2O2!s$=eg03K!$5~%f`O!$;?'!%A5$3LPS9_!tH2!sL$^Q9`!$Wl&?O2S9aO2O2S9b!sg/Q9^!sR&^!&6j-!#@M$!#t}$4!#t}%!s:$9B!$7z/!#6Y$cf1Q9]!$4%$14f0O2S9d!vI&!&9^+!#_c&!&:0+!$[q&S9e!#AL,c!$:E$!tSA!tB%\O6Q!t8$!sg7!t$%f!tA%9bQ9f!ul-_!wW0S9g!u|&gQ!vE%f0!sY%f!%@F$Pi2i1!$=Z$if1f0O2n2!$s?$0001!$2E+212NQ!$?%8^f0!&<q&9hQ!#96&N2S9!#^3%f1O2S9jQ1LQ!s9&3!s9%kQ3b!~,$Qf1!%|y'!$b+%2O!$b+,Q1X!#\[1!%v]'!v1$!$\d&14Q9h!#qn$!t<-!&%n%!t9+p,!'?j$9!$G['!t+4Q!#S{0!u,+!u[$m!sr,2!sr+nQ5=!tu:012^Q8cQ!#S^7!tx23!tx/3!t++o!tx>!tm-!sd,9of0!t]?!%K\%LQ!uD+9n!t2<!#Qa1Q9iQ2wf1O2g03OK!u0%!#N[;1O7!$Sa'!xs&!xf'9l!vS;ei2j4Hsc!$9W$j!s+$2!xM&!sq8!yY%\O2Q5f!yDD!$DW4!}C>g03PmS9p!|f0!}U'5;g03RHS9qQ8pQ2wO1Q9q!st>3Q9!&BL$!#3Y&2!wZ+4f0g03SbQ7c!sY,7d!s2-!$>[+Q14O4O4S9r!#Mn%!yX,!yI&!#UX&S9sQ!u2,4!u2$7!s5/2S9tg03UC!x5A!#}k&!uN:2Q9pQ9t!uO-!$hN$2B!{'+Q7x!|a&!s8&3S9uQ4`Q9u!~A$!sE+4!sE+v!sE$vO1Q16Q6GQ1^f5!#3q%!$5]%4f5!sT+w!#}G'sc!xBA0!w&0!vc'!vH0!#FE%xO7S9y!uK+6O2S9zO3Q4ii2k2Hv!yf$k!z]'!t?;!t-&!sn,5O2S9{!%WoC!#bLA!#Ua9!&NI+4h!#U5B!tq$hQ4i!#Tk-f0!#Xr&H!ya$!#TOE!st$kf6f0f3!%Rb%!$4O'9wO1!%%M&!wS66!v7%!sD'!vc,f0Q9z!#iJ&f3!s^6xO6S9|Q8!~x$7RQ7TQ7UQ7VQ7XQ7ZQ7\Q7^Q2BQ7`!s]$x!uM$f6Q9!$2W$!yA%f6O3S9}Q84!s8+7!$2T'4f7!yv&Q8!#WP$!$2@,9}O1eOA!|#19|Q9{O3g03Vc!#7<%hf7f6f0!#X9%!yD%g!%1$'12W00!$0{-i2l1!ww%l!sW-!s+%!$G>$2OcQ28Q4uQ28Q2^f0!s1$!'Kl+2]g03X!$0uAg03Y!$Dy$2!sO%Q!#X:&!{g+!#W:1!s9$S9~p,2TFO5O7!tB-e!tQ$;Q2\fO!s1$OQ2[!$1T%!$0R+<Q2=!$8R'!$/k$!'KV$f0O6Q2N!$0I-!sS'1nQ2=Q8:!$>m$!s9%!sq+f0!s\,T!$1#5!sj1=O2!sU,!$0b$!t`'NO2Q89Q!$0bGQ8FQ!#zVQqf}!#bK%!#zV_!vV4Q8;!$?1I2!$3b-!sa%:O?O6Q8IQ8JO6Q2O!x2%SQ2ZQ14!#Q|%2R!#ce%2!sC$WQ2YQ2T!s%$Vf0!sN-!'Nc%Q6Nf!&hB-2!~d$!sJ1g03[@O2O2i2m1li2n2scn0112m!{o$012n!$Ph%3Q9~!#R7-i2o4INV'!v2$oi2p2S!'7L$!$z7$Pi2q2M!#4,$q!#FL'!#>I$1!#FL-012Ni2r2M!$B&$r!sREs2M!$gJ$s!#GL1!sR6t2M!$]n$t!sREu2M!zM%u!sREv2M!vs%v!sREw2M!#IW$w!sR=i2x2C!&#n$xi2y4MR'm!s4$yi2z3IS!$,n$zi2{2IS!s2${!vGE|2I!$-T$|!sRE}2I!%Pr$}!sRE~3I!vH&~!sSD302IApB0130!sRE12IR!sR$1!sR?2!sR$24INV3pB2132i333Emr!sa$3i343F1!w8$34!tBE53F1!s3$35!sSE62F9!sR$6!xeD372F8!sR$7!sRE82F!|9$38!sRE92F!|9$39!sRE:2F!|9$3:!sRE;2F!|9$3;!sRE<2F!xo$3<!sRE=2F!|9$3=!sRE>2F!x#%>!sR=i3?3TFX!xh$?o").
Qed.
End AG_TOP.

Lemma set_metas_id st v : v = s_metas st -> Malloc.set_metas v st = st.
Proof. destruct st; cbn; intros ->; reflexivity. Qed.

Definition hdr3_f (i : Z) : bool := (Z.land (Z.lor (Z.land i 31) 192) 255 =? i + 192) && (Z.land (i + 192) 31 =? i).
Lemma hdr3_all : forallb hdr3_f (zrange 0 32) = true. Proof. vm_compute. reflexivity. Qed.
Lemma hdr3_facts i : 0 <= i <= 31 -> Z.land (Z.lor (Z.land i 31) 192) 255 = i + 192 /\ Z.land (i + 192) 31 = i.
Proof.
  intros Hi. pose proof (forallb_zrange hdr3_f 0 32 i hdr3_all ltac:(lia) ltac:(lia)) as H. unfold hdr3_f in H.
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.

Section AG_NESTED.
Variables (idle0 : list aptr) (st1 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m g bg : aptr) (aig idx sc cnt : Z).
Let size := UNIT * size_class sc.
Let j := size_to_class (UNIT + cnt * size - IB).
Let p : aptr := (fst bg, sstart (MR st1 g) idx).
Let X := mkX (m :: idle0) [] (Some p) None None.
Let X' := mkX idle0 [] None None (Some m).
Hypothesis INV : INVL X st1 L BL LS.
Hypothesis Hg : s_groups st1 !! bg = Some (mkGhdr (Some g) aig).
Hypothesis Hidx : 0 <= idx <= m_last_idx (MR st1 g).
Hypothesis SCg : m_sizeclass (MR st1 g) = j.
Hypothesis STR : get_stride (MR st1 g) = UNIT * size_class j.
Hypothesis NEST : nest_ok sc cnt = true.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis EMP : LS (LActive sc) = [].
Hypothesis TF : TF2 st1.
Hypothesis NIm : ~ In m idle0.
Let st2 := nest_layout st1 g idx j size cnt.
Let st3 := upd_meta m (m_set_maplen 0) st2.
Let st' := agt st3 sc m p cnt (cnt - 1).
Let mr' := agG sc p cnt (cnt - 1) meta0.

Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma nst_MRm : MR st1 m = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.
Lemma nst_hosts : hosts st1 bg g. Proof. exists aig. exact Hg. Qed.

Lemma nst_facts :
  2 <= cnt <= 32 /\ sc < j <= 23 /\ UNIT + cnt * size <= UNIT * size_class j /\ size * cnt < 2 ^ 20
  /\ 16 <= size /\ size mod 16 = 0 /\ size_class j <= 127
  /\ mr' = mkMeta None None (Some p) (mask_upto (cnt - 1)) 0 (cnt - 1) 1 sc 0
  /\ get_stride mr' = size.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate2 ()) [] "#$4Xp%1p%2p%3p'2g03\[p,2scp,3cntp,4NESTO3g001YS10g0026S11g003NS12!sR$O1O2S13g004lS14g00;ZS15g00:>S16Q11Q10!sw%f0O2O2g02A^S17O2Q14g03^<S18f0O1!s5$06hS19Q19g007CS1:g007_S1;g008bS1<g008=S1=O1O1S1>!t$%O2S1?Q1:!s4%Q1;Q1<!s%1!sV&@O1S1AO1S1BO1S1CO1S1DO2S1EO2S1FQ!tI'<US1G!uV$f0O2Q1:f0Q!tR$;5S1HQ!s%&!s~,IO1!s/%JO2S1KO2!sp$:Q!uw22O2O2Q10!s;$2f0O1!s7%9Q1GQ10f2!uE'g00=1Q1>!uA-!t1$S1LO1S1MO2S1N!t4'g00<7S1Of!wQ$P!tF%f1Q!w&%!v&5<Q1C!t~%!u+'QO1S1RO2!s$,i201jpB2120i212n'!s2$1i224size!s4$!tM%!vS&Q!vN&p,1jO2S1S!wU$1jQ!v1%TO2S1U!v48p,!sy$O2O2S1V!v<+!so$!v>$S1W!vA+!sS&!vF'Q1NO2S1X!t#'OQ15Q1V!uq$S1YO2S1Z!t@'Y!v/&RO2S1[O2S1\O2S1]O2S1^O2S1_!uF-!ty%!tF%!t++;Q!yM%`!u%+S1a!yG%9GS1b!{$%=NS1c!sH&Q1`O2Q1OO3S1d!sm'!uQ&!sv$H!s%4=!w],eO1S1fO1S1gO1S1hO2S1i!sl$bg00?MS1jp,3mr'g00@gS1kg00BAS1lg00BcS1mO1Q1lQ1mO1g00D;Q1mp,1pO2S1ng00D]Q15!|A-=!~&%oO1S1p!vj$o!s>'!xI$Q1OO9S1qO3S1rQ!ue'5JS1s!tU%O1!v7'3S1!}K$uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|f0!w;$_!w>'^Q!s:%!s1%!wL%]!s:&!s1%!wZ%\!s:&!s1%9Q1ZQ1[!s:&ZQ1[g03_]!#4~&Hsc!}K,!uJ%Q!#4p,!w^'!s5$!w_:g!|B/!vI%}!}`$efS1~Q14!vN$4!v7$jQ1k!wA'!s-,nQ1p!z_$pQ!wL$20f0g02?KS21!td,!wP+22Q2!w@';Q!xw$23O2S24!wP$Q1qO3i231zpB0123Q!tS$!sV&!tUD20Q1oQ22f0!ss,!sn/!xn$!slCf!sk&!y5,!sn-g00jYS25!sg$qO2Q20g03aCQ1pO1O6Q24g03ae!sb%25!t<$8Q1YO1S26O2!yw%p,1jQ26O3S27eS28Q27!sR'3!sJ,!|z&3O3S29eS2:Q29g012IQ1>Q1MO2S2;Q1G!uJ$>!x\&O!s?$!s<'NO2pB1000!s+%S2<!sK'>O2S2=g0131S2>g013M!s|%f1!u`$000i242Ha!ul$4S2?Q2=Q2>!sf'!t$/!sF$@!|F$14bS2Ag015BS2BO1g015nS2CQ!s3&6lS2DQ14f!xx$Eg017hS2FQ14!sE$8FS2Gg018jS2H!s;'9US2Ig01:4S2JQ2Jg01:TS2Kg01;4S2LQ!sQ&Q2IQ!sG$Q!sB$<<S2M!sB;`S2N!u#%>US2!y&%OO2S2Pg01=nS2Qg01=KS2R!sA$=O2S2SO4g01?8S2TO7S2UQ!t,9Q!t$$Q2Sg01RkS2VQ!t-&!#:Q1!#5k-O1O1S2WO2S2XO4Q2TO7O7S2YQ1lQ2JO1Q!u\9Q!tSEQ2Q!tN&23O2!t&+O8g01@;!sa,KO2S2Zg01@]f0f2Q25g01AOS2[g01AoS2\!zV%!s6$BOf0f2O2Q2\O3dg01C;!v`%f1O3O4S2]i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z'$8!sr$!#;@%!#@7$Gf0Q2W!#?<'PQ1:f1!uH%!zE/8f0!#5p/i297__arith!t6$9i2:6__sat7!s6$:i2;!s6%8!s6$;i2<8heq_!#>K'<i2=5heq_!#>t$=O2O6Q21!#9:&eO1S2^O2S2_g02]fQ1oQ!~+&:Q29Q2;Q2<Q2?Q!|,$Q2A!{n$Q!{v&Q2EQ!{b&Q2G!x59!xf:!xc@!z,%!~@$`!xn$S!xf&S2a!yFM1D!yF+S2bO7!zJD!t#@PQ!|a$?X!t5'!{z+!#8d%cO3S2d!t?&!ssBd!{<-^!{<0Q2ZQ2]!z4%!z$%!yw%!yo4>f0O2S2e!#G'%DO2S2f!#<:+OQ15f!#:T/g!#6_$2g!tA%!z543cntfGO2!z#%!yu%!yk%!y_%!yV-!#9t&g01HNS2hQ1kQ!s+=g00i@S2iO1g01IhS2jQ!s3&KBS2k!s3$Q1pg01TmS2l!sC'OUS2m!s3'L[S2n!s3'Q3S2o!s3'N9S2p!s3$O9S2qO1Q2jQ!s-%k!s-$g01SRS2r!s;&0Q2m!s1&n!s-&o!s-&p!s-$O9S2s!sm&s!#<@$2r!s1%2l!s-&m!s-&n!s-&o!s-&p!s-$O9S2t!sh&t!tW&!s-$r!s-&l!s-&_!sh$t!sh&t!sh&t!sh%u!sh&u!sh&u!sh&u!sh&u!tW&!s-$2!sh$u!sh&u!sh%v!sh&v!sh&v!sh&v!sh&v!sh&!s-$n!s-&4!sh$vO1!#>s%eQ1reQ1rg03cG!#JX%!#3%:p-0!z`$4g02_HS2wQ2Bg02_hS2xg02`TS2y!sD%a=S2z!s1&fS2{Q!s%$g02bES2|!#9D$}O1O2Q!sX$Q!sS$!sK$|!s<%!s6%|O2S2~O3O3g02bdS30O2!#4S&O3Q!#=M,NS31Q14Q!s+/!#=_$2O2S32f2g017JS33!}k$O4f2Q!s2,1!s2,!#5Gw!#=;$AO2S34Q2V!#5G+!#5DMJO2S35!#5G&36!#5G-!tynPQ2QQ34!t6&g01;XS37!sX7f4O6S38!tV/YO8!#59Bi2>4__x2!s4$>i2?4__p!#<F$?!yv+Q19Q1Gf1!#<K$!#U-,O!x=%9f3!s:%3!sN$2!#<j%!#Dy-!#5O$!s+$>!s+$?f0!#S3&!sU$!#S='fD!#<}%5!#5q@!#<#;!#;|2!yb&!y`,!wN]5!y>H35!yk$!#Bx+!wI;!#94,J!#HS%J!vZ&f0!utY!wz&!#>xk!z&:3O6S3:Q!{]036!z'C!ym%S3;!yp'9f1!yf&:f1!u{$!yD4?S3<f0Q1S!y2%O3!v6AO5Q1ig01W`S3=Q1FQ1{Q3=Q1?Q1E!vR~!vR02aQ3:O7S3>!}A,a!v:I!v7+Q2ef1O2S3?!#?e%1!v:7f0Q1E!#?2%I!v9C!yI~!yI1:Q!#D-0b!urRf1Q!#B:$!y'$D!uo;?!uoKO4!xq$UQ1z!s/$SQ1T!#<BC!#3M4!#:i$2!#:<-S3@!#:?wSQ2V!#:E&!#e5%2S3A!#9d'BQ!#87/3B!w$H>!#7}80f1O2f2!#MN$1f2!w66!#7Y,Tp,1j!#g:$EO4!z0YQ3;Q!~4/E!x0JWQ1y!#MF>!s%+!x&:!#?m,4O2!#?Y1!s>%!#RS%!xBB!x'>g01`9!x3%g01]JS3C!tJ$A!x>'!#Tv%2O3O3Q2QQ!sF%2S!sF'@!sA$!xX'D!xS,D!xSIi2@4__x!#\m$@i2A4__x4!s4$A!vC01:Q16f0Q10!xd%S3EO2Q10f0!u|$!#[f$6f1Q10f2!s9'0f1f4O!y:=@!s+$Af0!#f_'!#hz/Q11fA!#=pC3=Q1XQ1x!xZB!xT4@!x#_!wO,3AO3Q2Vg01_8!s9$`g01_[Q1LO1!wa-F!wa,F!waI!w?'G!w+%1O!#l$$Q1GQ3E!#^b2!vt&f!#m60f=!#85C3=Q1aQ1w!#8>B!#JM$3dhQ2~Q2x!#Iq&~!#Id&}O2O3Q30!xg$!#I\3!#W3zc!#W$/Q3:!#9@-!#WmE`O2S3G!|g,3GQ2S!w|+!#<tR!#jF+f0O2f!#jB&`Q10Q1`f1!{p8?f0Q1}!#jh+f7!wzD1ae!w~$dQ1v!#hH&0!#kR-`O2!s;$b!s+$cf0!#pb+!u&$3g03eT!sX40!tz$!#lP+g03f4!s:2O6Q1d!tM%iQ1u!#]#q!#MgKh!#\,+3H!|i,H!#ZCG:f0!sh$!#>r%h!#Yf2!#4<'f5!#YiB!v#$rQ1tf1!wP$jQ1q!s+$!wA%sf0!#r?,i2B3mr'!tX$Bg02ZDQ2[g02fKS3IQ1o!#gL$3Jg03fVS3KQ1!#<g'bQ2[Q3I!#Ml%3KO3g01RRS3L!t9%f2f1O3O1S3M!uB%Q!s@+1f0O3O1!sj,!zX%3KO3!#l#%3NQ3M!sF,3f2!sF0g03g6!tH%f0n20010!s#$12!s-%0i2C1y!uL$Ci2D1x!s1$D!u4&3N!vu$C!s+$D!#od$1O!#E5s!#Ge+g01]m!yuVdg01^QQ2P!~\'6!~^P3?!xc&2g!|w$g01D;!#R39!#HY/J!#@^C3i2E1H!s3$EO4!wo'KQ3J!t5$X;!s6&2[!tQ'[!#Z]$e3S3Of!x/$WS3PQ3IQ1O!y|$!#wg$5!~R$O!#mT&QO1O1S3QO2Q1!sF$3n!xZ'!xY$!{/-F1b!ut$F!#s`$!#}s'Q3Jf0O!vD%E!t\/Q3OQ3IQ2mQ1qO1!tR$Q!t`%2p!s9$S3R!th33RQ!t[-!$$r%Q2o!sV$O1O2!tm-1!tm-e!}5+!sP$!s>,!#|a$f1O6O4!s$1i2G2SJ!u,$Gi2H3Emr!s3$Hi2I2SB!s2$Ii2J2N6!un$Ji2K2N5!s2$K!|&%!|$+1012!tf&!sF$Ei2L2N!#B3$L!sREM2N!#7L$M!sR+1!sR;N2N!#Z'$N!sREO2N!#ZI$O!sR=i2P2N!#VK$Po").
Qed.

Lemma nst_layout :
  INVL X st2 L BL LS /\ ctrl_eq st1 st2 /\ s_tick st2 = s_tick st1
  /\ known st2 (aadd p (-3)) (Z.land (Z.lor (Z.land idx 31) 192) 255)
  /\ known st2 (aadd p (-2)) (Z.land ((snd p - (snd bg + UNIT)) / UNIT) 255)
  /\ known st2 (aadd (aadd p (-2)) 1) (Z.land (Z.shiftr ((snd p - (snd bg + UNIT)) / UNIT) 8) 255)
  /\ (forall k, 0 <= k <= cnt -> known st2 (aadd p (UNIT + k * size - 4)) 0)
  /\ st2 = wrs (nl_list st1 g bg idx size cnt) st1.
Proof.
  pose proof nst_facts as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & _ & _).
  pose proof (nest_layout_ok X st1 L BL LS g bg aig idx j size cnt INV Hg Hidx eq_refl STR N6 N5 ltac:(lia) ltac:(rewrite STR; exact N3)
                (TF2_TF X st1 L BL LS INV TF)) as (A & _ & C & D & E & F & G & H & _).
  refine (conj A (conj C (conj D (conj E (conj F (conj G (conj H _))))))). apply (nl_eq X st1 L BL LS g bg aig idx j size cnt INV Hg STR).
Qed.

Lemma nst_st3 : st3 = st2.
Proof.
  pose proof nst_layout as (INV2 & CE & _).
  unfold st3, upd_meta, put_meta. apply set_metas_id.
  assert (E : get_meta_rec st2 m = meta0) by (rewrite (get_meta_rec_ext st1 st2 m (ce_metas _ _ CE)); exact nst_MRm).
  rewrite E. change (m_set_maplen 0 meta0) with meta0. apply insert_id. rewrite (ce_metas _ _ CE). exact (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))).
Qed.

Theorem ag_nested_ok :
  INVL X' st' L BL LS /\ TF2 st' /\ MR st' m = mr'
  /\ s_groups st' !! p = Some (mkGhdr (Some m) (cnt - 1))
  /\ (forall sc0, active st' sc0 = active st1 sc0) /\ (forall h, get_head st' h = get_head st1 h)
  /\ s_tick st' = s_tick st1.
Proof.
  pose proof nst_facts as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & Emr & Es).
  pose proof nst_layout as (INV2 & CE & TK2 & K3 & K2 & K1 & KZ & Ewrs).
  pose proof INV as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  pose proof INV2 as (IR & IA & IM2 & IL & IG2 & IS2 & ISH).
  pose proof nst_st3 as E3.
  assert (MR2 : forall x, MR st2 x = MR st1 x) by (intros x; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (MR'm : MR st' m = mr') by (unfold st'; rewrite agt_MR_m; unfold mr'; rewrite E3, MR2, nst_MRm; reflexivity).
  pose proof (created_masks (cnt - 1) (cnt - 1) ltac:(lia) ltac:(lia)) as CM. cbn zeta in CM. destruct CM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & _).
  rewrite Z.sub_diag in *.
  pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG1 _ _ _ Hg)) as LI31.
  pose proof (hdr3_facts idx ltac:(lia)) as [H3a H3b].
  pose proof (sstart_res X st1 L BL LS INV bg g idx nst_hosts) as PR. fold p in PR.
  assert (P16 : snd p mod 16 = 0).
  { unfold p. cbn [snd]. unfold IB in PR. pose proof (Z.div_mod (sstart (MR st1 g) idx - 4) 16 ltac:(lia)). pose proof (Z.div_mod (sstart (MR st1 g) idx) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (sstart (MR st1 g) idx) 16 ltac:(lia)). lia. }
  pose proof (hosts_gbase _ _ _ IM1 _ _ nst_hosts) as GB.
  assert (S0 : sstart (MR st1 g) idx = snd bg + UNIT + get_stride (MR st1 g) * idx) by (unfold sstart; rewrite GB; reflexivity).
  assert (Q : (snd p - snd bg - UNIT) / UNIT = size_class j * idx).
  { unfold p. cbn [snd]. rewrite S0, STR. unfold UNIT. replace (snd bg + 16 + 16 * size_class j * idx - snd bg - 16) with ((size_class j * idx) * 16) by lia. apply Z.div_mul. lia. }
  assert (Qr : 0 <= size_class j * idx < 2 ^ 16).
  { pose proof (size_class_bound j ltac:(clear - N2 Hsc; lia)) as SB.
    destruct (g_stride _ _ _ _ _ _ (ig_ok _ _ _ IG1 _ _ _ Hg) ltac:(rewrite SCg; clear - N2; lia)) as (_ & _ & LT).
    rewrite STR in LT. unfold cnt_of in LT. clear - SB LT Hidx. unfold UNIT in LT. nia. }
  assert (NH : s_groups st1 !! p = None).
  { pose proof (is_part _ _ _ IS1 _ _ _ idx Hg Hidx) as P5. cbn zeta in P5. rewrite (slot_start'_eq _ _ _ IM1 _ _ _ nst_hosts) in P5. fold p in P5.
    destruct (s_groups st1 !! p) eqn:E; [| reflexivity]. exfalso. destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & nDE). apply nDE. split; [congruence| reflexivity]. }
  assert (INV' : INVL X' st' L BL LS).
  { apply (INVL_create X X' st2 st' L BL LS m p (cnt - 1) mr' INV2 ltac:(left; reflexivity)).
    all: try (rewrite Emr; cbn [m_prev m_next m_mem m_freeable m_maplen m_last_idx m_sizeclass m_avail m_freed]).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - intros _. reflexivity.
    - left. lia.
    - unfold tbit. repeat split; try lia; try assumption; try (intros i Hi Hb; rewrite Z.bits_0 in Hb; discriminate).
    - intros _. rewrite <- Emr, Es. unfold size. clear - N1 N4. repeat split; lia.
    - rewrite <- Emr, Es. lia.
    - unfold UNIT. split; [| exact P16]. unfold p. cbn [snd]. pose proof (sstart0 _ _ _ IM1 _ _ nst_hosts). pose proof (sstart_mono _ _ _ IG1 _ _ 0 idx nst_hosts ltac:(lia)).
      destruct (hosts_ok _ _ _ IG1 _ _ nst_hosts) as (a0 & _ & GO). pose proof (g_align _ _ _ _ _ _ GO). unfold UNIT in *. lia.
    - left. reflexivity.
    - reflexivity.
    - intros x Hx. cbn [x_idle X X'] in Hx |- *. split; [right; exact Hx|]. intros ->. exact (NIm Hx).
    - reflexivity.
    - reflexivity.
    - intros i Hi. unfold tbit. cbn [x_pend X']. apply one5_A; [apply M7; lia| rewrite Z.bits_0; discriminate| discriminate].
    - intros s Hs. discriminate.
    - intros _. exact EMP.
    - right. rewrite <- Emr. cbn [x_pend x_orph X X']. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists g, idx, bg. rewrite !MR2.
      split; [rewrite (ce_slots _ _ CE); unfold p; rewrite <- (slot_start'_eq _ _ _ IM1 _ _ idx nst_hosts); exact (is_total _ _ _ IS1 _ _ _ nst_hosts Hidx)|].
      split; [apply (proj2 (hosts_ext st1 st2 (ce_groups _ _ CE) bg g)); exact nst_hosts|].
      split; [reflexivity|]. split; [exact Hidx|]. split; [reflexivity|].
      split; [rewrite Es; unfold p; cbn [snd]; rewrite STR; unfold cnt_of; replace (m_last_idx mr') with (cnt - 1) by (rewrite Emr; reflexivity); unfold size in N3 |- *; lia|].
      split; [rewrite SCg; replace (m_sizeclass mr') with sc by (rewrite Emr; reflexivity); lia|].
      split; [rewrite STR, SCg; reflexivity|].
      split; [exists (idx + 192); split; [| split; [exact H3b| clear - Hidx LI31; lia]]; rewrite <- H3a; exact K3|].
      rewrite Q. unfold byte_of. rewrite Z.mul_0_r, Z.shiftr_0_r, Z.mul_1_r. rewrite <- Q.
      replace (snd p - snd bg - UNIT) with (snd p - (snd bg + UNIT)) by lia.
      split; [exact K2|]. split; [replace (fst p, snd p - 1) with (aadd (aadd p (-2)) 1) by (unfold aadd; cbn [fst snd]; f_equal; lia); exact K1|].
      replace ((snd p - (snd bg + UNIT)) / UNIT) with (size_class j * idx) by (rewrite <- Q; f_equal; lia). exact Qr.
    - rewrite <- Emr. intros i Hi. rewrite Es. replace (fst p, snd p + UNIT + size * i - IB) with (aadd p (UNIT + i * size - 4)) by (unfold aadd, IB; f_equal; lia).
      apply KZ. unfold cnt_of in Hi. rewrite ?Emr in Hi. cbn [m_last_idx] in Hi. lia.
    - intros o v tk Ho Hc. rewrite Ewrs in Hc. rewrite wrs_cells_other in Hc.
      + rewrite TK2. exact (TF2_ghdr_old X st1 L BL LS INV p TF P16 o v tk Ho Hc).
      + unfold nl_list. rewrite map_app. intros Hin. apply in_app_iff in Hin. unfold p in Ho. cbn [snd] in Ho. destruct Hin as [Hin|Hin].
        * cbn [map fst In] in Hin. destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; apply (f_equal snd) in E; unfold aadd in E; cbn [fst snd] in E; clear - E Ho N1 N5; lia.
        * apply in_zlist in Hin as (k & Hk & E). apply (f_equal snd) in E. unfold aadd in E. cbn [fst snd] in E. unfold UNIT in E.
          assert (0 <= k * size) by (apply Z.mul_nonneg_nonneg; clear - Hk N5; lia). clear - E Ho H Hk N5. lia.
    - unfold st'. rewrite agt_metas. rewrite E3. apply map_eq. intros kk. destruct (decide (kk = m)) as [->|NE].
      + rewrite !lookup_insert_eq. f_equal. rewrite MR2, nst_MRm. first [exact Emr| reflexivity].
      + rewrite !lookup_insert_ne by congruence. reflexivity.
    - unfold st'. rewrite agt_groups, E3. rewrite land31_id by lia. reflexivity.
    - intros s. unfold st'. rewrite (agt_slots st3 sc m p cnt (cnt - 1) s); [| lia| rewrite E3, MR2, nst_MRm; fold mr'; rewrite Es; lia].
      rewrite E3, MR2, nst_MRm. fold mr'. rewrite Emr. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - unfold st'. rewrite agt_shadow, E3. reflexivity.
    - unfold st'. rewrite agt_regions, E3. reflexivity.
    - unfold st'. rewrite agt_areas, E3. reflexivity.
    - unfold st'. rewrite agt_next_rid, E3. reflexivity.
    - unfold st'. rewrite agt_tick, E3. reflexivity.
    - unfold st'. rewrite agt_secret, E3. reflexivity.
    - unfold st'. rewrite agt_reserved, E3. reflexivity.
    - unfold st'. rewrite agt_ctx, E3. repeat split; reflexivity.
    - unfold st'. rewrite agt_ctx, E3. cbn [c_mmap_counter set_usage_map]. rewrite (ce_ctx _ _ CE). pose proof (ia_ctx _ IA1) as (C & _). exact C.
    - intros sc0 Hsc0. unfold st'. rewrite agt_usage, E3. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
    - intros sc0 v Hv. unfold st' in Hv. rewrite agt_ctx, E3 in Hv. cbn [c_usage set_usage_map] in Hv.
      destruct (Z.eq_dec sc0 sc) as [->|NE]; [lia|]. rewrite lookup_insert_ne in Hv by congruence. rewrite (ce_ctx _ _ CE) in Hv. exact (ia_usage_keys _ IA1 sc0 v Hv). }
  split; [exact INV'|]. split.
  {
    unfold TF2. unfold st'. rewrite E3.
    apply (TW_mono _ (fun q => PS st1 q \/ In q (map fst (nl_list st1 g bg idx size cnt)))).
    2:{ apply agt_TW. rewrite Ewrs. apply TW_wrs; [| intros q Hq; right; exact Hq]. apply (TW_mono _ (PS st1)); [intros q Hq; left; exact Hq| exact TF]. }
    intros q [Hq|Hq].
    - apply (PS_mono st1); [| exact Hq]. apply geom_kept_of.
      + intros b h Hb. rewrite <- E3. fold st'. unfold st'. rewrite agt_groups, E3, (ce_groups _ _ CE).
        rewrite lookup_insert_ne; [exact Hb|]. intros ->. rewrite NH in Hb. discriminate.
      + intros b x Hx. rewrite <- E3. fold st'. rewrite (agt_MR_other st3 sc m p cnt (cnt - 1) x), E3, MR2; [reflexivity|].
        intros ->. exact (idle_not_live _ _ _ _ _ INV m ltac:(left; reflexivity) (ex_intro _ b Hx)).
    - assert (Hm' : hosts (agt st2 sc m p cnt (cnt - 1)) p m) by (exists (Z.land (cnt - 1) 31); rewrite agt_groups, lookup_insert_eq; reflexivity).
      assert (R' : MR (agt st2 sc m p cnt (cnt - 1)) m = mr') by (rewrite <- E3; exact MR'm).
      exists p, m. split; [exact Hm'|]. rewrite R'.
      unfold nl_list in Hq. rewrite map_app in Hq. apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
      + cbn [map fst In app] in Hq. assert (E : fst q = fst p /\ snd p - 3 <= snd q <= snd p - 1).
        { destruct Hq as [E|[E|[E|[E|[E|[]]]]]]; subst q; unfold aadd, p; cbn [fst snd]; split; first [reflexivity| lia]. }
        destruct E as [E1 E2]. split; [symmetry; exact E1|]. right. split; [rewrite Emr; reflexivity| exact E2].
      + apply in_zlist in Hq as (k & Hk & ->). unfold aadd. cbn [fst snd]. split; [reflexivity|]. left. exists k.
        split; [unfold cnt_of; rewrite Emr; cbn [m_last_idx]; clear - Hk; lia|].
        unfold sstart. replace (gbase mr') with p by (rewrite Emr; reflexivity). rewrite Es. unfold p. cbn [snd]. unfold sstart, UNIT, IB. lia. }
  split; [exact MR'm|].
  split; [unfold st'; rewrite agt_groups, E3, lookup_insert_eq, land31_id by lia; reflexivity|].
  split; [intros sc0; unfold st'; rewrite agt_active, E3; unfold active, ctx; rewrite (ce_ctx _ _ CE); reflexivity|].
  split; [intros h; unfold st'; rewrite agt_get_head, E3; unfold get_head, active, ctx; rewrite (ce_ctx _ _ CE); reflexivity|].
  unfold st'. rewrite agt_tick, E3. exact TK2.
Qed.
End AG_NESTED.

Lemma round_up_pg_div x : 0 < x -> (x + 4095) / 4096 * 4096 = round_up_pg x.
Proof.
  intros Hx. destruct (round_up_pg_spec x) as [A B].
  pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)) as M1.
  pose proof (Z.div_mod (round_up_pg x) 4096 ltac:(lia)) as D2. rewrite B in D2. nia.
Qed.

Definition F63 (rid : N) (ml : Z) (mr : meta) : meta :=
  m_set_freed 0 (m_set_avail 0 (m_set_maplen ml (m_set_sizeclass 63 (m_set_freeable 1 (m_set_last_idx 0 (m_set_mem (Some (rid, 0)) mr)))))).

Section CREATE63.
Variables (st3 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g : aptr) (rid : N) (r : region) (needed : Z).
Let X := mkX [g] [] None (Some rid) None.
Let p : aptr := (rid, 0).
Let X' := mkX [] [] (Some (rid, 16)) None None.
Hypothesis INV : INVL X st3 L BL LS.
Hypothesis Hr : s_regions st3 !! rid = Some r.
Hypothesis Kr : r_kind r = RKGroup.
Hypothesis Lr : r_len r = needed.
Hypothesis NS : s_shadow st3 !! rid = None.
Hypothesis Hn : 0 < needed < 2 ^ 63.
Hypothesis TF : TF0 st3.
Let ml := (needed + 4095) / 4096.
Let st4 := upd_meta g (F63 rid ml) st3.
Let st5 := put_group p (Some g) (group_active_idx st4 p) (hdr_havoc p st4).
Let st6 := add_slots g p (get_stride (get_meta_rec st5 g)) 1 st5.
Let mr' := mkMeta None None (Some p) 0 0 0 1 63 ml.

Let IR := proj1 INV.
Let IM := proj1 (proj2 (proj2 INV)).

Lemma c63_MRg : MR st3 g = meta0.
Proof. unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM g ltac:(left; reflexivity))). reflexivity. Qed.

Lemma c63_ml : 1 <= ml < 2 ^ 52 /\ ml * 4096 = round_up_pg needed.
Proof.
  unfold ml. split; [| apply round_up_pg_div; lia].
  split; [apply Z.div_le_lower_bound; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma c63_F : F63 rid ml meta0 = mr'.
Proof.
  pose proof c63_ml as [M _].

  transitivity (mkMeta None None (Some (rid, 0)) 0 0 0 1 63 (Z.land ml (2^52 - 1))); [reflexivity|].
  rewrite land52_id by lia. reflexivity.
Qed.

Lemma c63_stride : get_stride mr' = ml * 4096 - UNIT.
Proof. pose proof c63_ml as [M _]. unfold get_stride, mr'. cbn -[Z.mul Z.sub Z.eqb]. replace (ml =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

Lemma c63_nogroup : s_groups st3 !! p = None.
Proof. destruct (ir_orph _ _ _ IR rid eq_refl) as (r0 & _ & _ & NG). apply NG. reflexivity. Qed.

Lemma c63_rec5 : get_meta_rec st5 g = mr'.
Proof. unfold get_meta_rec. cbn -[F63 get_meta_rec]. rewrite lookup_insert_eq. fold (MR st3 g). rewrite c63_MRg. exact c63_F. Qed.

Theorem create63_ok :
  INVL X' st6 L BL LS /\ TF0 st6 /\ MR st6 g = mr' /\ s_groups st6 !! p = Some (mkGhdr (Some g) 0)
  /\ s_ctx st6 = s_ctx st3 /\ s_tick st6 = s_tick st3 /\ s_regions st6 = s_regions st3
  /\ get_stride mr' = ml * 4096 - UNIT /\ ml * 4096 = round_up_pg needed.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WCreate2 ()) [] "#%u;p%1p%2p%3p%4p%5p%6p%7p'2g03h5g006hS10Q10g007CS11g007_S12g008=S13O1p,2mlO2g00<US14!s5$g00=1S15Q!sO%bS16Q13O1O1S17Q12Q16Q16g00;5S18!s4$8!sG+9O1S1:O1!s4%;O2S1<O2S1=O2S1>g009GS1?g004lS1@g001YS1A!tF$!t%+!s%C3!t,'BO1S1CO1S1D!s9'E!s/%!s3%FO2S1Gg00=nS1Hp,6neededO1O3S1IO2Q10Q1>Q1I!vB%F:S1Jp,2X'p,3st6p,1Lp,2BLp,2LSO5S1K!sO%GRS1L!sJ%O1!sk$?g00?MS1Mg00HiS1N!sh+gO2p,3mr'O3S1O!sS+J?S1Pg00JaS1QO1g00L;S1Rg00BcS1SQ1Qg00LOS1TQ1Sg00Lcg00MAS1Ug00M_S1VQ!v]$N8S1WO4S1Xg00NQQ1UQ1Vg00O2S1YQ1@Q1Wg00OPS1ZO6S1[Q1QO4S1\g00OnS1]Q1SQ1XQ!s?+^p,1pg00PGS1_!uY'O6g00D;S1`!tf%QcQ1`Q1S!uU%S1ag00<7S1bO2S1cO2S1dO3S1e!ud'3RHS1fg032mS1g!vW,!s1%3!wV%h!sT%Q!uX$XfS1i!sO,i!sO/j!sO'T!ud%Q1Yg021BS1kO4S1lg022^S1m!se,m!se/n!se'@g005JS1o!wf&1g00;ZS1pQ!yJ$26S1qO2S1rO3S1sQ1IO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{f!yl&g03i]Q1sp,3INVQ1Jp,1X!tY%!yq3!yn%[h!sH1O3S1|!sA%]CS1}!u='!s9%^^!sT/2LSO3S1~!sB%`9!s>/2S2!~e&aT!sZ52!sv&bo!sB0BLO3S22g00dJ!s;/2S23O2S24O2S25O2S26O2S27O2S28Q!ut%|Q28!w,$!u%,27!sB&!s910Q1~Q26!sB&!s1%0Q20Q25!s:%!s1&0Q21Q24!s:&!s1%0Q22Q23!s:&2Q23g00efS29!y2$!{?+MO4S2:g02R4S2;!s?$MQ!s7%HS2<!s7/NZS2=!sa1O4S2>p,1gg03kIS2?p,3rid!#6%%2RdS2@!wy+gO2O3g02PYS2A!z4+7S2BQ2:Q1?Q2:f0Q!tS-Q!t&%!zA%Q!sZ1CO3i201gpB0120Q29Q1Mg00i@S2DQ1M!su%!ss6Q!tr0f0O3!t#0Q!t#%11m!t#$1!t#%!tP&!s}>f0!sm5!sh%g00jYS2E!sR$CO2!tO1Q2DO3g03leO6Q!#5p%!vJ&g03nLO6!tA'B!sz$eQ2Ag02TD!uB5O2S2F!tQ&3O1g02Z`!sL%!s<,!st+!tz%4O1!s|&!s=06!s=&S2GQ29!u/%!wi&1Mg02JhS2H!v+$Mg02KCS2IQ1MO1Q2DQ1R!v9,!#6@/!z#$J!vJ%O6O5!#8G&!x/-P!sl%1`!w9+O2!s<,?!s|$!tF&Q!tA,f0!ss,i221o!sx$2Q2E!sm0!tf-!tU%Q2CO6g02Y@S2K!sC$!{~,O3S2Lg02NCS2M!s<0N!uL/O3S2Og02MMS2P!s<0QQ!|9-O3S2Rg02O:S2S!s<0Tg02OQS2U!s<0Vg02OiS2W!s<0Xg02V8S2Yg02P@S2ZQ1SQ2Y!sD&[!uR$!zA+!|F,O?O6!xG-f0O6Q1OeQ1O!w:'!#<Q$BAS2\!s3$!s;'!#8W$!s4%Q1@f0g02?KS2]g0405f0O1Q12Q18!s%-!#@w$2^!s,%_O1S2`O2Q1bi231xi241hn10112300021012400Q1b!xu&!w{%@Q1bO2S2a!w{'QQ1\Q!#<l$Q!#<g%3!#<g$41U!{:%1@g043B!{<%p,1pO2S2b!t$$S2ceQ2c!ud$@Q1b!s+$?!sy$_g044f!s~%a!uV$hgS2dp,1p!|-&2S2eO!|5$;!tY,!#5m%!s2%!#5h-QO4O!tL$Q1c!tx/7S2fO3i251z!u^$5!u^$\Q2fO2Q2b!wZ%!ta&!s[$5O1Q2f!}O&!s=,6!s=&S2gg01F:!#:2$!#Br&3!sJ%!#<,0!xw%1pQ1b!x~%!#<_$g01G]S2h!t-$!sK'gO3g01H7S2i!s;&g014bS2jQ1SO1O3!u,$!#@h%!s4$g00S=S2kQ2\!sI%2S2lQ1?Q2kg01HN!#>|&!sF+3eQ!sG-Ih!sG8EQ2k!#A{'!x8$mO2!s[+KB!s[,m!sV&1@!zI$3O1!sO%1@g01L[!sO+!sC'!sT'g009aS2ng00:>S2o!#F}'!{84!s%'!{3%p!#Gh+!s$$2S2qQ1FO2S2r!tH'!#7~%rO3S2seS2tQ2sg011XQ!sR+uQ11Q1bQ2qO2!s1&1F!s1+2rO2pB1000!s+%S2vg012IS2wQ17Q1;O2S2xQ14!s^$7O2S2y!sl';O2!s?'<!sl3z!sK'!sY${g0131S2|g013MS2}!t&%f1!}B$000i262Ha!zn$6S2~Q2{Q2|!si'!t'/126S30Q!tl&2Q2pO1S31O2S32Q!ti+!s7%3!tl'5Q17!s:&4!tw235!t:&!tb%31!tb,!t\&36!t\0!sh0!sF$7p-0Q1@Q2jg015BS38O1g015nS39Q!s3&6lS3:Q1@f!tS$;g017hS3<Q1@!sE$8FS3=g018jS3>!s;'9US3?g01:4S3@Q3@g01:TS3Ag01;4S3BQ!sQ&Q3?Q!sG$Q!sB$<<S3C!sB;`S3D!zo%>US3!{21S3Fg01=nS3Gg01=KS3H!sF$3O2S3IO4g01?8S3JO7S3Kg01;XS3L!t77f3O6S3MO7S3NQ2\Q3!sF$!tb8Q!t]$Q3!#70+3OQ3GQ3IO4Q!t9%PO8g01@;!se,AO2S3Qg01@]f0f2!~y$1AOS3Rg01AoS3S!|,%!s6$BOf0f2O2Q3SO3dg01C;!t:%f1O3O4S3Ti274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y5$:i2;4__p!s4%;!xx&10!yC$!vw%f0O2S3U!xh%V!y\%!s3%W!y^-:!s+$;f0Q1=!#D\$VO3S3Xi2<7__arith!tM$<i2=6__sat7!s6$=i2>!s6%8!s6$>i2?!s6%9!s6$?i2@7!s6$10!s7$@i2A!s7&1!s7$Ai2B6heq_ml!s6$B!tq%g01N9S3Y!#5,&O2eQ2tQ2sQ2uQ2vQ2xQ2zQ2~Q30Q32Q35Q36Q37Q2j!{Z$Q!{b,7JS3Z!x%&!{X%Q!z{9!y:B!y/%O!y/+[!sVH!yp$2`O2!s^&O7Q3QQ3T!x\%!xP%!xG%!w}'b!zG&\!#5y&`O2O2f!v]%<!w<%!w2%!w$%!vu%!vj%!v`'0!vc+OUS3]!vc,S3^Q11Q!s9,!t,&!v{XQ!vvK[Q3[!uoA3\Q3\O2S3_!u_OS3`!sc'^O2!#?#$@Q31Q1bO3Q2ai2C2_H!|&$C!#;q'Q3S3a!#;t+bO3!#D'&b!v6-O3!|+%eg01cnS3b!vs$0Q!#7|$31!#];09O1S3c!#\]%3dO2S3eO2Q11!#]g+EO1S3fO2!#\\%!tx'31O3S3g!s:,!xn%3S3hg01RRS3i!#<Y-!sA%jO1S3k!sr$!w}F!#8n'!x'2;!w~,=!w~9!#6=,!|@W!{b$!#;>$lg01^QS3mQ3l!{p&!}<\m!}<,g01]mS3n!soVI!so0S3oO6S3pO7O7O8!zh;!#6r$!#6j/3V!y+$!x/$3!#E9$@f!ym%S3qg01D;S3r!#>+&sO2!#=U/!#6u%Q3X!{[MO3g00:[S3t!zQ&!#>W%!{:+!#AM$!{J-!zO%u!#BS$!#6Q+Q!zM4!sY-!zU$v!sB-]!|A0S3wQ!zX'!sy/!sB%xO1S3yO2O2O2eg01W`S3zQ3\!}c&1!#:D$1Q1b!#:<${!#;u'CZS3|!#:@'}Q3SO3S3~Q11f2!#5n$40!#Aw-i2D1i!vc$DS41Q10Q!s+%1@Q3{Q3~!t#%Q!sz%2O2S4!#<x$Q!wZ'!s+2!sn$3Q!#<3%4!tp'44Q11f0!tP&5O2S46Q3~!s]17O2S48O2S49O2S4:!}TI!#6SD[!#67;3\!#6+O4;Q!wM%4:Q!s2%41Q49!vK+g01X;S4<Q3RQ42Q3R!v\%f0!wM%4=i2E1b!{e$Ef0g03fVS4>g046CS4?f2O1O6S4@!w:&4>!s]&AQ1?g01Y_g046hf3!vd$g047IO3Q!t<&>!wl$Rp-0f0Q3rQ2|n0112E0002!#Ho$F1e!tH$FS4Bg01ZkS4CQ3Sf1O6Q3rg01l5S4DQ3r!ww%Ei2G2H!v<%GS4Fi2H1!#8X$HQ11!tS&ei2I2Hb!sK$I!sC$Ii2J2Hi!s2$J!s+$DS4G!vI'8Q!s2&3Q47!yz,4@Q!u[$!z$,3!#Cw%Q4F!tB%!t1/!t'/Q1@Q46!#7l\g016NS4H!sn$!s+-3;f!y`+O4!s2;!#8OC!#7HWg01RkS4IQ!#I7%BO2S4J!#8D'!sc?4J!#BC/O7!#9w+M!#7=O46f2!#F]8!wl-8!wl&f8f7O3!|WM!#N^,DO4!s$'!#53+!#59'!#5/,VHS4K!#5/%!{~&LQ4!#4,7MQ10Q!s+%!sj%4L!|a'K!#4u%!#4rB!ym&4L!s;/!#76$!#Ct$!#DP,SRS4N!#92-!sA,TmS4O!sA2!uL,Q4KQ!s`,!uO-P!uO8!sd7O!sd6Q!#8;$!#F4-!ss?4P!sv8!vCJ10Q!#8&&!#GM/4RO2Q4Q!v];3!#GVI!#U}&!#DU%8!#zU-O1O1S4SO!#V6,!s4$!#V3-4SO2S4T!ux1!#V0/4S!#V02!#V,/!sb0126p-0!#9gD=!~TVlQ4I!#Cx&dO2S4U!~O'!}x+!#T[82O6S4V!~;B!~5$3ef1!uB-!~+$0Q3t!ua$!#wc'Q1AQ1qg003NS4WQ31O1!#@t$!#I%,!#f3$O1S4XQ3!sE&!#CE$0Q3k!sQ'8Q!$$O$S4Y!sL&!wF&14!t3$!tA,2o!wy$!#Wp'4ZO2S4[!wD$O2O2f9O2!#3eFi2K!#Rz%!sU%Ki2L!s7&!#4M$L!#4/-Q3u!uw=Q4W!#DA-!uz+4X!#DX/!up&w!s+$!zE$4Y!sG2!uk>!#DC-!us,\O2S4]!us+!sf%e!#hb&rQ!#WH/CO1S4^f0O!#cR'0=NS4_f0Q4^O2!#E#$4`O2!xv$5Q3z!ts$^Q1pQ1G!sJ$S4a!sd'Q4_Q4a!s`,!#<GI!#Y-&@g02_HS4bQ38g03dhg02a=S4c!sA%bES4!{B$eg02_hS4fg02`TS4g!tI$eQ!sO'afS4hQ!s%&d!yZ%i!vl$3g02bdS4j!wA$!}@&O3S4k!}E+!#=W%!}K%f1Q!#`G$2O2O4S4l!#=IZK!}6;4O6S4mO7S4n!}a,!#>MnQ!#>H+!#pD%!#XZ&!ta;5O6O7S4o!#`KN!xw%pQ3Gg01?XS4q!#UD$]JS4!z1$3!#4M&1FO2O3S4sQ4pO3S4t!#?S&8!#?HBi2M4__x!zI%M!#4G$i2N4__p!s:%N!yb/!|a$U!#K;$!}_$!#Jm$2O2f4O2S4v!{/-Af2!#j4$!u=%w!#;95!#@Q$M!#5Q$!s+$Nf0Q14!#l=+3!s}$xQ1=!s:+!#`Y%p,2HnO6!#41F!#3g$!#:|G!#VRA!#Cn?!wY$!wj$Q!we23fO2O3Q3FO3!wg$Q3mQ!wj+!wfA!w;$!#Y;$A!vu&0!sv$!#p?,!~y%!sB&1FO2S4y!w<&zO3!w0%f0!$#K$1!vON!tF1!#ZK$!tI1S4{!t7&|Q4a!#Li$1@Q4|!s+$`!#56$g03eTQ!sP&Q4af0!w}&H!#E7$!yI&r!#5G-1r!#5G+O2e!#7J,fMO6!s\-o!#CQ-!sd+!#7x+!sl-S4}eQ4}e!#P?%!sT,b!#6[,4;Q2a!#Fw+!sJ-1q!t^/!#E#+`\S4~Q1UQ1@p,1pO3S50!t[/50!sa/S51eQ51eQ3b!sI$PQ1SO1g01a9S52p,2X'O1Q1aO3S53Q!#Y}%!sN+Q!sI,52p,1XO1O3S54O2!uK$gQ54!#vM%31O!#||$!s_-!sU$2O4O3Q3tQ!t,&vQ54!#D/$!sT-!#x]+55!tM31X!#x=01SQ2iQ1Sf0g01bTS56!tq&O3S57Q3rQ10!sH&2Q56!u+'!#Ya&Sf2!#zY$O1O2f0n010!s#%i2O2Hx!yY$O!s+$3Q1SQ57!su,1!su81!su,!#3q,!#y0$39!w5'dHS58!v1'Q1?!sA'Q58!w$+!sF'!sb0Q!#|<&!s\4!v7%j!v7,!#6,${Q45O2S59g047oQ3~!#Za%!vr'1`g01hTS5:!y[%O2S5;g01i4S5<!yn'3ridQ4^O4S5=O2S5>Q1`Q5;Q!sH22o!#C>&qO2S5?!#@m0f!x?$@!xq$2O3S5AQ29!#WQ,iQ4=O!#q,$EQ4A!#Wn+4BQ!#W?$0O6Q3rQ4E!}v$G!sQ$H!s_$AO1eQ3}Q4?f1O1O6S5BQ5!#6rg!#=NPP!#dQD!#T;9o!#;qBQ1@Q59Q3q!#:`-f0f8f7!#G1H!#6U%3q!$-J/59Q5A!ss$!#Y6&3_!$-k3!}6'!xf=5?f0O2O4S5CO2!$0^%5!~2/!s_=Q1b!s`%D!#Gc$!#G9/1bO2S5Eg049N!#6m-1S5FO6!t5$Jf2f0f1O!vR%HO6g01ebS5G!{S&3r!~d$!#5D-g:S5H!#5D'!th0g01iTS5I!#6Q0J!{B&!#6L%S5KQ5!|9$L!{3'MO5eQ5GQ4LQ4L!tB&!s;$!tr%!vz&!}K,RO2S5N!sX$PQ4Q!sX-!#S$-eQ1S!wH0!u+/1Sf0O2S5OO3S5P!wo3!s4+f!sS'3O2S5QO3g01n3S5RQ!#B3'59!#4l%5!u~+Q!uj%5K!}{20O!#G^$5SO3!#Ja%D!#5A&!#[S$!yD11S!~V%T!#rs%!sC32O2S5UO3g049o!yD,S!s1,P!s4$Sf0f0Q5=i2P1a!$7l$2!$7l&P!#TW%FQ5>Q5Q!$5#'SQ5=f3!tG&!s3$4O3!ts&!s5$5!#>r%SQ5=!s+$!v271Q!ub3012P!s^0!uO15OO3!sq8Q5=!sr0S5VO2i2Q2Hs!x]$Qi2R1s!sB$R!vK7Q5=!#L_%ADS5W!wl$VQ1bQ3zQ3_!t2-!x245E!#<h$S5XQ3`!~>4!s\%C!}n0SQ5DO2Q5EQ5FO6Q5XeO4O4!sG$Qf6f1f5O7f6f0O6i2S2H!#C`$S!sF$Gf0!#Cp%!#7J%!s6%012Hn2002!x%%000101!xV,!zo,0Q5U!va:f4Q!z87!s4$2Q5T!sd$!#?_-UO2!tZ&!#hz$Q!v}'SQ5P!t11N!t1&2!t1:112Re!#\;&bO2S5Y!#h5J!#[gw!#On$O!#[\2!#[AH5Y!#[A4!#?7'p,2LSg01nMS5Z!#[7$!#?B,!#9gP!xf%!vU&!#aH-!t>3Q5Z!#YV0!tA-!#X@'!#\?'!#vD&5!$CG$S5[!s:'PQ1UO1g01ohS5\!#AO%1`Q1UQ5J!#7S$]!sR1Q5\!#6U&2\!s8$O3S5^!sK-!#6z&!#ET0S5_!yX$k!s%$!sS+kO1Q1R!}9$kQ1lQ1]!$X\'Q1kO4S5`Q5J!$XJ-6!tn$k!#7u$aO3S5!$%S$?g024;S5cg025VS5df0O1g0270S5eO3S5f!v#,1GQ1Hg028KS5gf0!#;j$hO3S5iQ11!~f&4[O2S5jQ1G!#\8$O2i2T1r!wj$!#\K%!s$%S5!uH$3j!u{<mO3S5l!sE6!vg,!vC&m!w4<!we'O3S5n!sL6!w5+!wY&o!w5$S!#7Q/!s8+!se+5:!s5$@O2S5pO1S5q!$IA%5p!$V|/5pO4S5r!$P7/!s:%s!$_Q$29dS5t!wl15pQ5!$HO$@f2f1!#>=&uQ10g02;?!sT%f0f!s=$!#~,'UQ!#?9&f0O3S5wQ5JO3S5x!sG$0Q3WQ11f1Q3]!$T6'!#;a$y!#ai$S5z!sq'Sp,1p!#82,wg02<XQ5y!#<W${!#86$|!sU$1Q5j!xi${Q1oQ5yO1S5}O2S5~O!#n:$0!$0J%3a!sD%60O2Q14Q60!#hC$6!#nc&!|{%}!#d9+60!#_e$Q10!#6E-g02>2S62!u:%!#:%/1p!}d$2!$Nj+O2O4f0!sj%!t0%2]f0Q2`O2f!t%&3{Q14!#Vs%!zp'U2v!#:H$U!tk%!t<?7O2O4g02?iS63Q2nQ1p!sA&!#S=&!wW$64O2!#S/%qO2S65!#El$3!t,C2!#_f+63Q65!s8-!uL%1Q1bQ65!vt&5!#nD&^!|{/O2S66!s71i2V3bp!$[M$VO2i2W2ip!s4$WO2i2X2!sB&X!s[/Q3z!#5r%3!$f1'!|\&1`Q1U!#HD$O2S67Q67O3S68!sM2!|z&!}&-69Q!~A1!~7&!~?-6:!#5\F5`!#Ik%!#5N-S6;Q5a!y[&f!s+$!#4\'?Q4[O2Q1GO2S6<!uX%!#4W$S6=O2S6>O2S6?O2S6@O2S6A!$6z~!$6z1p!$4@R3s!#bW3!$3jP!xJ$hQ6AQ2aQ3zQ68Q6@!#@x&UO1Q67!xo%69Q6?!s?/!x:'!sD%:Q6>Q55Q5WQ1kQ6=p,1rQ3z!w|/6;!#:,$p,1r!{-+?Q5cQ5d!s:$1Q5eO3S6B!}n,1GQ1HQ5g!sF%O1O3Q6<O2S6CO2p,2H!t2$6BQ6Cp,2Kr!#EX$!$RV,@!sq2f0!sj+!vi$!#ne$IQ6<fN!#o^0!yC'1Af0Q4Z!{n$1G!s]+!#eM~1@g01`9S6DQ1@Q6!#Bt'pO3!#ef&t!s=,3FO3O3O3Q3GQ4s!#eUL1!#YN+!#a_$AQ4z!u`'4yO2!#e9]!v[,Q1r!v\/!#cz36<eO4!xO+p,2LrO6!$'1+!$'7%5ke!#`m$!#uS%0Q!#Bv$!#BP$!#B1$!#Ak1!#@y$!#@X/A!$:^/FO2S6EQ5hO3!#@W,]O2S6FQ6E!#5S&!#@R4!tS$x!t+$l!s+$m!s+$n!s+$!#?1B5u!s+$v!s+$!sk%z!s+$!#<G&6FQ!#<41!$=B+60O2Q61O2Q!#7~2!#7w&!#7q&!#7k4!wB$!#U}&11!{;+g02C4!#:#&!#9v$Lg02A^O2S6Gp,2NS!#N]%!#Vk3!sl%\!v2$!#:k76GO4Q1b!#H6&!#Vz'!#=j$U!uh&5!$S=$14f2!#XZ&2Q3c!#@/$O2S6H!#B_,@Q1UO2S6IO1S6JQ1!w&$6IQ1T!sB$WQ1ZQ6IO4S6KQ1]!s:3Lf3g02D[S6Mg02F6!un+O2!#Bg&6I!u9$@Q1U!#Bg,6NQ4Dg02GTf2!$z;-2S6OQ4<Q1Pg02H0S6P!#:='6P!$zN-Q6PO4S6Q!#I+/6PO4!#:\$g02ILS6R!#DC-PQ!st%?Q!u_/6KQ6Lf5Q6MQ2HQ6PQ6PQ2I!sQ$g02K_S6Sf0O5!uE74f3O4O2S6T!$hh&f0Q2\!sb$!xW%6!t<94!t<7Q6S!sc'!t=93f!#ei%Q4<!u97g02M:Q6KQ2P!wn1O2O6!sW$?Q6Jf0!s~35f4!u=%U!u=2!y&$Vg02M!yz%!y%,O3Q2M!s4/!y1-O3!tO/O3Q2=!s40S!s40U!s40W!sz0WQ2Z!s7/6If5O=!vs+6VQ6T!v++6V!uY$PQ6I!$AB-!#\p-0!$2I'FQ4CQ6U!#hx1Hi2Y2Hc!s2$Y!s+%!~X&Yi2Z2H!$s:$Zi2[2tk!s2$[i2\1v!s1$\!vY%!t~$!}C$6HQ6NQ6O!#zn3[!s+$\!s+$2ef3Q2Gef0Q2geQ5;!$yA5!#M-$5;Q5pQ5rQ5sf1Q5tg04:LS6W!$l%+o!$p{'3O1!{_$5!y_&3RQ5qg02e3S6XQ!s%$g02eQS6Y!#L^+1O!}o%g02enS6ZQ1b!#HS%!#HP'!sI$0!#HK'[!#5F%fKS6\Q4_Q6[!#vi1b!sH'hS6]Q2n!sH3S6^!#:l'!#Nr/p,1gQ6^O4O2!us7!~5,!#rh'20000S6_!$|@&Q29Q5q!uq%Q!ul'Q6YQ!#O:$2Q!uX/64!uN/`!#7$$!uI%`!uI7S6aQ!uG&!sF1S6!$4|,!uL:b!||%c!uO30!uO'5!uO7d!xv$?Q5qf0Q!u]+2Q2E!u]1!tg$6b!vu'!t5>!#IP%e!t83fO2!z5&6dQ6!$sf$!si5Q!z90!#>E+!z=5g04;i!sRDf0!$OZh!$b8EF!#C[A!#Ot%!x6+!$axO!#Fs-4!#>#$5!$6KRQ!$5'-!$4gC!$4,D!$2oKOQ4IQ!$26M!s+$!$2-%!s+$!$1~04uQ4v!#b1%!$1QM!$1@6W!$1@T!#g$%r!#GL1NO6O8O6Q!%3:%5!$zG$g04=M!#9Q$!#6n4!|A+6!|A%g!{}%!uh$!sP$!|=&g!}>7!#CV%cQ!|x3!$0C%ReQ2EQ6QQ6RQ!%#<,3O2O1S6h!}C%!sE$!tQ'Q6h!$zB&l!#TU-2S6iQ1n!s@%!#_#+g02jDO4S6jg02k^S6k!sX,!t&$jQ!s9&!t&$!sD,!t2&Ug02m9S6l!s]11UQ!s9&!s]$l!s]4!#C^1mQ1j!$|G'2nWS6n!sw2@Q!s9&!sw$n!sw239!#F/&@!v9%og0303S6p!uE2oQ!s9&!sm$p!sm/!#SG%@g031QS6qQ!%AB+O1Q!s6,3O1O1S6rO3S6sQ!#L`&g034FS6t!s\2t!s\2uO3S6!#b0&2kg035eS6w!s\2w!s\2xO3S6y!s\/7IS6z!s\2z!s\2{O3S6|!tp/8iS6}!s\2}!s\2~O3S70!s\/:OS71!s\17!%DM/1S72O3S73!s\/<:S74!s\24!s\25O3S76!uN/=`S77!s\27!s\28O3S79!s\/?DS7:!s\2:!s\2;O3S7<!s\/@hS7=!s\2=!s\2>O3S7?!uN'!#Lf,1SO4S7@g03BNS7A!sm2A!sm2BO3S7C!sm7@O4S7Dg03CjS7E!sm2E!sm2FO3S7G!sm&!s\$EIS7H!s\2H!s\2IO3S7J!wb/FfS7K!s\2K!s\2LO3S7M!%J?$H?S7Ng03I]S7O!s^2O!s^2PO3S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^!~k%Q6r!#^2%vQ7]!s:'u!s:&yQ7\Q!%1b$6x!s:&|Q7[!s:'{!s:%70Q7Z!sb'~!s:&3Q7Y!s:&7!#eM%76Q7X!s:'5!s:&9Q7W!sv&78!s:&<Q7V!s:';!s:&?Q7U!s:'>!s:&CQ7TQ2EQ7@Q7B!s:&GQ7S!s:$DQ7F!s:&JQ7R!s:'I!s:&MQ7Q!tZ'L!$<7$7NQ7PO2!#ZO2!#Z[/10Q6sQ7^O2eg03K!#S{%fE!#X3+!$>r$3LPS7_!x%2`O2Q14Q7`!#iX%12Q1DO1S7aO2S7!#F[$7c!so/!tj%14Q7L!$o^-!#LU$!#bl$@!#TS%!s:$7D!#V#/!{d%df1Q7I!#v?%@f0O2S7e!#c9%!t6&f!tI$f!#W^$7a!t7'3WQ14f!$q%&O2S7g!#?#,!#M\$D!t]A!tL%FO6Q!tB$!sg7!t$%h!tA%7cQ7h!uv-_!{u0S7i!v-&iQ!vO'jf!s\&f!$%v$Ci2]1C!s1$]f1f0O2n201!#>;%1!#QA+212HQ7j!#\8-4f!#r1%7kO2S7lg02ZDQ3RQ6\f1!$xb$7mQ4>!ui'!~P$!sE&f0O2Q4>!$@6+!#uR$3O1S7n!uk%!s@,1f0O3!#X^$!se%2f1!se&!sQ%S7oQ7n!sF,3f2!sF0g03g6!tC%f0n20!#@k&1!$+d%0i2^1y!u{$^!s+$3!wY'o!w;$^!s+$3f0f2Q31!#GJTbQ38Q4fQ!$VC%c!s+$iO2g04?7Q1@g04?`!s-%@A!$L4'eO3O3Q4j!$VC-!#H;M!$>P94m!$>PC4IQ!$`i'!$>P-!#I%D!$};\!$~p&O6!#IBc10f2Q7kO2Q4v!yr'Q31!$gN>!#IT<!~N$9O2!#I['f9f8!#IXS!$n8%HO4Q!$v7'7m!$uq1!#;V&N2S7!#DE%f3O2S7qQ2oQ!s9&3!$s~$RQ1@f0Q4ZQ1b!#Hz1!$@{&E!#OG%!s_+!~^$!#oI$?!s?$qf0!$6_/@Q7rO2!t;$rQ!$wg%@_Q7rO1O6!}-$!~4$!$Qf+i2_4Hsc!#]@$_i2`3!s3'`!st$l!t8'!uE'1!t,&!ta'1!uB'!#3:%!%$n-4\!uR:!w|+`!#gw'!#6L<g03Pm!#5l/!#6[%S7sg03Vc!tX&Hf2f1f0O5i2a2H!#^g$!%Cs$\!uG,1@Q7sQ10Q!#8K&3dO!%'s0!#7K$`eOcQ1KQ3zQ1KQ1zf0!s1$!%g,,yg03YdS7tQ2e!s<%Q!#Mq+e!uv$!#K`&!s6&g04A!#On$!%Mh$7!#Xi%!s9%!sd+!#<0'2Q6mp,2TFO5O3O!#uD$OQ1xf3!s1$eQ1w!y7$\Q2fQ1\!vb'Q!vb&!%Pu0!$@O$dO!%WD1!sS$d!s1,!si+f0!sT,!$S}'!sT%O2!t-6Q2fO6Q!%Vu$2LQ2NQ2OQ2QQ2RQ2TQ2VQ2XQ2YQ2[!s\$!%PW'!%Pi%O?O6!%Oy,!$~m$zQ1hQ1v!tK$f!#?A-2!sB$jQ1uQ6m!s2$nQ1tQ6i!s2$sQ1IfNfO!#@Z2i2b4INV'!{_$bi2c7Egroups!s7$ci2d3GAI!s3$di2e4MR'g!s4$ei2f6Emeta!sQ%fi2g3IS!$>:$gi2h2I!$@2$h!#<m'!{Z%1!#<m-0!||$i2I!$@N$i!sREj2IL!s2$j!sREk3IM!s3%k!sSEl2IA!s2$l!sREm3IR!s3%m!sS?!#3R$n2E!vA%ni2o2RU!s^$oi2p1!#8:$p!siCo").
Qed.
End CREATE63.
