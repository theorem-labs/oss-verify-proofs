(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WCreate2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import STree Malloc KInv MI_Inv MI_Kit MI_Arith MI_Geom MI_List MI_Ext MI_Shadow
  MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_Read MI_WFree2 MI_WGroup MI_WCreate MI_Cnt MI_TF2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WCreate2 () := KReplay.lz_vm "#$|MC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4Spec;MI_WCreate26AG_TOP9top_factsC56Stdlib6ZArith6BinInt1Z3mulC9!tOh6Malloc4UNIT!syq:size_classI47Corelib7Numbers7BinNums1Z00!tErget_stride!tE,4Init5Logic3and00!vy<2leK!t|?2!sD=8positive03!sKG2!tm82eq!tl>3div!sC=add!sz9or00!taG1!t&=sub!v6@!sa=2lt!s}=pow!sC<6modulo!y5q;round_up_pgI!|Qqmeta00K!s{v1K!xE19Datatypes6option02!~mraptr!tCD1!tCq9mask_upt!xamI_Inv4INVL!synTF23TF0!tsq2MRI!w6C0!zorghdr00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#81=N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!{7q8s_groupsK!w~v!}3r4optr!syq6active!zsq5lhead!#>sr8get_head!uxrs_tick!#DZ|8top_INV3I!#4;o5inv_R!#3vm!s|,A!s|xM!s|xL!s|xG!s|xS!s|s6!s|$H00C!#E%68eq_ind_!#39j!{B/3agG!}>q<m_set_maplen!t%q5meta0K!#IA:1!~Z}7top_MR4!wHyt!s}v8agt_MR_m!#AqmCnt=c!t,$d_mask!#S;<6shiftrC4!sF&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!tP;>pow_pos!sN&!#Nj74True!#Oh=:pow!sf&!#Hn;4list01I!u/5:ZM!s1';!t#%!wD$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!wj8!st13Op2!tg8!sp2!#Qa<!vb%!t[F4!wl<8B!uJ&!sH6!{A-CZ!sT$Checker_sou!xI?bool00K!sFA1!t@A=!t@0C!{9<4find!~:<7testbit!~w85Fals!~x?5ldiff!x7I6!#ZL<!#8Hk:!#8H+;INVL_!#7M$!#;q8or!w%-5Lists4List2I!#=Fq6m_prev!s{tnext!#?@r_mem!szq:m_freeable!#MWqm!#B<w:m_last_idx!t#q;m_sizeclass!#F_73not!|ZI5!thq7m_avail!s|tfree!#R>l!#_@$tbit!~/83and01!vx86!#JY$!#5\<div_mo!sG==mod_pos_b!#8#?:comparison!#8,=!sL/2K!#Bp<!#Yee3Lib9LiaTuning9zify_done!#>+E6!#;|D!#??F7!{8I!#=:E7!#l{=N!#?57!sg23C!wX;3sn!zer7x_fresh!s|q6x_idl!#:n<2!t=tzomb!}wrone5!tvtpe!#BN>prod!#BN>!sF$1!y5=fs!#sV<;le_gt_cases!uMj!#T$/one5_A!#5,79False_i!z{l!tG5B!#y$9x!#s|r!#e;%1!y0torph!#g6p6region!#g7r9s_!t#%s!#i5qrkin!#i5s6r_kindK!tyw3!tyq5r_!#DTs7s_slots!zmq5hos!szs6sstart!twrknown!#5j;4la!#<?sbyte_of!#c}9x!#tKr2IB!#6Su>!vV$_noshadow!zRrr_cells!s|q!$4K$!t}%!x^+N!x^+Nat1N2lt!#6aq!t?%!#vrss!u@'!#||%!$$u%;from_!s2%!#>D;2i!#wQq7!u[&!$%D/5empty!#~l/:gmap_!s>08fin_maps<!$#'$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!$$o5finmap!#6wsmetas!$+q0insert!v<4:map_!sB&!tTp<get!tV$_rec!zbrupd!t%$!uD46!xu$q!#6VmKit;aptr_!$/#0!vr%decide!s:0:!s:%_rel!#DF16Specif7sum!#cc$!s^'7tactics<f_equal_help!uQ4@!{,&!wr%_eq!sHCne!#U?;sym!vAq@!z1&_!w`+!#8gt9ag!yg%!#Jbv9land31_id!#qvA!#SK6!#qv:!#l-D5Psatz!#VG7!sO82!tl<3nat!sEC1!u2N1!w'v:agt!$6:%!#99;4andb!#<4;3eqb!$EM<le!sC>!s`Atb!zp{!#G&p!#Lu$hdr_havoc!$>yqarea!#?7r7s_area!#BQrs_next_r!#?Xr8s_secret!t~treserve!t~sc!t~x5s_ct!#lLrc_init_don!#oNq@c_free!#?U$!$>/t<c!#lk$!#:xn!t%&B!t%/!$FI$!t/qG!t/0are!t4xBc!t-&lloc_shift!xPt!u7,!xPu!t,0t!#rFsB!wK4s!~dt!$He$!}htunmap_s!#Gzm!t$$9c_bounce!v#r5c_seq!#;]p8brkstate!#;ar5c_brk!szl!$Cg%a!#7`t>c_mmap!#3@$e!$P_q5usag!zwk!#B]3!t'o!u#&7c!s|%!$bGrctx!yxs=se!uy&_!#Vel!w&/7agt!z-p!{'$=ia!u+&keys!u,{!$`|pTF28TF0_ctrl!#rVw!#zXnCnt=nest_ok!$<7$!z5size_to!$s-$!t&j8MI_Arith@!$t1+!$,C$!#O>;8sub_diag!#3dvland63_!#KGm!w^%!uT-le!#T`M3!$<X'!u}&4Zdiv:!$Lj$mu!$qf=8mul_comm!$AeA2!$2<<eqb_neq!#U,<negb".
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
  ltac2:(KReplay.run1z (kr_t_MI_WCreate2 ()) [] "#'mhp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001TS10g0021S11g003DS12p,2scO1O2S13g004]S14g005;S15p,3mr'O1Q!s9$6TS16Q16g006oS17g007KS18g007iS19O1p,3cntO2S1:Q17!s4%Q!sG$8NS1;Q!s%09O1O1S1<!s,%=O1S1>O1S1?O2S1@O2S1A!t;%93S1BQ14p,2mlg009MS1Cp,6neededQ18Q!t%3!s%%>O1!t&%D!s/%!s3%EO2S1FO3S1GQ!uE$Q17!sj$!u6$2mlO2S1H!u5$2ml!s@$DO1S1IO2S1JO2S1K!s[%g009jS1LQ11Q10f0!us,MO2Q10!sf&!t>$NO2!uB%:GS1OQ17f0f!w9$P!tL';Q1;g00:aS1QQ1Q!v=+RO1S1S!s2%T!wr%2S1U!sv$Q!v5$g00;FS1V!w5+!sb%2S1Wg00;cS1XO3S1Y!t8'!t,%;!t3/Z!v;'[!t0+\pB1000S1]!u/%<AS1^Q1Mg00<]S1_!u''!sh&`!wM-Q!s?/a!s,%bO1S1!t#$d!u1&!t[%!xe$ef0O2S1f!uI/=:S1gf0Q1eO2Q1XO3!sC+Q1Ng00=ZS1h!xs+O1O3S1i!sJ$^Q1X!s?,2S1jQ1Bg00?4S1k!{8%g00@Ig00A^S1lg00B@S1mO1Q1lQ1mO1g00CSS1nQ1mp,1pO2S1og00D5S1pp,2aiO1Q1VQ1pQ1WO1S1qQ!s>+O2S1rQ1W!yh-sc!ym%9S1sO3S1!y9$uO2S1vO2!s$3i206stridepB2120i214siz!s4%1!uV$A!s+$!z{%!zI&Q!zD'Q!}j,!zM,wO2Q1NO2S1x!sU$O!sX$!~;-3O2Q1UO2S1y!sG$]!vf'wQ1!v`$z!t5'e!s^-O2S1{!w\-g!sz0eO2S1|!x$$S1}Q1vO2S1~O2S20O2S21O2S22O2S23O2S24O2S25O2S2!#3g%EMS27p,2X'p,3st'p,1Lp,2BLp,2LSO5S28!sO%F`S29!sJ%O1!t\'kg00H2S2:!sc+mO2!tj&3S2;!sN%g00ICS2<g00IeS2=!xg$K:S2>Q1mQ2=g00KNS2?Q1mg00Kbg00L@S2@g00L^S2A!zg%M7S2BO4S2Cg00MPQ2@Q2Ag00N1S2DQ14Q2Bg00NOS2EO6S2FQ2=O4S2Gg00NmS2H!t:$CQ!s?+Ip,1pg00OFS2J!uO'O6Q1n!ta%P]S2KQ!z['mO2S2L!z;%2S2MO2S2NO3S2O!uZ$4!u]%R2S2Pg00SES2Q!sz%f0O2Q!s3&2!}6$2RO3i223sc0pB1122S2S!w&%TZS2TQ1BQ!sk$V0S2U!sk/U!sk,O3S2Vi231h!si$3S2W!s^$@g00WGS2X!wp+!s1&2!}p$2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_f0Q1AQ!y2$Q1GQ25Q!s:%!s1$!{n%24!s:&!s1$16Q1xQ23!s:&!s1$16Q1yQ22!s:&!s1$!{T%21!s:&!s1$16Q1zQ20!s:&!s1$16Q1{Q1~!s:&!s1$16Q!{?$!s:&!s1$16Q1iQ1u!s:&!s1$16Q1jQ1t!s:&jQ1tg00X\Q27p,1!u}%3!{F5`f0Q2`!wG%Z?!sP1O3S2a!sA%[US2b!s@%!{f$g00\k!sT/2LSO3S2c!sB%^A!s>/2S2d!s>%_W!sZ6e!sB%`m!sB0B!tM$fg00bC!s;/2S2gO2S2hO2S2!zL$jO2S2kO2S2l!us%2aQ2lQ16Q!u%-2k!sB&!s9016Q2cQ2j!sB&!s1$16Q2dQ2i!s:&!s1$16Q2eQ2h!s:&!s1$16Q2fQ2g!s:&fQ2gg00cZS2m!~y%d8S2n!#7@%1p!#6#$!|Q$Q!#38%4!|h'oO5S2pQ1k!#3]$f0!#3K&i241mpB0124Q!s}'eOS2q!#@3&f!us$r!sa+Q!t@9f0O5S2s!sD:Q2rO5S2tO3!t9%g00h>S2u!sv$tO2Q2og00hXS2vO!#5P%Q2p!tr'eQ2:g00j!uJ+!t/%m!t32O6S2w!ug%g00kQ!sTCO6Q2;eQ2;g00lm!tv%1Wp,3HaiQ2u!#5l$nI!#C#3ZO1S2xO1S2yO2S2zO2Q!#C]+Q2zO3S2{eS2|Q2{g00ni!#9F32}Q17Q1X!#9{/!s9'!sG$~!s4'|O2S30!#@R$!#@X%31g00oZ!tf-EO2S3!sg&!#>p,!sj'E!s1,FO2!sr13g010KQ1`Q1cO2S34!#?^$Q1`!s[,cO2!s<'d!sf35!sK'`O2S36g0113S37g011O!s|%f1!xd$000i252Ha!xp$5S38Q36Q37!sf'!t$/!sF$9p-0p-0Q14!wP$123S3:g012SS3;O1g013?S3<Q!s3'_S3=Q14Q!s+$g014=S3>Q14f2O2S3?f2g014[S3@Q14O1O4S3Af1Q!s5-Bg0159S3C!s8$g015WS3Dg016;S3E!s;'6fS3Fg017ES3GQ3Gg017eS3Hg018ES3IQ!sQ&Q3FQ!sG$Q!sB%iS3J!sB7f4O6S3Kg019MS3L!se::1S3M!uN%:\S3N!v4$9O2S3Og01;?S3Pg01;fS3Q!sA$?O2S3RO4g01<IS3SO7S3TO7Q1lQ3GO1Q3D!t77Q!u59Q!te9Q!t`$Q!t@&XO2S3UQ3PQ!tl&<O2S3VO4Q!tL%WQ!uv:5O6S3XO7S3Y!tm,!t?>g01<iS3Z!tJ$O!tM'!#JK'3[O3S3\!tW$!sA+!#JI$RO1O1S3]O1S3^O2S3_!tl+`O8O8g01=!tG-HO2S3ag01=nf0f2Q2ug01>`S3bg01?@S3!{~$BQ!s6%`f0f2O2Q3cO3dg01@L!v5%f1O3O4S3di264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|=$9i2:4__x2!s4$:i2;4__p!sB%;i2<4__p!sB%<!|D/Q16f2Q17f0!y$&e!#Kz+X!{~%ff4O2S3g!s:$Vf2!vh/hQ!vE%i!~Q/!}U$9!s+$:!s+$;!s+$<f0Q1^p,2sc!#MX+2x!#NN%3jO2S3kQ1:!#75%3cntfzp,3HscO6i2=7__arith!us$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B6heq_ml!s6$BO4!#LL+!v:$VQ1qf0O2!vG%!v3&!uo$l!s6,0O2S3m!s6$4Q3m!x^+@kS3nf3f1!xa&S3oQ17f2!#F@&3p!vS/i2C1i!vF$C!sq2Q3nf2!sl-q!sl$Q1WO2S3r!w?4!se-3o!sh,3!z9+g01ALS3s!s`2!sf316!wt%ai!uX%t!y<&!tE$uO2S3vQ3q!s_93m!sS$!u`&O2S3wQ3o!sR1BQ14f0g01AiQ!#Pe13xO3!#P:2D5freed!wo$Di2E5avai!w~%E!wR+!sl1y!s>-rO2S3z!vx5!sX,!w$-{Q!wb1!u%%S3|!sf7r!s_-}Q!wW7S3~!wZ-{!sb0!w['Q!wV=S40!se'vQ3}!sA11!sA'wQ3{!sA1!#?Z%Q1rQ3xO3S43O2S44O2S45O2S46O2S47O2S48O2S49!#Dr$3yQ49!x2$zQ48!s:&!s1$16Q3|Q47!s:&!s1$16Q3~Q46!s:&!s1$16Q40Q4!#L#%!s1%16Q41Q4!#L#%!s1%16Q42Q4!#L#%!s1&|Q2{Q2}Q31Q32Q33Q34Q35Q38Q39!#4c+3:Q3;O1Q!#=r%Q3BQ!#=&%!#:U;!#:>EeO2S4:Q3PQ3O!#8E&4;!#;WZWQ3KO7S4<!#:QGQ3Og01BHQ3U!tI&O8O8Q3aQ3!{Z%6!#8Q$!#8H$!#8@$!#88$!#80$!#7w,f!w\$ff!x]$=g01BoS4>f2Q1X!#By0!#7N4f0Q3k!#7H%!#EN'f{!#7'%!#64$=!#6m$!#6b$!#6W$!#6L$!#6B$Q4>!#FK/XO2g01CK!#Mn$!#X3&3!#R{$!#Oq0!#HQ+2ai!sh%fhg01DiS4?!{3$m!sI&mO3g01ECS4@!s;+5idle0O3S4AQ2u!#V1'O3!#K{$Q1s!#Kg%2Pg01EZS4Bf0!#^G+O3i2F3mr'!vn$FQ2uQ2P!sC+2S4C!sb%Q4BQ1s!s^/e!ty&iO6!t98FoS4D!t91!t2&!sz,D!szRHDS4E!sz%o!su+!u%&o!#?Z$2PQ4E!s}&o!sx@14g01IXS4F!sx%!#=u%!s}-!#Au-!#3\%4F!t&&!sT'!t/<7Q1Xg01K1S4Gf0O1O2!t#'!~KB!~N`!#E}V[!~Z2H!}y&I!~bD!#EnHQ!#F|%!t0,JO8S4K!~GPB012<S4L!#CL1!w-$!wR%f0O2S4Mf2O2S4NQ3gQ3f!~P%S4O!~Y;!s+$<S4P!~b$Q1J!#fM+p+01Q!#Bg&S4Q!~eH!#<f$4G!y<$S4RO2!y7<6!y:+LHS4S!y:%Q17Q!s2%Q3^O2!yKL!yHs4HQ!#M,F!#85-!z9W!y/%\!y/&Q3`!#8O]6Q4MQ3eO2Q4=!#A9+3hO2Q3i!#8QL!#XX%+01Y!#8OO!t@+4S!xk&T!x=&T!x9&!xxC!#GH&4U!#tJ$ai!xy&!xvK!xs;!#UT$?!#U'/4V!y0[J!#=hB!xB$!#Q<$!#RO$!#s2%2S4WQ3[O3S4X!#>+&7S4!#3K+4Y!xiI!x`,!#H@%Q1Vf!#7:+2S4ZO2!#O7$3lQ17f1!xu$!#Y>/!xl&!#w{&!#<k&HaiO3!x^K!wo/T!xP@!#9d%MaS4[!#9d$XO3Q!#^[&!xW%1!#9s$!tp%012Fp,4Hai0!#9p&[!ym&\!sc5T!s_'!tO<!#mC$!za+[!#3t&^!s2&Q3jO2S4]!zq&G!ts%I!ve'!tQ'!#;p'QQ3]O1O1S4^O3S4_!sK-S!uW+g01O;S4`!s@'G!s@+S4aO1S4b!#LU$!#>V&?!ts/!#zF%Q3kO2Q1J!tV-!#C0$!tG%c!s<$YQ!t3'!#}%%!t1$dO1S4e!u9$!#6=Y!|3\3K!|3A4W!#Y},IO2!#;`'f!#\y[!}NEg01OTS4g!tF&3j!tF+O7S4h!#7pB4hQ4f!#7F^!#Yh$!ym/3lQ1^f!z;%O2S4!#}u$6Q3fQ1^f2!s>&Q17f3!s\&!#7lC1H!#=S$,2sc!#=X-!#7kGO3!|84\!|4&\!|0&j!|0&R!|+5\!zR&k!s:-T!zJ&l!z`+!sa$!s:$mO1S4n!{i%!#>dEP;S4o!}n'!s=,QQS4p!s=-!#Z'/RgS4qQ4of2!#U@-4r!#U@7!se2Q4qQ4p!s`2s!#Y|$4Sf3!#FQ$!sk=4r!sn03O1!#UMF!yA%Q!#Yn&!#5n%2S4tO2Q4s!sQ/O!#Xv'!#3G$g01T:S4uQ!#XQ$!#XF$!#Wd$!#W1$40Q4!sr$vO2S4wO2S4x!~{]!#B:D4J!#AvM4J!|h[3mQ4=!#Fk'!#@pD!#[C,P!#RBPuQ3zQ4x!vPK!#?rA!s1%>Q14!#Tc$yf3!#@/+O4S4z!#X,`U!#?o,OQ4WO3!#6e'{Q!#l^v!#lS-aO2S4|!t?+}Q3XO7S4~!x^,{!x^Ki2G4__x!#QO$G!#6V34!#4Y%1V!$9%$!~}-!vv$50f4O2S51!sN,2f3!#6KCG!yM=Q1qfL!#M0&!yPL|Q4wf!s1%~Q4vf>Q4u!}I%f:f6O4!s$'!}f$!}x-!#4A1!#c@552!#4~J!#c=-53Q!#gn@52!s_0!#4kI3vQ53!#4U8e!w_+Q4o!#CT$54!wu-Q4p!s<&5!#7s3Q4qQ54!u4-6!ujK55!s\-7!#7f%T!#7b@56!sf0!#7^UTO2S58O2Q57!v':!#;894!$9R$!$9y%f1O!$:T$1Q12Q4[f!$C+$!#>T$Q1T!s9'!#<x0S!s]%!$>R%!#EW-2!s>&O!{t%[Q4[f2!#Mx&1000Q1^!$;l$!si%L!ss+!#J{'59O2S5:Q1d!#9s&!uU%012FQ3kg01TUS5;Q!$?1&!#=]&!uH'0O!$<?,!s@$Y!tt$eQ1\!st'S5<!tW,!sW$L!$>q,O2S5=O2!tP-0124Q4uQ!$=5$!sc-!#bp'5=O2S5>!$=E$5?!#;=Bg01U1S5@!$&&15A!vl,1E!vh+!#HH$!sP+L!tJ$EQ1FO2Q1g!sj3BO2!#Kv&S5Cg01URS5D!sL/!#yH$V9g01V_O2S5E!$&E&EO2eO3S5F!|C,5B!#C%$5B!sE$O2S5Gg01WES5Hg01WaS5I!tQ3JeS5KQ5JQ5@!$,Z35L!uZ-e!uZ0!sR0!u\%eQ1C!si3O2Q1|!u[/MQ5D!sK1Q!uI,e!uI&N!|N$!z?%|!sn&S5OQ5HQ5I!tt5PeS5QQ5P!#8X0!#<`;!#<[,4O2S5Rf2!#Ud,5Sf1Q4yO4!#<`Ag01Y;!#;`UOQ3Pg01Y_S5TQ!#Ln%!#;n$Q!{8+UO3S5!$%M&!#nxGTO2Q3PQ!$&&'O7S5WQ!#nw\!$&e86O6S5X!#NV,5W!#C0OGi2H4__x4!s4$H!#=V64!~|%f0Q10f1f!xg$Y!#59&!#=B$!{V+!x,%Zf5O2!s\&2Q10f3f4!#5l+f5O!#=uHH!#={4!$UE&Q11!$JJ-+01!#D[&!u_%=Q1yei2I2H!$#N$Ii2J2H!#Y2$Ji2K2H!$$0$Ki2L2H1!s2$Li2M2H0!s2$Mi2N1H!s1$N!#>|D5<Q5?Q1YQ4u!#6$$!#je~Q!#iqNg01ZB!{yWg01ZfS5[!#uR,6!#IyQB012<S5\!ue0!#ir$1BQ14!#uT$3S5]!#=P<!#j,65^!#j,8S!#C{O!#c2@5AQ5CQ5FQ5GQ!#72%LQ5MQ5NQ5OQ!#51&!x4>!#5$$!#4q$f1Q3A!#4lC!wXBZ!v\$|!#c%$5_Q!wa/S5`!y%D!s=9!s_/!#5&E[!#5&%!#p;'5aO8!#Ktw[Q3PQ!#Ki'Q3K!#\i_XO7S5b!#5z+aO8!s$%!{5S!#r?0!#C>$Z!#cy,Q3h!s4&7Q1[f!#C?,!#rk/3O2f!#H&%50f6!#5p%[f4!#5n3!{uD!{r&@!#gP'scf<p+01Mp+01a!{z&8!{z%Q1\ei2O2H!#SY$O!s+$I!s+$J!s+$K!s+$L!s+$M!|PAO4!$Ce$!#Sv]!#SJa!#=D$!#SD%Q4gg01[!zl/`O2g01\0Q1bO1O3S5c!ye'!#XGB~!{|I!tO'g01\NS5d!x}$X!}Y$!t_$Q!t@+!#=&P!#<t6^Q10!#SI$Q1dO2Q51!s:&2Q1LQ1Vf3!#HO-e!s3,!sW&!#<^E!#sn3!#<Q1B!#6_N!#S3$sfjO6i2P2_!#?A$PQ4j!#K6-!#P`%f!#M\,\!#MX0\!#?F&4l!s+$n!#M1&\!#M,35fQ1LQ4T!v#/gO2S5h!#L}1!#cVAe!#LF%O!$6l'g!#LX'!$fM&O2S5i!uI$FQ!#Me1!s>&4!|#~H!#`c\!#[kE4:!|64!s[FW!{Q/!tS_4W!#:{1j!}fD;!~0O!#8u9;Q5j!u4%!}cd3mQ2~Q5!#7f/Q5]!ys%f!#GV/5O2S5kf6O2S5!$EV'e!#8k$BQ14f5!#A[%m!#8iM!#^\5|!$8K-4fxf|!#8h0!~'AQ1s!|;$!|/+5f!|'/5f!|#/!|l/4u!#Rf%1XO2S5n!|_-X!$p&,!#Bk@!#B;3!#B5$!|1,!#c~E!yd'!xF;Q5nf0!v%H!$69%!uF$o!#aG$!uN31!v&,!xX+g01]1S5pQ2@Q14p,1pO3S5q!ve0q!sa1!#{j2BQ2<!$r?%1]NS5rp,2X'O1Q2LO3S5sQ16Q4_!sN-Q!sI,5rp,1X!#;M$tO!#zu/!s_&cQ5tO2Q2u!sd+2LO2!#s{$!sI&k!sI$!#^\1!sV,!$<G+5uQ1mQ4@Q1mf0g01^dS5v!tY&O3!y+$!uF$!$=g$f!td$w!sV&1!$>5,5xO2!#X>&!s@$1mO3S5yO1S5zg01`9Q5wQ5xf0O3Q5y!vP$!sy$!tM-!su,Q3si2Q2Hx!|,$Qi2R1x!u}$RQ4Ap,3NImf0O!$Se$Qf2f0f1O7!s4$NQ5ze!xZ%!ts&Q5v!vo'Q5zO2e!s\%!su&2uQ3!wq+`S!sP&2!s>-Q3:!vK&!xU1!$+g&4tO2g01ahS5{Q4rQ4sQ3!s%$!xt0c;S5|!xQ'1ng01dPS5}!yz%O2S5~g01e0S60!s9%g01ePS61!zC06!#?$$L!z>'S63!#`j%!#v\%O2S64O4O2O3O5!#3y,C!yZ&!u'+3uO2S65g01e!wt$2aiO!#U^&!s5,!$Q7%!#=|%OQ3p!s:+2O2Q5!$Mc-!#jm'3!#fc&!$N#-!s;+!v93!zI'Q1nQ5~Q!uu'Q!ua%!uV%5f!#Wb$!uO'f0Q17f3!tu&g01fR!tW74!#h|&66!tZ0!s>,7!tWU4!tW,S68f7f4!#V@M!#H#t!$5<$!#=h'S69!#<NB!#Ms,!#N\Q}Q!#]U/!#O'<69!#=4&!#=2SB012<S6:!vU31P!zw$l!#NJ'Z!#NJ$6Q5!x{%!w_%!#<`L!#NQ$S6!#<i$Q17f:Q1WO2!#WO&aif:f6f9!#<jNO2Q67f@f5!$H&~!$H&:4J!#T%0!$FVV!$FS23m!~F$!$F5B!va+;!$]6$6<!#R;$;f:!#KNNS6=f8!v[CQ6:Q!w{'!t6&!wt%;f7!t=+!wtJf0O4i2S2Hf!uu$SQ4`Q67O1eQ68Q5;!~x4!#<\'<Q1mp-0f0Q3sQ37i2T1on10112T000210!s#$i2U1!#9c$US6>Q5H!#3aA5!#3a&f0O6Q3sg01glS6?Q3sf0O2S6!u5%L!sy$M!t{$8O1eS6AO6!#;B$!#Lg$!#7H%3O2g01hKQ66Q67Q68Q66fHf5Q6=f0O3Q17f5!#88&!#4q_!#m0/?f3!#_913Q4yO4O4f3!#mN%1O2S6B!#_Lb!#le$SO2S6C!#l+/!#Mm`VQ4gQ6C!srK!$'e[5!#Fe+!#m&/X!#67^!#6437!$i1%1^!$'2$!~3$!z$$f7!#6&R!{T&kf<!yL$!~A%6f8!}&O!s+$M!t{$5!{#$6O1ef;!#<3R!zCC!z8&2Q5RO4!#t@H!#<UC4g!#<U-D!y0Z5X!#SXC!$33'5U!#gi$6E!tE+F!zQ~!|a'Z!$Bm'!#tx:7O6S6G!#>ID6DQ6F!#>IYH!{>@4Q1^!#_I&6f5!#tl$5!#{y%6Q5kf7!s0%1^!#>Y$Q17f4Q1Vf5!#_U-!#>oMH!#;76Q1Xf:!#>r'3cntf:!#6{$!#>x+9!{~GO2Q!#7l0n2001000010211000!s'$!sS$TQ5{Q3{Q3}!#Gs4!#K%-!#9a>!#JI%H!#FG&IO5eQ5{Q52Q5!#Hr&!s;$i2V2H!#^d$V!s+$!$0o'mQ58O2S6J!s^$6Q57!s^-!#KA-!#`Q;m!u0<1m!%=9%6Kg01ieS6L!xe'!$Hf$m!$Bt'3!#bb&BQ1mf2!uh915f3!$`#$O2O4O3!#SZ%C!xn'i2W1s!t|$W!s?$FQ1mQ6K!#>B-!tn,!#=a'1mf1!#=C'Q6?Q!tt/65!ta&3!wK<!t]&S6M!t`/f0O!#{7$Ni2X2Hs!s>$X!s+$W!te&!t60J!uq,M!uP5!uK%!wI<!#>i$!$Z}'Q1B!#RT&p,2LSg01j?S6N!$5G+!#Rl+!$Uy/!sp+!#Gi$3EMP!s?$P!t1,T!t,5Q6N!#gk$!s|4!$V>@4bQ!$6b'5q!#_\$6!$MF$!yg$2@O1g01kUS6P!#U#$Q1nQ2@Q62!yl%Q!sR1Q6P!z;+l!s8$O3S6R!sK,!xp+!sr%!$m=&S6SQ6Lg01ljS6TQ6T!sX,6TO1Q2>!tC$TQ2?!%H;$Q2DQ6TO4S6UQ2H!s:3VQ62g01nAS6W!%?H&!%Gu$6T!#D/$!u_$Y!t4%g01oYS6Zg020oS6[f0O1g022DS6\O3S6]!vB,10Q4G!$94$EO2S6^Q1hg023ZS6_!xg$1S6`!#u`%!z^$5:O2Q6^!#5y$O2i2Y1r!x>$Y!s9'!#6h&4a!vD<oO3S6!sE7!w0+!vd'b!wU<!x-'O3S6c!sL6!wV'!wz'd!|&$m!|6$!|3'!s8+!se+5}!s5$4O2S6eO1S6fQ!%M`$6eQ2?!%LU+6eO4S6gQ!%Li-!s:%h!%Li$24nS6i!wr2eQ60!t-%f2f1!#6`&jQ16g026D!sT%f0f!s=$!$TR&2@Q!#[2&f0O3S6lQ6!sG$!u,%!$aw+4S!%D%&3f2O2S6n!#5W$S6o!x_'mp,1p!#3|,lg027XQ6n!#HH$pO4O3S6q!sU$7!#5{2!$?Q%!s0$!#;o-!sN$pQ15Q6nO1S6rO2S6s!#<S%6!$`O%3O1Q4[!sH&tO2Q1^Q6t!$WX$6uO!$AQ,6r!#sN+6t!t3$3Q16!#51-g028mS6v!uc%!#6D0V!~V$8!%[`+O2O!vW$!t0+g02:AS6wf0Q3^O2f!t-&3mQ1^f0!$Y'%!{C%Z2v!$LB$Z!tp%!tA?`O2O!t&$_S6xQ1CQ1V!sA&!#gV&!x,%yO2!#gH%!w:$zQ1X!uY+!uHA!w8%4Q6xQ6z!s8-3!wv'XQ6z!vy&zQ1_Q1`!$=;%!s$,S6{!s71i2[3bp!%I}$[O2i2\2ip!s4$\O2i2]2!sB&]!s]1!#8'%!$d?$4e!u4$O!s+$Q!s+$R!s+$SQ6LQ!#5V'!#4N$!#4,/NQ6`O3S6|!z-05fQ5=!t|%}Q1N!tB0!#3n4d!s|$a!s+$b!s+$!~n$!~PD!}/$Q!|v%!|[%!|7%!{f+6}Q!{-0!#q<$!z|$!zq$!vi3!vb'!v\'!vV5Q!$HC4!vZV!vL2!$J#%!vP%!vM@!s8$4!$:?&!wK+X!#;n%!%4{$!#6E+1nQ2@p,3ridO2S70Q70O3S71!sM3l!s-0O3S72!sI,!#Xu/!#8$+73!uU0!#;a66UQ6V!tM%Q!#;=-S74Q6!$MO%!v/21L!#qq'5>!v'&S75!v-/S76O2S77O2S78O2S79O2S7:!#X8BQ5\Q5^Q!$|RI4uQ6~Q7:Q5oQ4uQ71Q79!#ps%!vI$70O2!s?$2Q78!s?/!vb'!sD%3Q77Q5ug02<5Q6TQ76p,1rQ4u!vN/74!#>F$p,1r!~k+BQ6ZQ6[!s:$1Q6\O3S7;!xa-NQ1hQ6_!sF%O1O3Q75O2S7<O2p,2H!t2$7;Q7<p,2KrQ2m!$MU04!sq2f0!sj+i2^1z!w1$^!$sg4!$ob$!%,D%!%-E04R!%cd&!#zC$!sU/!#{:&!#s|%iQ75fo!t+5Q1W!#F-&!t&2T!t&+j!t&'!sS%!t$-!$'oL1!#Ve=5Sf!$>72!#]s&!w#$=O4!#Voa!$3h$3OQ5VO3Q3P!$4/&V!$5H&EO2O3S7>!#]?~!#Ul-R!#Ul+!#UQ0!u<E!uB&UQ3OO3Q!$N7'!s=%6E!$6C%!u]%!uG+!#V1Vi2_4__x5!s4$_!s+$!$LO4!$c,$Lf0Q!$LI$0f3!$T^%Q5l!#3h-!$++$!sE$LQ1Vf!%6C/!#AQ00f5!sj&!#VHK_!#VN$!$7--2ml!$733Q11p+01O!#_KSNQ75eO!$M%$N!~c+p,2LrO!$ck,!$cq+!#:Aa!#70'!#:5:e!$,p%!$u2'4n!t?T!#L=+R!#L9$7?Q!#L$1hO2S7@Q7?!tX=!tK$!#>I$!#?6u7@!#?60Q4\!#?4_!$w:=!#Z#&17f0Q59!uR$!#E4:64g02<OS7A!~#$1XO!$gC/!#6H%!sy2=O2O2g02=`!s{'!sr%HQ7AO2S7Bp,2NSO!$VP$!#[f3!sj%g!te=7B!tX6!ud/!wE%2@!vy&5q!}J%^!$A@$5qQ2y!vA%Q!#O?+4Q2@O2S7CO1S7DQ2>Q14Q7CQ2?!sB$BQ2EQ7CO4S7EQ2H!s:3Ff3g02?BS7Gg02@X!un+O2!#OG&7CQ60!t6%!#OG+Q6?g02B1f2!%s6&3O1!#D9$2<g02BMS7H!#A-'7H!#Ui/7HO4S7I!#Ui/7HO4!#AM$g02CdS7!%v`$!tT%2<Q!st$1BQ!uY/7EQ7Ff5Q!u2$E;S7KQ7HQ7Hg02EVS7L!s[$g02F2S7Mf0O5!uI74f3O4O2S7N!#<N%Tf0Q1l!sb$!x]%6!tF94Q7GQ!tA'Q!t<&Q7M!sc'!t=93f!$&+%Q5;!uC7g02GHQ7Eg02G[S7O!ww1O2O6Q7D!t_%f0!t'35f4!uB%P!uB2!y3$Qg02H3!sQ$!y2,O3S7Rg02HQS7S!s<0T!yE/O3S7UQ!t]-O3S7Vg02HhS7W!s<0Xg02IHS7Y!s<0Zg02I_S7[!s<0\g02J7S7]!s<0^Q2Bg02JNS7_!s?0`Q7Cf5O=!wY+7QQ7N!vj+7Q!vp$<Q7C!#zL,!#zG4!v9$UQ5HQ7P!#cU'!#9I$Ni2`2Hc!s2$`!s+%!#4S%`i2a2Ho!s2$ai2b2tk!s2$bi2c1v!s1$c!w:%!#CJ2!#YY-1kO4S7ag02JgS7!%vW$'!zc$L=S7cQ1!sa$!sG$LQS7d!s7+Q7W!sl1O4S7ep,1mf0Q7!%wH'O7!#DT+m!s]$!sz,Q!sV%Q2p!sW'4O1O7S7fQ7a!vo$af0!sW71s!t00S7gO3i2d1g!t8$d!t8>!%vs&2Lm!sf%!%RD%2S7h!sz2i!tS+!sp8!%xd:g02NH!t;/O1!s|&3S7j!t=&5S7kf0O7Q7g!v=&dg02O_!vp$!wd,O3S7lQ7S!s70m!#^M-O3S7n!{m$!s7-o!wb/O3S7pQ7Y!s70qQ7[!s70rQ7]!s70sg02P7S7tQ7!td$7t!s?&u!u~$!v/57kQ7iO7S7vQ7gQ1mg02QQQ!#j9$0!$?4%7wg02QeQ!#=c%B!#Qe$7t!sG&6O2g02R=S7xQ7wQ4`Q7wO1O2Q7xQ5yQ5z!#9\%1k!#7o$!tQ+!#aV-!{7%yf2Q7vO6!sM0!s<%gO6O3f!%AD$mf2!ti'z!$@`0!t8:7yf0!t#80!t#&i2e2k!}?%eQ2m!sk+1n!sR$kO2S7{!s<,!t4+f0!sx2!vs%gO6S7|!#6;&!sw51sO2!st6Q7{f0!s\'g02R]Q1k!sa1!s--7!~z$!%~j%!sJ%!#>O$!sH'!$Ap'!&$4/sQ1s!t2&4fmQ2oQ!&#B,!sz$O3eO8Q7|g02S:S7}!y_$lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ!yr&!}<+!~J&O?!w54!v;%vO6Q!s{Ki!zc&O?O6f3f0!#x:%Uf0O1!z$$zO1!v}/!xM23Q7iO6S7~!x%Gf4!x{&!wF%S80!t$A!#3}+6S81Q!sU181!xN7!t?5!sk-!xi,!$JQ&!so%O2!tK6gO6g02S\S82!weVf3Q1s!|Y%!s5%O3S83g02T>S84!s<'4f0O!$fB$mf!&/W$3Q!$5m$2!#uN$S85i2f3HeqpB212!$7u$NQ4`Q83O1eS86OAO6Q7~Q!tt[7hQ!sk&!uy5vO6!s~Li!sv'k!sv&i2g2NE!u#$gf0O1i2h1nn200112W!#~|$12U1112!%vx$!#{#$eO?Q7bQ7jO1g02TZp!#9#7!#?=%aQ7fQ7gO3eQ7bQ2w!sZ$V!&?q$!&0L@!sd&!#=m'!sl$S87eQ87!#LD12G!#7|%2=!s2$d!s2-!#>$,2=O4O4S88p,1pQ2KQ2LQ6w!#;C$3^O2S89O2S8:Q!&?8%!#=h$8;Q2G!z~$G!#=h'!t&%!so'M!sW'!#<l$8<!#;^&!#^T&2aiQ1!y[$!tx2!tY/f0O2S8=!tK0Q!sr+^!{u$GQ8<O2Q89g02WVS8>!#=P%!$4nQ14g02Y3S8?Q3;g02YSg02Z?S8@!sA%ZhS8!&C>$2[QS8BQ!s%-g02\0S8CO1O1S8!&PB&2Q!sb$Q!s]$Q8DO2!s1'CO2O3O3g02\OO2S8EQ!tD$Q8E!#^^&!#Z]$!$6I54yf5!%'f+f!sC17=f4!sC-!%+7,!$6mbUQ4g!$;i,!$c&_:!#^D,QQ1<!#qV%!#_\]6G!tAB|!tA$R!#^I&!t6E!$@8X!$eR-!#`_H3OQ5[Q5!&/}&!$x`[!%_cH!t6,!#cf[!%/t;8O6!$QBG!tuF!&3+'!$gz+!$:O[!#c<&B012<S8F!~X8!%6p$!$:\$7Q1e!%0R$6f7Q17f5Q1?O2O2Q5!#Fa$4!$:V$7!$p9,8G!#Yi&Q16Q5Z!$:{$8G!#Y@$!$h~&7O2f;!s7/!$z[$f6!%l@'1!$;A4!$;SN!#d1%!s+$<S8H!$;\%:!$t:-!${1+!#nW'!$;g$pf|!%iR%4Hai0!%cy$!#dT%=!#dTFO2O6Q2JQ2wO1S8Ig02];!#:qBS8J!#:t$2GQ!&Qi+Q8<O3!$fB05~Q1BQ!$,-$5~Q6eQ6gQ6hf0Q!$+]%'!#BL$KQ3bQ6fg02^YS8LQ!s%$g02_7S8MQ!$+3$2g02_TS8N!%Lc$Q1VQ6yQ!$gv$!x<$OO2O2S8Pg02`1S8QQ1gQ8O!#y$%O!%~w$!sl$`NS8RQ1C!sD/S8S!#aq&!$-;0p,1mQ8SO4!#C=$!u<8!#Db%Tn!$?R$0020000!ys$!$;Q+5~Q2mQ6f!ua%!uY%Q8PQ!tw-Q2pO1S8U!t{+Q!tv+8UO2S8!&a%%!tu<V!tu@4!tu%W!tu1Q6f!wk%f0!ti1LQ8M!$0\+1O!#a5$Q!wG/!$'s'1O3!wQ/!u3$S8Y!uS'X!$pM%!s>&Z!uN'!s>%S8[!#}g'!uK6[O4O2S8\!uN31!wE2]!uN-100S8^!#No-!#MM-!wK3!tv-15Q2sO1S8_!wK4XQ8_O2S8`!wKB`!wK71!wK2a!wK2!t{+4!#[m2!t{@!$?V&!tw2!s?'S8b!t{Bb!t{$!t]=!%tQE!#xj26B!$tVI!#<3$!#ul$\!#uU$!$MG&!#9%>Q!#EV$14f0!#tA%0!#tA7!}5%9!&kn'1!#5eFS8c!t'%!#t1%5=O3S8dQ5;!s:,!tN%!w^3!|=12!|=@2!|=1!$N/$!xE&e!|:1f!xD'!s>%S8g!x@Bg!|=%h!z@32!z@0!|:1!u@-!t>$8g!$G|$Q!sm>3!sm5!#IW-!v=0!~O$8[!u0-8\Q!}g3O2Q5=!#Ui$212N!$$R0!#66AtO1S8i!#666iO2S8j!vRBj!{l%!#5p2!t@;!wg0k!t;,!wg%l!#4{>l!wd%mQ!#8|/100S8nO3e!#Z]'!#7j5Q2wO1O6g02`k!#=8@f!%9YAQ4LQ!&/I'@!$S},p+01Z!%DCP!#6X-^Q1!#5{$!#4x&!$,<H!%IGU!%-}D!&?WJUQ4g!%B}+O!&?U\4=!#Ef%!$%5B!&?F9}!%l&O!w2&iO2!yJ+O9!|9+8KQ!ye$!tu$W!#Be+!#BG&!{7$!zw$8l!#z9&!zR6!#@P&!%%417IQ7Jg02bH!z6&st3O2!#b~$uQ6U!$9w-!%&=$!#jj+g02c`O4g02e5!sK2@g02fK!s;3!#y>0!&bL%2gd!s;13!#{;&14O2O1g02i;!sH-!$8S$!s`$jTS8og02kkS8!u2%2!#UV$qQ8q!$Fw0m?S8rQ!sL1sQ8sO3S8t!sO&2Pg02nYS8u!sO2vQ8vO3S8w!sO-308S8x!sO2yQ8yO3S8z!tI-31SS8{!sO2|Q8|O3S8}!sO/34S8~!sO190Q90O3S91!sO/4ZS92!sO23Q93O3S94!tr/6;S95!sO26Q96O3S97!sO/7ZS98!sO29Q99O3S9:!sO/99S9;!sO2<Q9<O3S9=!sO'!$#},1mO4S9>g03:ZS9?!s`2@Q9@O3S9A!s`74O4S9Bg03<1S9C!s`2DQ9DO3S9!&S0$BQ!sO$=KS9F!sO2GQ9GO3S9H!v_/>cS9I!sO2JQ9JO3S9KQ1Bg03@7S9Lg03APS9M!sQ2NQ9NO3S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[!{h'Q8q!{<%8tQ9[!s:'s!s:&wQ9Z!|K$PQ8v!s:&zQ9Y!s:'y!s:&}Q9X!sb'|!s:%91Q9W!s:&9!$BV%94Q9V!s:'3!s:&7Q9U!sv&96!s:&:Q9T!s:'9!s:&=Q9S!s:'<!s:&AQ9RQ2uQ9>Q9@!s:&EQ9Q!s:$BQ9D!s:&HQ9P!s:'G!s:&KQ9O!tZ'J!v,%9LQ9NO2!$732!$7?2!x6$Q8o!w^''O1O1!s6-3O!$Cb$!sQ,r!sQ2r!sQ92PQ!~\,!sQ&u!sQ=x!sQ2x!tO={!sQ2{!sQ=~!sQ2~!sQ<!~d,!sQ%!s6,!tz4!~f,!sQ&5!sQ=8!sQ28!sQ=;!sQ2;!sQ99>Q!~[,!sQ&?!sQ:BQ!~L,!sQ&C!sQ0S9\!sT0F!sT2F!sT2]!vQ0I!sT2I!sT2^O3!t#$LQ!~V,!sQ&M!u$2O2!s$=eg03B!#:x%f`O!$;C'!%AD$3D9S9_!tH2!sL$^Q9`!$Wi&?O2S9aO2O2S9b!sg/Q9^!sR&^!&4Z-!#@M$!#u%$4!#u%%!s:$9B!$7~/!#6Y$cf1Q9]!$4,$14f0O2S9d!vI&!&7N+!#_`%1!&7x+!$[n&S9e!#AL,c!$:I$!tSA!tB%\O6Q!t8$!sg7!t$%f!tA%9bQ9f!ul-_!wW0S9g!u|&gQ!vE%f0!sY%f!%@U$Pi2i1!$=^$if1f0O2n2!$s<$0001!$2I+212NQ!$?,8^f0!&:a&9hQ!#96&EVS9!#^3%f1O2S9jQ1LQ!s9&3!s9%kQ3b!~,$Qf1!%zi'!$b%%2O!$b%,Q1X!#\[1!%tM'!v1$!$\a&14Q9h!#qr$!t<-!&#^%!t9+p,!'=Z$9!$G_'!t+4Q!#S{0!u,+!u[$m!sr,2!sr+nQ5=!tu:012^Q8cQ!#S^7!tx23!tx/3!t++o!tx>!tm-!sd,9of0!t]?!%Kk%LQ!uD+9n!t2<!#Qa1Q9iQ2wf1O2g03Fj!u0%!#N[;1O7!$S^'!xs&!xf'9l!vS;ei2j4Hsc!$9[$j!s+$2!xM&!sq8!yY%\O2Q5g!yDD!$D[4!}C>g03HGS9p!|f0!}U'5;g03I]S9qQ8pQ2wO1Q9q!st>3Q9!&@<$!#3Y&2!wZ+4f0g03K2Q7c!sY,7d!s2-!$>_+Q14O4O4S9r!#Mn%!yX,!yI&!#UX&S9sQ!u2,4!u2$7!s5/2S9tg03LN!x5A!#}o&!uN:2Q9pQ9t!uO-!$hK$2B!{'+Q7x!|a&!s8&3S9uQ4`Q9u!~A$!sE+4!sE+v!sE$vO1Q16Q5kQ1^f5!#3q%!$5a%4f5!sT+w!#}K'sc!xBA0!w&0!vc'!vH0!#FE%xO7S9y!uK+6O2S9zO3Q4ii2k2Hv!yf$k!z]'!t?;!t-&!sn,5O2S9{!%W~C!#bLA!#Ua9!&L9+4h!#U5B!tq$hQ4i!#Tk-f0!#Xr&H!ya$!#TOE!st$kf6f0f3!%Rq%!$4S'9wO1!%%J&!wS66!v7%!sD'!vc,f0Q9z!#iJ&f3!s^6xO6S9|Q8!~x$7RQ7TQ7UQ7VQ7XQ7ZQ7\Q7^Q2BQ7`!s]$x!uM$f6Q9!$2[$!yA%f6O3S9}Q84!s8+7!$2X'4f7!yv&Q8!#WP$!$2D,9}O1eOA!|#19|Q9{O3g03M!#7<&hf7f6f0!#X9%!yD%g!%0}'12W00!$1#-i2l1!ww%l!sW-!s+%!$GB$2OcQ28Q4uQ28Q2^f0!s1$!'I\+2]g03OE!~0Ag03P!$TO$2!sO%Q!#X:&!{g+!#W:1!s9$S9~p,2TFO5O7!tB-e!tQ$;Q2\fO!s1$OQ2[!$1X%!$0V+<Q2=!$8V'!$/o$!'IF$f0O6Q2N!$0M-!sS'1nQ2=Q8:!$>q$!s9%!sq+f0!s\,T!$1'5!sj1=O2!sU,!$0f$!t`'NO2Q89Q!$0fGQ8FQ!#zVQqf}!#bK%!#zV_!vV4Q8;!$?5I2!$3f-!sa%:O?O6Q8IQ8JO6Q2O!x2%SQ2ZQ14!#Q|%2R!#ce%2!sC$WQ2YQ2T!s%$Vf0!sN-!'LS%Q6Nf!&f2-2!~d$!sJ1g03R7O2O2i2m1li2n2scn0112m!{o$012n!$Pl%3Q9~!#R7-i2o4INV'!v2$oi2p2S!'5<$!$z4$Pi2q2M!#4,$q!#FL'!#>I$1!#FL-012Ni2r2M!$B-$r!sREs2M!$gG$s!#GL1!sR6t2M!$]r$t!sREu2M!zM%u!sREv2M!vs%v!sREw2M!#IW$w!sR=i2x2C!%}[$xi2y4MR'm!s4$yi2z3IS!$,r$zi2{2IS!s2${!vGE|2I!$-X$|!sRE}2I!%Pe$}!sRE~3I!vH&~!sSD302IApB0130!sRE12IR!sR$1!sR?2!sR$24INV3pB2132i333Emr!sa$3i343F1!w8$34!tBE53F1!s3$35!sSE62F9!sR$6!xeD372F8!sR$7!sRE82F!|9$38!sRE92F!|9$39!sRE:2F!|9$3:!sRE;2F!|9$3;!sRE<2F!xo$3<!sRE=2F!|9$3=!sRE>2F!x#%>!sR=i3?3TFX!xh$?o").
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
  ltac2:(KReplay.run1z (kr_t_MI_WCreate2 ()) [] "#$4Xp%1p%2p%3p'2g03SMp,2scp,3cntp,4NESTO3g001TS10g0021S11g003DS12!sR$O1O2S13g004]S14g00;FS15g009jS16Q11Q10!sw%f0O2O2g02<OS17O2Q14g03TiS18f0O1!s5$06TS19Q19g006oS1:g007KS1;g008NS1<g007iS1=O1O1S1>!t$%O2S1?Q1:!s4%Q1;Q1<!s%1!sV&@O1S1AO1S1BO1S1CO1S1DO2S1EO2S1FQ!tI'<AS1G!uV$f0O2Q1:f0Q!tR$:aS1HQ!s%&!s~,IO1!s/%JO2S1KO2!sp$:Q!uw22O2O2Q10!s;$2f0O1!s7%9Q1GQ10f2!uE'g00<]Q1>!uA-!t1$S1LO1S1MO2S1N!t4'g00;cS1Of!wQ$P!tF%f1Q!w&%!v&5<Q1C!t~%!u+'QO1S1RO2!s$,i201jpB2120i212n'!s2$1i224size!s4$!tM%!vS&Q!vN&p,1jO2S1S!wU$1jQ!v1%TO2S1U!v48p,!sy$O2O2S1V!v<+!so$!v>$S1W!vA+!sS&!vF'Q1NO2S1X!t#'OQ15Q1V!uq$S1YO2S1Z!t@'Y!v/&RO2S1[O2S1\O2S1]O2S1^O2S1_!uF-!ty%!tF%!t++;Q!yM%`!u%+S1a!yG%93S1b!{$%=:S1c!sH&Q1`O2Q1OO3S1d!sm'!uQ&!sv$H!s%4=!w],eO1S1fO1S1gO1S1hO2S1i!sl$bg00?4S1jp,3mr'g00@IS1kg00A^S1lg00B@S1mO1Q1lQ1mO1g00CSQ1mp,1pO2S1ng00D5Q15!|A-=!~&%oO1S1p!vj$o!s>'!xI$Q1OO9S1qO3S1rQ!ue'5;S1s!tU%O1!v7'3S1!}K$uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|f0!w;$_!w>'^Q!s:%!s1%!wL%]!s:&!s1%!wZ%\!s:&!s1%9Q1ZQ1[!s:&ZQ1[g03VE!#4~&Hsc!}K,!uJ%Q!#4p,!w^'!s5$!w_:g!|B/!vI%}!}`$cZS1~Q14!vN$4!v7$jQ1k!wA'!s-,nQ1p!z_$pQ!wL$20f0g02:AS21!td,!wP+22Q2!w@';Q!xw$23O2S24!wP$Q1qO3i231zpB0123Q!tS$!sV&!tUD20Q1oQ22f0!ss,!sn/!xn$!slCf!sk&!y5,!sn-g00h>S25!sg$qO2Q20g03WfQ1pO1O6Q24g03XH!sb%25!t<$8Q1YO1S26O2!yw%p,1jQ26O3S27eS28Q27!sR'3!sJ,!|z&3O3S29eS2:Q29g010KQ1>Q1MO2S2;Q1G!uJ$>!x\&O!s?$!s<'NO2pB1000!s+%S2<!sK'>O2S2=g0113S2>g01!s;$Q1Mf1!u`$000i242Ha!ul$4S2?Q2=Q2>!sf'!t$/!sF$@!|F$123S2Ag012SS2BO1g013?S2CQ!s3&4=S2DQ14f!xx$Eg0159S2FQ14!sE$5WS2Gg016;S2H!s;'6fS2Ig017ES2JQ2Jg017eS2Kg018ES2LQ!sQ&Q2IQ!sG$Q!sB$9MS2M!sB::1S2N!u#%;fS2!y&%OO2S2Pg01;?S2Qg01:\S2R!sA$=O2S2SO4g01<IS2TO7S2UQ!t,9Q!t$$Q2Sg01OTS2VQ!t-&!#:Q1!#5k-O1O1S2WO2S2XO4Q2TO7O7S2YQ1lQ2JO1Q!u\9Q!tSEQ2Q!tN&23O2!t&+O8g01=!s{-KO2S2Zg01=nf0f2Q25g01>`S2[g01?@S2\!zV%!s6%`f0f2O2Q2\O3dg01@L!v`%f1O3O4S2]i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z'$8!sr$!#;@%!#@7$Gf0Q2W!#?<'PQ1:f1!uH%!zE/8f0!#5p/i297__arith!t6$9i2:6__sat7!s6$:i2;!s6%8!s6$;i2<8heq_!#>K'<i2=5heq_!#>t$=O2O6Q21!#9:&eO1S2^O2S2_g02WVQ1oQ!~+&:Q29Q2;Q2<Q2?Q!|,$Q2A!{n$Q!{v&Q2EQ!{b&Q2G!x59!xf:!xc@!z,%!~@$`!xn$S!xf&S2a!yFM1D!yF+S2bO7!zJD!t#@PQ!|a$<i!t5'!{z+!#8d%cO3S2d!t?&!ssBd!{<-^!{<0Q2ZQ2]!z4%!z$%!yw%!yo4>f0O2S2e!#G'%DO2S2f!#<:+OQ15f!#:T/g!#6_$2g!tA%!z543cntfGO2!z#%!yu%!yk%!y_%!yV-!#9t&g01EZS2hQ1kQ!s+=g00fjS2iO1g01FoS2jQ!s3&HDS2k!s3$Q1pg01QQS2l!sC'LHS2m!s3'IXS2n!s3'MaS2o!s3'K1S2p!s3$O9S2qO1Q2jQ!s-%k!s-$g01P;S2r!s;&0Q2m!s1&n!s-&o!s-&p!s-$O9S2s!sm&s!#<@$2r!s1%2l!s-&m!s-&n!s-&o!s-&p!s-$O9S2t!sh&t!tW&!s-$r!s-&l!s-&_!sh$t!sh&t!sh&t!sh%u!sh&u!sh&u!sh&u!sh&u!tW&!s-$2!sh$u!sh&u!sh%v!sh&v!sh&v!sh&v!sh&v!sh&!s-$n!s-&4!sh$vO1!#>s%eQ1reQ1rg03Ye!#JX%!#3%:p-0!z`$4g02Y3S2wQ2Bg02YSS2xg02Z?S2y!sD%ZhS2z!s1%[QS2{Q!s%$g02\0S2|!#9D$}O1O2Q!sX$Q!sS$!sK$|!s<%!s6%|O2S2~O3O3g02\OS30O2!#4S&O3Q!#=M+3_S31Q14Q!s+/!#=_$2O2S32f2g014[S33!}k$O4f2Q!s2,1!s2,!#5Gw!#=;$AO2S34Q2V!#5G+!#5DMJO2S35!#5G&36!#5G-!tynPQ2QQ34!t6&g018iS37!sX7f4O6S38!tV/YO8!#59Bi2>4__x2!s4$>i2?4__p!#<F$?!yv+Q19Q1Gf1!#<K$!#U-,O!x=%9f3!s:%3!sN$2!#<j%!#Dy-!#5O$!s+$>!s+$?f0!#S3&!sU$!#S='fD!#<}%5!#5q@!#<#;!#;|2!yb&!y`,!wN]5!y>H35!yk$!#Bx+!wI;!#94,J!#HS%J!vZ&f0!utY!wz&!#>xk!z&:3O6S3:Q!{]036!z'C!ym%S3;!yp'9f1!yf&:f1!u{$!yD4?S3<f0Q1S!y2%O3!v6AO5Q1ig01T:S3=Q1FQ1{Q3=Q1?Q1E!vR~!vR02aQ3:O7S3>!}A,a!v:I!v7+Q2ef1O2S3?!#?e%1!v:7f0Q1E!#?2%I!v9C!yI~!yI1:Q!#D-0b!urRf1Q!#B:$!y'$D!uo;?!uoKO4!xq$UQ1z!s/$SQ1T!#<BC!#3M4!#:i$2!#:<-S3@!#:?wSQ2V!#:E&!#e5%2S3A!#9d'BQ!#87/3B!w$H>!#7}80f1O2f2!#MN$1f2!w66!#7Y,Tp,1j!#g:$EO4!z0YQ3;Q!~4/E!x0JWQ1y!#MF>!s%+!x&:!#?m,4O2!#?Y1!s>%!#RS%!xBB!x'>g01\!#U#+Y_S3C!tJ$A!x>'!#Tv%2O3O3Q2QQ!sF%2S!sF'@!sA$!xX'D!xS,D!xSIi2@4__x!#\m$@i2A4__x4!s4$A!vC01:Q16f0Q10!xd%S3EO2Q10f0!u|$!#[f$6f1Q10f2!s9'0f1f4O!y:=@!s+$Af0!#f_'!#hz/Q11fA!#=pC3=Q1XQ1x!xZB!xT4@!x#_!wO,3AO3Q2Vg01[M!s9$`g01\0Q1LO1!wa-F!wa,F!waI!w?'G!w+%1O!#l$$Q1GQ3E!#^b2!vt&f!#m60f=!#85C3=Q1aQ1w!#8>B!#JM$3[AQ2~Q2x!#Iq&~!#Id&}O2O3Q30!xg$!#I\3!#W3zc!#W$/Q3:!#9@-!#WmE`O2S3G!|g,3GQ2S!w|+!#<tR!#jF+f0O2f!#jB&`Q10Q1`f1!{p8?f0Q1}!#jh+f7!wzD1ae!w~$dQ1v!#hH&0!#kR-`O2!s;$b!s+$cf0!#pb+!u&$3g03[m!sX40!tz$!#lP+g03\M!s:2O6Q1d!tM%iQ1u!#]#q!#MgKh!#\,+3H!|i,H!#ZCG:f0!sh$!#>r%h!#Yf2!#4<'f5!#YiB!v#$rQ1tf1!wP$jQ1q!s+$!wA%sf0!#r?,i2B3mr'!tX$Bg02T>Q2[g02`1S3IQ1o!#gL$3Jg03\oS3KQ1!#<g'bQ2[Q3I!#Ml%3KO3g01O;S3L!t9%f2f1O3O1S3M!uB%Q!s@+1f0O3O1!sj,!zX%3KO3!#l#%3NQ3M!sF,3f2!sF0g03]O!tH%f0n20010!s#$12!s-%0i2C1y!uL$Ci2D1x!s1$D!u4&3N!vu$C!s+$D!#od$1O!#E5s!#Ge+g01ZB!yuVdg01ZfQ2P!~\'6!~^P3?!xc&2g!|w$g01AL!#R39!#HY/J!#@^C3i2E1H!s3$EO4!wo'KQ3J!t5$TU!s6&2[!tQ'[!#Z]$^YS3Of0g03^0S3PQ3IQ1O!y|$!#wg$5!~R$O!#mT&QO1O1S3QO2Q1!sF$3n!xZ'!xY$!{/-F1b!ut$F!#s`$!#}s'Q3Jf0O!vD%E!t\/Q3OQ3IQ2mQ1qO1!tR$Q!t`%2p!s9$S3R!th33RQ!t[-!$$r%Q2o!sV$O1O2!tm-1!tm-e!}5+!sP$!s>,!#|a$f1O6O4!s$1i2G2SJ!u,$Gi2H3Emr!s3$Hi2I2SB!s2$Ii2J2N6!un$Ji2K2N5!s2$K!|&%!|$+1012!tf&!sF$Ei2L2N!#B3$L!sREM2N!#7L$M!sR+1!sR;N2N!#Z'$N!sREO2N!#ZI$O!sR=i2P2N!#VK$Po").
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
  pose proof c63_ml as [M RU]. pose proof c63_stride as Es.
  pose proof INV as (IR0 & IA & IM0 & IL & IG & IS & ISH).
  assert (Emetas : s_metas st6 = <[g := mr']> (s_metas st3)).
  { change (s_metas st6) with (s_metas st4). unfold st4. rewrite s_metas_upd_meta. fold (MR st3 g). rewrite c63_MRg, c63_F. reflexivity. }
  assert (MR'g : MR st6 g = mr') by (unfold MR, get_meta_rec; rewrite Emetas, lookup_insert_eq; reflexivity).
  assert (GAI : group_active_idx st4 p = 0).
  { unfold group_active_idx, get_group. change (s_groups st4) with (s_groups st3). rewrite c63_nogroup. reflexivity. }
  assert (Egroups : s_groups st6 = <[p := mkGhdr (Some g) 0]> (s_groups st3)).
  { change (s_groups st6) with (s_groups st5). unfold st5. rewrite GAI. reflexivity. }
  assert (INV' : INVL X' st6 L BL LS).
  { apply (INVL_create X X' st3 st6 L BL LS g p 0 mr' INV ltac:(left; reflexivity)).
    all: cbn [m_prev m_next m_mem m_freeable m_maplen m_last_idx m_sizeclass m_avail m_freed mr'].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - intros _. reflexivity.
    - right. lia.
    - unfold tbit. repeat split; try lia; intros i Hi Hb; rewrite Z.testbit_0_l in Hb; discriminate.
    - lia.
    - fold mr'. rewrite Es. unfold UNIT. split; [lia|]. replace (ml * 4096 - 16) with ((ml * 256 - 1) * 16) by lia. apply Z_mod_mult.
    - cbn. unfold UNIT. split; [lia| reflexivity].
    - right. split; reflexivity.
    - reflexivity.
    - intros x Hx. destruct Hx.
    - reflexivity.
    - reflexivity.
    - intros i Hi. unfold tbit. cbn [x_pend X' fst snd p]. apply one5_E; [rewrite Z.testbit_0_l; discriminate| rewrite Z.testbit_0_l; discriminate|].
      assert (i = 0) by lia. subst i. rewrite Z.mul_0_r. reflexivity.
    - intros s Hs. cbn [x_pend X'] in Hs. inversion Hs. subst s. exists 0. split; [lia|]. cbn [fst snd p]. rewrite Z.mul_0_r. reflexivity.
    - intros H. lia.
    - left. cbn [x_orph x_pend X X' fst snd p]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists r. split; [exact Hr|]. split; [exact Kr|]. rewrite Lr. split; [exact RU|]. fold mr'. rewrite Es. unfold UNIT. lia.
    - intros i Hi. apply known_noshadow. exact NS.
    - intros o v tk Ho Hc. exfalso. unfold get_shadow in Hc. cbn [fst p] in Hc. rewrite NS in Hc. cbn in Hc. rewrite lookup_empty in Hc. discriminate.
    - exact Emetas.
    - exact Egroups.
    - intros s. unfold st6. rewrite c63_rec5. rewrite lookup_add_slots; [| lia| rewrite Es; unfold UNIT; lia]. fold mr'. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - repeat split; reflexivity.
    - pose proof (ia_ctx _ IA) as (C & _). exact C.
    - intros sc0 Hsc0. replace (sc0 =? 63) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.add_0_r. reflexivity.
    - intros sc0 v Hv. exact (ia_usage_keys _ IA sc0 v Hv). }
  split; [exact INV'|]. split.
  { apply (TF0_ctrl (hdr_havoc p st4)); [reflexivity| reflexivity|]. apply TF0_hdr_havoc. apply (TF0_ctrl st3); [reflexivity| reflexivity| exact TF]. }
  split; [exact MR'g|]. split; [rewrite Egroups, lookup_insert_eq; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Es| exact RU].
Qed.
End CREATE63.
