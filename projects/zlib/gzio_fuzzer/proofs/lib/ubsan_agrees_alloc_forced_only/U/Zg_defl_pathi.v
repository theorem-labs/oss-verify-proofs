(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_defl_pathi.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_defl_iface Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_defl_pathi () := KReplay.lz_vm "#$awI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic2eq!s@4!s`-prod00C!vUk7BoundFw2CFC!wQx?set_block_start!vm=leb!tQy9ds_w_size!t-y:set_insert!t/y<set_str!v_%!u:}window!t/y;set_matches!|D@2!sD=8positive!sKI3!u@l6ZIface7arr_upd!ze~!wHq!u-&9arr_slic!{gz8cs_inpu!zZz7ds_strm!#3A<su!#3Ay:cs_next_in!{}z!uR%!~8~>!ym+!#5Y$!#6~<t!vc{ds!~X'!{@s8arr_bli!#9M=ad!}f~!#8Dq:!t-&Blk3MIN!vLs6wrap3!#6:,!#?]11!t?l>RefDeflStored67st_wupdC:!t-iU=Zg_defl_pathi:Path!su$G3P2g!#B573an!#Ann=!uW'afeI42ST!#FGj!uQ24PATG!u-mU<!t+/:!s0+g!v7l7!{%&<!#HQ&core!w=y12DC!t$l5ZProg3blk!#HJ;6option!y\{22KV!vG|DI!t$zSV00!t&tateRel3dwf!t'v!v1'X00!#4>~!#4>$9P2g_facts!#:@;2l!#Buy;cs_avail_in!tL>!#<&=pow!#H7F1!u6y<!u6+o!#E1l!#5X08din_tieg!u8zds_hash!#Q3}!#R;$bits!u9}lookahea!#B#y>ds_lit_buf!vF$!}K~!}K%4Hfl5!#6iy6sv_n!#JLm!t+18sv_inle!t-m!#R9-lenC!#Ar66eq_ind!tBs3arr!szs;arr_of_list!vBtzlength!s~s?!wB&!u-t!#<=05df_lf!#Yr?3!~?y=ds_last_flush!uUz7df_pen!#4R}pending!#:+n!#S/4!t3&!#=&<mul!}[88!}[%_r!#iE;3or!#U8l!#I^&Ad!u7-Check!},tZ_BLOCKK!#j2@1!tFs>Z_STREAM_ERROR!#m<<and!#i0}statu!#=szFINISH_STATE!v^s8Z_!t,%!z2t:err_retur!#;Ns;Z_BUF!x`&!t&jU;Z!#?n+7dc!#4Uo!t'4body!t'x3ole!#t`8or00!#4_;6of_nat!|M<6!#<C%!#ZS7no!s_=3f!#;qm;!{}'afe5fp_ok!#9>yset!#;Rv9!t3&Lz=!t#$!#9>'!xxk!#\#0body!#\#q!wH/8rank_err!#8B<bool02!~]s:Z_NO_FLU!#4dm!#@509df!#7y%K!#c,;!#:ik!#Lq15pg_s!#UE34Znat5Nat2Z9is_nonne!#?f<>pow_po!sN'!~o84True!~q>:pow!sf9!xO,:comparison!sp>7!sL%e!y>=list02I4!sg&9micromega:ZM!s1';!s|%!w/$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!$-<=!sF$!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!zuE3Op2!y8?!ur$!sF=!#jH&2!tZE1!tZI3!vfF5!sJF3!x]<8B!sJ&!sH6!|R-CZ!sT$Checker_sound!#:DA1!sxA=!sx0!sR6!{b&4find!#5`;8eqb_spec!zo<7reflect!$:O3!#7[$9False_ind!#[J;sym!tm+4Bool!s'$>andb_f!sd%ff!#yT8or02!s@<!{<F5!#8Q<eqb_neq!#am~!#am$7P2g_slf!{]D!#QAs4Z_OK!#M]s4RANK!vU~!vU&6P2g_fp!#B-s!#|i$@ST_!#Fp0!y|75proj!#ney7ds_wrap!tG=2!tGy:INIT!#Tjq!t/1BUSY!t/%!#7LH5!yd~!yd&=!#KA+!#Ncm!#RG/8ole_strm!$J{x5cstrm!$'Zz<blocks!#N[}7zhdr_s!#d2y8ds_level!t,y!$;v%ategy!u7zcs_adl!#=`,!#;q+=andb_true_iff!#Y%<eqb_eq!sF=leb_!#Z'95False00!#<[7!#NW$1!t#Agt!tg?_d!#?I36Specif7sum!$QN$!}Lx7ole_e!#s8l!~Q7e!#:Dy2:OUTLE!$E\$!#=]k!$T%%3fwT!u,z@DC_!#\=w!t625!v=$!t'z8dx_core2!#3X|bi_vali!#t&~!#t&%buf!vEz;!za%trans!#sg;!sD%!}8wAfwT!z&y!t50?!#t]%!y$$_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Record PATG (s : deflate_state) : Prop := {
  pg_mode : dmode s = 0 \/ dmode s = 4;
  pg_strat : ds_strategy s = 0 \/ ds_strategy s = 1;
  pg_wrap : ds_wrap s = 1 \/ (ds_wrap s = -1 /\ ds_status s = FINISH_STATE);
  pg_st : ds_status s = INIT_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE }.

Lemma CF4_fields : forall a b, CF4 b = CF4 a ->
  ds_level b = ds_level a /\ ds_strategy b = ds_strategy a /\ ds_wrap b = ds_wrap a /\ ds_status b = ds_status a.
Proof. intros a b E. unfold CF4 in E. injection E as E1 E2 E3 E4. auto. Qed.

Lemma dmode_CF4 : forall a b, CF4 b = CF4 a -> dmode b = dmode a.
Proof. intros a b E. destruct (CF4_fields a b E) as (E1 & E2 & _). unfold dmode. rewrite E1, E2. reflexivity. Qed.

Lemma PATG_CF4 : forall a b, CF4 b = CF4 a -> PATG a -> PATG b.
Proof.
  intros a b E [P1 P2 P3 P4]. destruct (CF4_fields a b E) as (E1 & E2 & E3 & E4).
  constructor; rewrite ?(dmode_CF4 a b E), ?E2, ?E3, ?E4; assumption.
Qed.

Lemma CF4_of_CF : forall a b, CF b = CF a -> CF4 b = CF4 a.
Proof. intros a b E. destruct (CF_fields a b E) as (E1 & E2 & E3 & E4 & _). unfold CF4. rewrite E1, E2, E3, E4. reflexivity. Qed.

Lemma PATG_CF : forall a b, CF b = CF a -> PATG a -> PATG b.
Proof. intros a b E P. exact (PATG_CF4 a b (CF4_of_CF a b E) P). Qed.

Lemma PATG_slf : forall s v, PATG s -> PATG (set_last_flush s v).
Proof. intros s v [P1 P2 P3 P4]. constructor; assumption. Qed.
Lemma PATG_set_strm : forall s c, PATG s -> PATG (set_strm s c).
Proof. intros s c [P1 P2 P3 P4]. constructor; assumption. Qed.
Lemma PATG_err : forall s e, PATG s -> PATG (fst (err_return s e)).
Proof. intros s e P. rewrite err_return_fst. apply PATG_set_strm. exact P. Qed.
Lemma PATG_busy : forall s, PATG s -> ds_status s = INIT_STATE -> PATG (set_status s BUSY_STATE).
Proof.
  intros s [P1 P2 P3 P4] E.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | rewrite E in F; discriminate F]).
  constructor; try assumption. - left. exact W. - right. left. reflexivity.
Qed.
Lemma PATG_finish : forall s, PATG s -> ds_status s <> FINISH_STATE -> PATG (set_status s FINISH_STATE).
Proof.
  intros s [P1 P2 P3 P4] N.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | contradiction]).
  constructor; try assumption. - left. exact W. - right. right. reflexivity.
Qed.
Lemma PATG_wrapneg : forall s, PATG s -> ds_status s = FINISH_STATE -> PATG (set_wrap s (-1)).
Proof. intros s [P1 P2 P3 P4] F. constructor; try assumption. right. split; [reflexivity | exact F]. Qed.

Lemma PATG_level : forall s, dwf s -> PATG s -> ds_level s = 0 \/ 4 <= ds_level s <= 9.
Proof.
  intros s D P. pose proof (df_level _ D) as L. destruct (pg_mode _ P) as [M|M]; unfold dmode in M.
  - destruct (Z.eqb_spec (ds_level s) 0) as [E|E]; [left; exact E|].
    exfalso. destruct (ds_strategy s =? Z_HUFFMAN_ONLY); [discriminate M|]. destruct (ds_strategy s =? Z_RLE); [discriminate M|].
    destruct (ds_level s <=? 3); discriminate M.
  - destruct (Z.eqb_spec (ds_level s) 0) as [E|E]; [discriminate M|].
    destruct (ds_strategy s =? Z_HUFFMAN_ONLY); [discriminate M|]. destruct (ds_strategy s =? Z_RLE); [discriminate M|].
    destruct (Z.leb_spec (ds_level s) 3) as [E3|E3]; [discriminate M|]. right. lia.
Qed.

Lemma PATG_strategy : forall s, PATG s -> 0 <= ds_strategy s <= 1.
Proof. intros s P. destruct (pg_strat _ P) as [E|E]; rewrite E; lia. Qed.

Lemma PATG_wrap2 : forall s, PATG s -> ds_wrap s <> 2.
Proof. intros s P. destruct (pg_wrap _ P) as [W|[W _]]; rewrite W; discriminate. Qed.
Lemma PATG_wrap0 : forall s, PATG s -> ds_wrap s <> 0 /\ - 2 <= ds_wrap s <= 2.
Proof. intros s P. destruct (pg_wrap _ P) as [W|[W _]]; rewrite W; lia. Qed.


Lemma keeps_CF : keeps CF true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma CF_read_buf : forall s dst n, CF (fst (read_buf s dst n)) = CF s.
Proof. intros s dst n. apply CF_split; [apply CF4_read_buf | apply fwT_read_buf]. Qed.

Lemma CF_rdo : forall x len, CF (st_rdo x len) = CF x.
Proof.
  intros x len. unfold st_rdo. destruct (negb (len =? 0)); [|reflexivity].
  pose proof (CF_read_buf x RB_next_out len) as H.
  destruct (read_buf x RB_next_out len) as [x' k]. cbn [fst] in H. etransitivity; [|exact H]. reflexivity.
Qed.

Lemma CF_copy : forall x left len, CF (fst (st_copy x left len)) = CF x.
Proof. intros x left len. unfold st_copy. destruct (negb (left =? 0)); reflexivity. Qed.

Lemma CF_emit1 : forall x fl, CF (st_emit1 x fl) = CF x.
Proof.
  intros x fl. unfold st_emit1. rewrite CF_flush_pending. unfold sb_patch. cbv zeta.
  rewrite (k_pending_buf CF true true keeps_CF eq_refl). apply (k_tr_stored_block CF true true keeps_CF eq_refl).
Qed.

Lemma CF_trip : forall s flush, CF (st_trip s flush) = CF s.
Proof. intros s flush. unfold st_trip. rewrite CF_rdo, CF_copy. apply CF_emit1. Qed.

Lemma CF_sloop : forall fuel s flush mb, CF (fst (deflate_stored_loop fuel s flush mb)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|cbn [fst]]; apply CF_trip.
Qed.

Lemma CF_hw : forall s, CF (hw_st s) = CF s.
Proof. intros s. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma CF_wupd : forall s used, CF (st_wupd s used) = CF s.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_defl_pathi ()) [] "##Z,p%1p%2p'2g0000S10g001VS11g0024g002Rf0g002oS12O2O1g003MS13Q13g003mS14g004GS15Q!s%,1Q11O2!s'2S16g004gS17Q13Q10!t$$6;S18!s6%g007aS19g008>S1:f3O1f2O2g009^S1;g00;?S1<g00<bS1=g00>CS1>f3g00?eS1?g00@Cg00@hS1@O1O1S1AO2S1Bg00AMS1CQ!uP$BeS1DQ1BO1Q12g00DES1E!sA%E_S1Fg00G>S1G!sI$S1H!um$H\S1Ig00I9S1JQ1HO1Q1:!sH&KO2Q1KO4O4O2S1L!s?$LO!uj$Mg00JZS1NQ1MO!v%$;Q1<Q1=!uj%Q19Q!s}$L<S1Of3O1Q1Nf3O1O2f2O2S1P!v:+MaS1QQ1N!s_'Qg00N>S1R!ss$<f3Q1I!sc&Q!v[%O!sh$Sg00O_S1T!w^$DQ1SO1S1UQ12Q1U!ty$S!tD$!s-$O6O2S1VO1S1WQ1AO2Q1>Q1Vg00Q8S1XQ1WQ1?Q!v{$2O2Q1Vn010!s#$20101S1YO1S1Zg00QUS1[Q1Y!uk+YQ1ZO2Q1Y!sY1f3!s600S1\Q!wo$!tz$\!ti&!s-$E!s<$FQ1G!s7$S1]O1!uk$JQ1]!yB%f2!wL'^Q1X!sa$^!s@%O2S1_!s:$[Q1_O1S1`g00S5S1af2g00TMS1b!st$:!sF$Q1`O2!u]%O2!u\3c!t$$c!wm$!u62O1Q17!wD$3f!xM%:f2O1f!u}$3!s%$4Q16Q17Q!{_'f0!y+->f4!w?$S1d!u~-d!zj$!uy1dO1S1e!uy,e!zQ&!s>$fO2Q1f!v''g!s?$g!zQ%h!u3$h!zL<Q1Of4!zG%4!uX%!u1&0Q!z?1Q!z:+4!z:&!s]$:!s]%O2S1iQ!z5,iO1S1j!u<$j!t]$i!xJ&i!z5'kO1S1l!z5,k!wu$l!z01k!wR3mO1S1n!xE$m!uJ+mQ1nO2Q1m!sT3of4!z-3p!w--p!tb&p!z-3pO1S1q!w3,qO1f3!v:$!w%&r!z-'r!s@%O2S1s!z-'sO1S1tQ1af3Q!y|,sO1Q1t!y|=u!sv$u!sE$!yl$4!yl%g00UdS1v!y]%!~H%Q!#30%!yu2!xM0f0!x5B5!x5&5!x5%5!yF%wO2S1x!x8-xO1S1y!x8$y!u?$x!vT&x!x8'zO1S1{!x8,z!v#${!x81z!uf3|O1S1}!vO$|!x8+|Q1}O2Q1|!#3=15!x53~!x5-~!t_&~!x53~O1S20!x5+20O1f4O2f4!x5&21!x5&21!s@%O2S22!x5&22O1S23Q1af4!x5,22O1Q23!x5,S24!sh$4!x#,5!~m'QQ1R!|4%A!~n9!}F2!wo,f0!vh$!wn$6!wn&6!wn%6!wn$25O2!wk+!sA%2!s0+!sK$Q25!we$26!uG$R!sA%!wY,S27Q26!vv-000S28O1S29!uv$8!w\'28Q29O2Q28!x222:!wL,2:!wL%2:O1S2;!wO0!s:%<!wO,<O1f5O2f5!wO%Q1XQ2;f5O2S2=O!wG+!s\$>Q1af5!wG-:O1Q2>!wG,Q2=!w?'6!w?-wQ1[!{:&2?!|;H;!w9,7!w9&7!vl%7!sm%@!w9/7!w9+!sK,Q2@!w9%A!w9&7!w93BQ!sl$2B!w>3C!vh-C!vh&CO1S2D!vh1!s:$E!vh,EO1f6O2f6!vh-Df!tS$F!vh,!s\$GQ1af6!vh-CO1Q2G!vh/F!vh'7!vh'!#3}&!z4&H!vb:;Q27Q2!x/$I!u@-I!u@&IO1S2J!u@1!s:$K!u@,K!y&6J!y&%L!u@,!s\$M!y&3IO1Q2M!u@/L!y&0eQ!u0;27!t}-7!t}&7O1S2N!t}1!s:$O!t},O!t}6N!t}%P!t},!s\$Q!t}3!yA$Q!t}/P!t}1i201bn0112001!|{%pB2120!#3EE!{&%!#7h+!#8-$2!s0+:!s,%w!zh%R!zh&5!zh3SO1S2T!u;$S!~g+SQ2TO2Q2S!#7512U!vd-U!vd&UO1S2V!vd1!s:$W!vd,W!#780!vd$Vf4O2S2X!vd,!s\$Y!#702UO1Q2Y!vd/X!#7$/eQ!~WL2A!}N&A!}N3Z!uO-Z!uO&ZO1S2[!uO1!s:$\!uO,\!}N6[!}N%]!uO,!s\$^!}N3ZO1Q2^!uO/]!}N3!}??6!}?&_!u1-_!u1&_O1S2`!u11!s:$a!u1,a!{@6`!{@%b!u1,!s\$c!{@3_O1Q2c!u1/b!}?K6!t}-6!t}&6O1S2d!t}1!s:$!#G/+2e!t}6d!t}%f!t},!s\$g!t}36O1Q2g!t}/f!t}1!}:Y2RO1S2h!tG$R!|K+RQ2hO2Q2R!|K3i!up-!#GM%2iO1S2j!up1!s:$k!up,k!|K6j!|K%l!up,!s\$m!|K3iO1Q2m!up/l!|K1!upNo!#Bj,o!u6%!s-%!#Bj-oO1S2n!u3,n!#Gy12oQ!#Bj%o!#Gy'2p!u;'pO1S2q!#Gy12pO1Q2q!u;,S2r!sh$rO!#Bj'4!z4%!#:f'4O1O2!uR00!uR%!s:-0!uf,!s]'2!s];!v1+g00V>f1f0!tH'1!#7p%14usedpB0121i221s!s1$2o").
Qed.

Lemma CF_slide3 : forall s have, CF (fst (st_slide3 s have)) = CF s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); cbn [fst]; [|reflexivity].
  dsred. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s - ds_w_size s <? ds_insert s); dsred; reflexivity.
Qed.

Lemma CF_fillw : forall s have, CF (st_fillw s have) = CF s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  pose proof (CF_read_buf s (RB_window (ds_strstart s)) have) as ER.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [x k]. cbn [fst] in ER.
  etransitivity; [|exact ER]. reflexivity.
Qed.

Lemma CF_final : forall s flush, CF (fst (st_final s flush)) = CF s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [|reflexivity]. cbn [fst].
  rewrite CF_flush_pending. etransitivity; [|apply (k_tr_stored_block CF true true keeps_CF eq_refl)]. reflexivity.
Qed.

Lemma st_final_bstate : forall s flush, snd (st_final s flush) = finish_started \/ snd (st_final s flush) = need_more.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); cbn [snd]; [|right; reflexivity].
  destruct (negb (_ =? 0)); [left | right]; reflexivity.
Qed.

Theorem CF_stored : forall s flush, CF (fst (deflate_stored s flush)) = CF s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))))
    (CF_sloop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL EL.
  destruct (negb (last =? 0)); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  destruct (_ && _); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  rewrite CF_final, CF_hw, CF_fillw, CF_slide3, CF_hw, CF_wupd. exact EL.
Qed.

Theorem sto_bstate : forall s flush, snd (deflate_stored s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL.
  destruct (negb (last =? 0)); [cbn [snd]; intros E; discriminate E|].
  match goal with |- context [st_final ?a flush] => pose proof (st_final_bstate a flush) as SB; revert SB; generalize (st_final a flush) end.
  intros [u b] SB. cbn [snd] in SB.
  match goal with |- context [if ?c then (_, block_done) else _] => destruct c eqn:C end.
  - cbn [snd]. intros _. apply andb_prop in C as [C _]. apply andb_prop in C as [C _]. apply andb_prop in C as [C1 C2].
    split; intros F; rewrite F in C1, C2; cbn in C1, C2; first [discriminate C1 | discriminate C2].
  - cbn [snd]. intros E. exfalso. destruct SB as [SB|SB]; rewrite SB in E; discriminate E.
Qed.


Theorem slow_frames5 : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush = Z_BLOCK).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - destruct HFL as [F0|F45]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct F45 as [F4|F5]; subst flush.
    + destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
      rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      intros HH. exfalso. rewrite HH in E3. destruct E3 as [E3|E3]; discriminate E3.
    + unfold deflate_tail. change (Z_BLOCK =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; reflexivity].
Qed.


Lemma PATG_PF : forall a b, PF b = PF a -> PATG a -> PATG b.
Proof.
  intros a b E P.
  pose proof (PF_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & (_ & _ & _ & _ & _ & _ & _ & Ew) & (Est & _) & _).
  apply (PATG_CF4 a b); [| exact P]. unfold CF4. rewrite El, Es, Ew, Est. reflexivity.
Qed.

Lemma fwT_of_CF : forall a b, CF b = CF a -> fwT b = fwT a.
Proof. intros a b E. exact (proj2 (proj2 (proj2 (proj2 (CF_fields _ _ E))))). Qed.

Lemma fwT_put_byte : forall u c, fwT (put_byte u c) = fwT u. Proof. reflexivity. Qed.
Lemma fwT_putShortMSB : forall u h, fwT (putShortMSB u h) = fwT u.
Proof. intros u h. unfold putShortMSB. rewrite !fwT_put_byte. reflexivity. Qed.

Lemma fwT_zhdr_g : forall s, fwT (zhdr_st s) = fwT s.
Proof.
  intros s. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  destruct (negb (ds_strstart (putShortMSB s hdr) =? 0)).
  - etransitivity; [| exact (fwT_putShortMSB s hdr)].
    etransitivity; [| exact (fwT_putShortMSB (putShortMSB s hdr) (wrap32 (Z.shiftr (cs_adler (ds_strm (putShortMSB s hdr))) 16)))].
    etransitivity; [| exact (fwT_putShortMSB _ (Z.land (cs_adler (ds_strm (putShortMSB s hdr))) 65535))].
    reflexivity.
  - etransitivity; [| exact (fwT_putShortMSB s hdr)]. reflexivity.
Qed.

Lemma dblk_run : forall X flush, PATG X ->
  run_compress_func X flush = dblk X flush /\ (dmode X = 0 <-> ds_level X = 0).
Proof.
  intros X flush P. rewrite run_compress_func_dmode. unfold dblk.
  assert (IFF : dmode X = 0 <-> ds_level X = 0).
  { unfold dmode. destruct (Z.eqb_spec (ds_level X) 0) as [E|E]; [tauto|].
    split; [| intros C; contradiction]. intros M. exfalso.
    destruct (ds_strategy X =? Z_HUFFMAN_ONLY); [discriminate M|]. destruct (ds_strategy X =? Z_RLE); [discriminate M|].
    destruct (ds_level X <=? 3); discriminate M. }
  split; [| exact IFF].
  destruct (pg_mode _ P) as [M|M]; rewrite M.
  - replace (ds_level X =? 0) with true by (symmetry; apply Z.eqb_eq; apply IFF; exact M). reflexivity.
  - replace (ds_level X =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros C. apply IFF in C. rewrite M in C. discriminate C.
Qed.


Section PathProofG.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g (s : deflate_state) : Prop := ST s /\ PATG s.

  Lemma Hfl5 : 0 <= flush <= 5.
  Proof. destruct HFL as [-> | [-> | ->]]; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK; lia. Qed.

  Lemma P2g_slf : forall s v, P2g s -> - 2 <= v <= 5 -> P2g (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG_slf s v P)]. Qed.
  Lemma P2g_err : forall s e, P2g s -> P2g (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG_err s e P)]. Qed.
  Lemma P2g_fp : forall s, P2g s -> P2g (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g_facts : forall X, P2g X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = 32768 /\ ds_w_bits X = 15 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = 32768 /\ ds_lit_bufsize X = 16384.
  Proof.
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : ds_w_bits X = 15) by (symmetry; apply pow2_inj_small; [lia | lia | exact E1]).
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.

  Lemma fin_pathg_ok : forall X, P2g X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_path flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    pose proof (PATG_wrap2 X P) as W2. pose proof (PATG_wrap0 X P) as [W0 WRG].
    destruct (P2g_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    destruct (trailer_facts c0 X H Hp) as ((H1 & Po1 & P1) & K1 & O1 & St1 & Wr1 & Lk1).
    assert (HS1 : ST (trailer_st X)) by (split; [exact H1| rewrite K1; exact K]).
    destruct (ST_flush_pending c0 s0 HC0 (trailer_st X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
    destruct (DC_flush_pending c0 (trailer_st X) HC0w H1) as (_ & _ & O2 & _).
    pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2. pose proof (dwf_sizes _ D2) as (_ & _ & Sl2 & _).
    pose proof (sv_adler _ _ V) as RAD.
    rewrite (trailer_st_put_adler X W2) in *.
    unfold fin_path, dc_fin.
    destruct (Z.eq_dec flush Z_FINISH) as [F4|NF4].
    2:{ replace (negb (flush =? Z_FINISH)) with true by (symmetry; destruct (Z.eqb_spec flush Z_FINISH); [contradiction| reflexivity]). cbv iota.
        split; [apply ole_strm; reflexivity|]. split; [exact RW|]. split; [exact W2|].
        split; [intros _; reflexivity|]. split; [intros F4; contradiction|]. intros F4; contradiction. }
    rewrite F4. change (negb (Z_FINISH =? Z_FINISH)) with false. cbv iota.
    split.
    {
      destruct (ds_wrap X <=? 0); [apply ole_strm; reflexivity|].
      rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
      apply (ole_step _ X (flush_pending (put_adler X))); [exact (OUTLE_trans _ _ _ O1 O2)| rewrite fwT_flush_pending; apply fwT_put_adler|].
      generalize (flush_pending (put_adler X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
    split; [exact RW|]. split; [exact W2|].
    split; [intros C; contradiction|].
    split.
    { intros _ WN. replace (ds_wrap X <=? 0) with true by (symmetry; apply Z.leb_le; exact WN). reflexivity. }
    intros _ WP. cbv zeta.
    split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact Hfp|].
    split; [rewrite Wr2; exact Wr1|]. split; [lia|].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; exact WP).
    rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
    assert (W2' : 0 < ds_wrap (flush_pending (put_adler X))) by (rewrite Wr2, Wr1; exact WP).
    revert W2'. generalize (flush_pending (put_adler X)). intros s2 W2'.
    replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
    rewrite pending_set_wrap.
    split; [apply ole_strm; apply strm_set_wrap|]. split.
    - intros E. rewrite E. reflexivity.
    - intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  Lemma bf_g : forall X, P2g X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := dblk X flush in
    run_compress_func X flush = r
    /\ BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush = Z_BLOCK)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (ds_level X <> 0 -> slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g_facts X PP) as (_ & _ & _ & _ & _ & _ & _ & WS & LBS).
    destruct (dblk_run X flush P) as [ER IFF].
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5]).
    cbv zeta. rewrite <- ER. rewrite run_compress_func_dmode.
    destruct (pg_mode _ P) as [M|M]; rewrite M.
    -
      destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      assert (L0 : ds_level X = 0) by (apply IFF; exact M).
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_stored|].
      split.
      { intros BD. destruct (sto_bstate X flush BD) as [N0 N4]. destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]. }
      split; [| intros C; contradiction].
      intros _. split.
      + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
      + rewrite (df_pbs _ D), LBS. reflexivity.
    -
      destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      assert (LN : ds_level X <> 0) by (intros C; apply IFF in C; rewrite M in C; discriminate C).
      pose proof (slow_frames5 c0 X flush FB_CALL_ok PRE M WS HFL) as [ECF BD]. 
      split; [reflexivity|]. split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
      split; [intros C; contradiction| intros _].
      assert (HF : RefDeflSafeL5.STI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact SAFE|]. split; [exact (sbs_of_STI c0 X flush HC0 (lz_fuel X) X HF)| exact (slow_fe_of_STI c0 X flush HC0 X HF)].
  Qed.

  Lemma deflate_blocks_unfold : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
                      else if negb (Z.eqb flush Z_BLOCK) then
                        let s := tr_stored_block s None 0 0 in
                        if Z.eqb flush Z_FULL_FLUSH then
                          let s := clear_hash s in
                          if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
                        else s
                      else s in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
  Proof. intros X. reflexivity. Qed.

  Lemma P2g_blocks : forall X, P2g X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g X PP Hp Hst0) as (ER & POST & ECF & BD & _). rewrite ER.
    revert POST ECF BD. generalize (dblk X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG (set_status s1 FINISH_STATE)) by (apply PATG_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      pose proof (BD eq_refl) as F5. rewrite F5. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
      destruct (P2g_fp s1 (conj HS1 P1)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [X0|X0]; [exact X0 | contradiction]|].
        intros F4. exfalso. unfold Z_FINISH, Z_BLOCK in F4. discriminate F4.
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
      + split; [exact (conj HS2 PP2) | intros E; discriminate E].
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      assert (Pd2 : ds_pending (set_status s1 FINISH_STATE) = ds_pending s1) by reflexivity.
      assert (St2 : ds_status (set_status s1 FINISH_STATE) = FINISH_STATE) by reflexivity.
      revert HS2 P1f Pd2 St2. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2 Pd2 St2.
      cbn [fst snd]. split; [exact (conj HS2 PP2)|]. intros _. split; [rewrite Pd2; exact (Pfd eq_refl) | intros _; exact St2].
  Qed.

  Lemma blocks_pathg_ok : forall X, P2g X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathg inp flush (dc_blocks X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (pg_st _ P) as [E|[E|E]]; rewrite E; unfold INIT_STATE, BUSY_STATE, FINISH_STATE; lia).
    pose proof (P2g_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathg, dc_blocks.
    rewrite deflate_blocks_unfold in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathg_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
        split; [intros HH; discriminate HH| intros _; exact FP]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g X PP Hp Hst0) as (ER & POST & ECF & BD & SAFE0 & SAFE4). rewrite ER in PB |- *.
    pose proof (PATG_level X D P) as LV. pose proof (PATG_strategy X P) as SG. pose proof (PATG_wrap2 X P) as W2. pose proof (PATG_wrap0 X P) as [W0 WRG].
    revert POST ECF BD PB. generalize (dblk X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2g_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & _ & _ & _ & _ & _ & LBS1).
    split.
    { apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - rewrite (BD eq_refl). change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
        destruct (DC_flush_pending c0 s1 HC0w H1) as (_ & _ & O2 & _).
        apply (ole_step _ s1 (flush_pending s1) O2 (fwT_flush_pending s1)).
        apply ole_strm. destruct (cs_avail_out (ds_strm (flush_pending s1)) =? 0); cbn [fst]; [apply strm_set_last_flush|].
        unfold dc_fin. change (negb (Z_BLOCK =? Z_FINISH)) with true. reflexivity.
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathg_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|intros HH; discriminate HH]. intros _.
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|]. split; [exact W2|]. split; [exact W0|]. split; [exact WRG|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFE4|].
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      pose proof (BD eq_refl) as F5. rewrite F5. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
      unfold dc_fin. change (negb (Z_BLOCK =? Z_FINISH)) with true. cbv iota.
      destruct (DC_flush_pending c0 s1 HC0w H1) as (_ & _ & O2 & _).
      destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & FPOK & _).
      pose proof (PATG_CF _ _ (CF_flush_pending s1) P1) as Pf.
      destruct (P2g_facts (flush_pending s1) (conj HSf Pf)) as (_ & RAOf & _).
      pose proof (df_wrap _ (proj1 (proj1 (proj1 HSf)))) as RWf. pose proof (PATG_wrap2 _ Pf) as W2f.
      split.
      { apply (ole_step _ s1 (flush_pending s1) O2 (fwT_flush_pending s1)). apply ole_strm.
        destruct (cs_avail_out (ds_strm (flush_pending s1)) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]. }
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      intros _. split; [reflexivity|]. split; [exact FPOK|]. split; [exact LBS1|].
      revert RAOf RWf W2f. generalize (flush_pending s1). intros s2 RAOf RWf W2f.
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]|].
      split; [exact RAOf|].
      split; [intros E; rewrite E; reflexivity|].
      intros E. replace (cs_avail_out (ds_strm s2) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). cbn [fst].
      unfold fin_path. split; [apply ole_strm; reflexivity|]. split; [exact RWf|]. split; [exact W2f|].
      split; [intros _; reflexivity|]. split; [intros F4; discriminate F4|]. intros F4; discriminate F4.
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathg_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  Lemma dc_hdr_skip : forall X, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
  Proof.
    intros X E1 E2. unfold dc_hdr, dc_gz.
    replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
  Qed.

  Lemma body_pathg_ok : forall X, P2g X -> ds_pending X = 0 -> body_pathg inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (HST : ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) by exact (pg_st _ P).
    assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false).
    { destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [E|E]; [| reflexivity].
      destruct (pg_wrap _ P) as [W|[_ F]]; [rewrite W; reflexivity | rewrite E in F; discriminate F]. }
    unfold body_pathg, dc_body. rewrite E4.
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip X ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathg_ok X PP Hp (fun _ => A0)) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ C; contradiction|]. split; [intros _ _; exact BP|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with true
          by (rewrite E6; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN); reflexivity).
        split; [apply (ole_err X Z_BUF_ERROR Z_BUF_ERROR)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ _; reflexivity|]. split; [intros _ C; contradiction|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
    - replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
        by (replace (ds_status X =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N6); reflexivity).
      destruct (Z.eq_dec (ds_status X) 113) as [E1|N1].
      + rewrite (dc_hdr_skip X ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathg_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros _; exact BP|]. intros C; rewrite E1 in C; discriminate C.
      +
        assert (E : ds_status X = INIT_STATE) by (unfold INIT_STATE; lia).
        destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
        destruct (zhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
        destruct (DC_flush_pending c0 (zhdr_st X) HC0w H1) as (_ & _ & O2 & _).
        assert (Pz : PATG (flush_pending (zhdr_st X))).
        { apply (PATG_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
          apply PATG_busy; [exact (PATG_PF _ _ Pt P)|].
          pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est. exact E. }
        destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
        assert (W1 : ds_wrap X = 1) by (destruct (pg_wrap _ P) as [W|[_ F]]; [exact W| rewrite E in F; discriminate F]).
        pose proof (sv_adler _ _ V) as RAD. pose proof (df_level _ D) as RLV. pose proof (PATG_strategy X P) as RSG.
        unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
        rewrite deflate_zlib_header_eq. cbv zeta.
        assert (BPK : ds_pending (flush_pending (zhdr_st X)) = 0 -> blocks_pathg inp flush (dc_blocks (flush_pending (zhdr_st X)) flush) (flush_pending (zhdr_st X))).
        { intros P0. apply (blocks_pathg_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
        assert (EGZ : dc_gz (flush_pending (zhdr_st X)) flush = dc_blocks (flush_pending (zhdr_st X)) flush).
        { unfold dc_gz. rewrite Stz. reflexivity. }
        assert (FW5 : fwT (flush_pending (zhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_zhdr_g).
        revert O2 Stz RP5 BPK EGZ FPOK FW5. generalize (flush_pending (zhdr_st X)). intros X5 O2 Stz RP5 BPK EGZ FPOK FW5.
        assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
        { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
          - exact (proj1 (BPK P0)).
          - apply ole_strm. reflexivity. }
        assert (ER : (let '(s, r) := if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Some Z_OK) else (X5, None) in
                      match r with Some rc => (s, rc) | None => dc_gz s flush end)
                     = (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush)).
        { destruct (negb (ds_pending X5 =? 0)); [reflexivity| exact EGZ]. }
        rewrite ER.
        split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
        split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
        intros _.
        split; [exact W1|]. split; [exact WB|]. split; [exact RLV|]. split; [exact RSG|]. split; [exact RSS|].
        split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAD|]. split; [exact RAO|]. split; [exact FPOK|].
        split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
        split.
        * intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
        * intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathg_ok : P2g s0 -> defl_pathg inp flush (deflate_core s0 flush) s0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_Zg_defl_pathi ()) [] "#&h'p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g00W^S10p,2s0O1f0Q!s2+g00YDS1!s-$_S12p,2c!sB%!sG%3S13g00[9S14!sY,\Wp,3inpp,5flushg00^8!s\&!s8%O2S15!sW%4S16f0Q13Q!si+f1!s5$1g00_VS17!tD,O2S18g003mS19g004GS1:Q!s%$g001VS1;Q1;O2!s'$S1<Q!sD'!sG%a0S1=g00bCS1>Q1=O1O2Q!s0@O2S1?g00beS1@!tm&Q!s0+O3S1AQ!u6%8Q1Af1!s-$1g00d?S1B!v1,eY!u;1C!s\&!sI'!s[%g5S1D!s[,hRS1E!sG+CQ16pB1000f0Q!sM+Q!sH/g00in!s5$fCO2Q1!s}&kZS1Fg002oS1Gg00l6S1Hg00G>S1I!uA'1S1JO2g00mXS1KQ1Jg00n4S1Lg00?eS1Mg00@CS1Ng00@hS1O!sZ%PQ!s@$nQS1QQ!s%,!sD&RO1S1SO1S1TO1S1UO2S1VO2S1WO2S1X!tp%Q1FQ!tf$o6S1YQ!ta0ZO2Q1KQ1ZQ1V!wT%[!uJ$10Y!yz'!vp&\!sp$9Q1;g0128!v3+MQ1N!s%O!u0&]O1!s$%S1^!s1'!s9,_O1S1`O1S1aO3S1b!tJ/3[S1c!tM/!uv$dO3S1e!ug115;S1f!ud'!u_%!s5'!uf+g!vC2JZS1h!sZ1h!sZ3i!t^-08>!sE+!t{$j!tx+6^S1k!tx/!uM$lO3S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1t!yx&XQ1t!{4&!s1%1Q1[Q1s!s:&!s1%1Q1\Q1r!s:&!s1%1Q1bQ1q!s:&!s1%1Q1eQ1p!s:&!s1%1Q1gQ1o!s:&!s1%1Q1iQ1n!s:&!s1%1Q1jQ1m!s:&jQ1mg018C!v[+!#4'+Q1F!s3'!un$Q!xh/uO1S1vO2O2g019j!}n,fRO3!wM+I9S1w!zj1xO2S1yg01;H!s[-SO3!wQ+Q8S1zQ1xQ1JO2S1{g01<hS1|!sD%E_S1}!s`$O1O2O3g01>@S1~g01>\S20Q!sD+Q20!sz%Q1{Q!se$f0O2O3i201apB0120f0g01@0S21!|6%O1p,3HINO6!s`2Q!sH,O2S22O3Q1~!s>$2!sM$!sS&f0O3i211z!t,$1!t,$ALQ1;!sc&2S23g01Bd!ss+!t7-23!uD$D!#4c$fX!yP&Fg01EaS24!wE-25g01F?S26!{J-FQ!s5+Q!wa%S27g01G!|v%fY!sw'!|e%IBS!~_+O2S29!sC/JgS2:!sC-;!s@$zQ!#39+!sE0<g01LHS2=Q!|91]O1S2>!tY%?O2S2@!tR%29Q2@!zA%!s1&1Q2;Q2?!s:&!s1%!w#$!sw-!tS$2<Q2=f0Q!s}%!w-'Q1lf?O6!sG+Q1l!sH$S2A!z`$LeS2B!#:}$00S2C!#;A$2Dg003MS2EQ2Dg01MCS2FQ2Fg01M`S2G!tH&g00MaS2Hg01OCS2I!#=6,2JO2Q2H!|6,GO2S2KO2S2Lg01P[S2MQ!t=$!sr$g01Q;S2NO4S2OQ!tE'RZS2Pg002RS2Qg01S8S2R!tJ+1TXS2SO2S2Tg0024S2UQ2Q!#>t+1V;S2VO2S2WO1S2XO2S2Yg01WTS2Z!sl$Q2NO2S2[!t?%Q2QQ1Z!tx&\Q!sJ&g01Y0S2]O2S2^Q1:!u'$>Q1;O1!ts%ZL!sN$!~}/>!{g$Df0Q!u['f2f0O4g01[iS2_f1!sT,i221ri232rcn10112200021012300S2`i241xi252s2n2001124000120125122S2an010!s#$2!x2%b!s73c!s701Q2D!#;K$]FS2df!#?<'2e!s=%^_S2f!}4&!w5+!#;P&!#5B$uO1S2gO1S2h!},%iO3Q!s[:Q!#;d,R!#;L,2j!#51&!t4;!#>J$NQ!t8%k!#<2/2lO3S2m!|P%n!#9@&!#;1$y!}J$xg01_9g01_Y!#3n/oO1S2p!s_%!#9%$1Q2mg01`9S2r!t`%!zu+2>O3S2sO1S2tO2S2uQ19Q2Df1!xH+g01`RS2v!s4%Q2[O3Q25O4S2wO3!#BO$Q2rQ2!vQ$xQ!#:}%1Q27!tJ'!}t%:!uy2`!u]%y!tw%z!sS$m!s+$!#5m$!zg$3S2{!t`&2!t`+Q!t[,^O3Q24!wv&|O4S2}!tc0{O1S2~!tT$!up&!tW/GO3S30O1S3!#D8$1`oS32g01bJS33!{\2S34O1S35!wK'FQ1GQ2Rg01coS36Q!sE%7O1S38!#?_$38!#B=0!xc%T!xU039!uv$3:!tr$df3Q37!#7T%!u}%YQ1IQ!s}%;O1S3<!u,&=!v5&4!v5,33Q37!v,$OO1O2S3>Q1GO4S3?!v2/3=O1S3@g01ePS3A!#KQ0f4Q37O4!sT%O2!s$%!sb&30!vC%g1!v84B!t[5!wj,ZQ34Q2]O2S3CO3Q!wm$3D!ta0BO1S3EQ!t\74!t\,!s-3!tn1!s6,i261ppB0126Q2BQ2Eg01hOS3FQ2E!tw$EQ3FQ2FQ2Ff0Q!#7o$K!#>^$71b!s_$7p,3HFL!~Q+!#6s,hoS3!wH$H!sD4Q2VO3S3I!s<3IO3S3JO2S3KO2Q2fQ3HQ3K!tY2!s/$!tZ,S3Lf0Q3HQ2B!xJ$G!vj$!t?&f0Q3G!#4@,f0!tI$!s3,IO3O2!#>4,f!x~$MQ1Ff!#>a$S3NO2!tP7HQ2If!ve$Q2Hf2Q1G!vs$3i283HflpB1128i293HFL!s3$9i2:!u_%!vX$:S3O!#6$+3G!tw1Q3G!tx-!s4$!ty3Q3G!#@b$3G!#@[%g00UdS3PQ2E!tw2!sR$!tx$!sT$G!x~'0128!s+$9!ya+0!x@%fBO8i2;2H0!sF$;f0O1Q3K!w[$IQ3JQ!w=%I!w=&2VQ!uE/2V!uE22V!uE/2V!uE62V!#C%%V!uE&Q!u@82V!u@'2V!u@IDO8!u:/J!u%'I!u%1I!u%3I!u%0I!u%7I!u%&I!u%AI!u%+I!u%Vn20!#=M'11000!s'$!sFCi2<1opB212<Q!#C-,1jJ!s2$fcO2!#H%$!{?&L!#I#$!s4&E!#6e$!#AF$f0Q2OQ!#>|2!#>l%!sO$!#<f,!#<9$!#;f&!sg&1!sg7Q!#;_-!#;W3!#;0-!#:z&!st&2!st9!#:p,~Q11Q31!s+$5!s+$:!uG03!sh8!#9H&!#9&&!sS&4!sS7S3QQ!#8~,3@!#7;3Q3Q!#8rAQ!#8^&!sQ$!#88+!#805!sH$!#81U!#7K$g01kkS3R!wo@c!wV$S3S!sj%S3T!w\Lc!wC-S3U!wF@c!w,$S3V!w01c!vlC!s_%!uw+S3WO2S3XO2S3YO2S3Z!tM'[!v{32c!v{$S3\!sI']!w%82c!w%-S3^O2S3_!s4'`O2S3a!s4'bO2S3cO2S3dO2S3eO2S3fO2S3g!sH'hO2S3iO2S3jO2S3kg01lFS3l!}3%pO2Q3RQ1XQ3jf^Q3RQ2qQ3ig01mcQ2oO1S3m!#3j&pO2S3ng01nHQ1PQ1UO2S3oQ1KQ1GQ1PO2S3p!sR&1U!#B/$1GQ1V!x{'S3q!s/'r!sN'!s\$sg01o0S3tg01oL!t&%f1O3pB0000i2=2H!#U[$=S3uQ3sQ3t!sf'!t'+pB1!sF$vf1Q3Pg0200g020V!t4'O2Q3peO1S3wQ3qp-0Q1;!s%%g0217g021WS3xg022Cg022oS3y!sC%3XS3z!s1%4AS3{Q!s%$g024`S3|!#DF%2Q!sU$Q!sP$!sH$|!s<%!s6%|O2O3O3g025?O2g025kS3}Q3xO1O3S3~g026KS40!s8$g026kS41Q1;Q!s+-g027IS42Q1;O1f3g027gS43Q1;f3O2O4f2Q!sC&O4f1!s2,g028ES44!s5$g028cS45g029GS46!s;':2S47g02:QS48Q48g02;1S49g02;QS4:Q!sQ&Q47Q!sG$Q!sB$<5S4!vb&<`S4<!s1%=CS4=!v{$OO2S4>Q!s4&!#G{'!#Xh$4?O1O2S4@!v7$=f!sM-!#G5$4A!u4$>MS4BO7g02>mS4CQ48O1Q45!ta7Q!tx9Q!ts'?OS4D!t3$GO2S4Eg02@2S4FQ4>O4Q4BO7S4GQ!t2Ag02@YS4H!tNTQ4EQ4FQ4@!t9&g02A=S4I!sX7f5O6O7!tX,!t<:G!t?B>!t?$A!t?&O7O8O8O8g02Aa!s],9O2S4Jg02BCf0f!#>y%g02C5S4K!#EJ&g02CUf0f2O2Q4KO3dg02DA!vi%f1O3O4S4Li2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~:$Ai2B4__x!#8x$Bi2C4__x3!s4$Ci2D4__p!sP%D!}t/!#AL%1z!tj%f1O3Q3MQ!#Gm'4O2f5!#G~-3O2S4MQ1Ff3f4!#:H+!s+212A!s+$B!s+$C!s+$Df0Q1WQ1JQ2pQ1xfAfDfcO7i2E7__arith!uM$Ei2F6__sat5!s6$Fi2G!s6%4!s6$G!s<'H4cstr!s4$HQ3RQ3TQ3hQ2uQ11Q2mQ2tQ3Sf0!s1&!#DY%l!ui&2EQ4KQ2PQ2Qf0Q2SO2Q2XO2O!vN%1g02D`S4N!#LV-2S4Og02EBS4PQ3IQ2WO2S4QQ2W!st$!s:$!t$1Q2l!t%$S4RQ2Uf1!#fD$f1Q3Ig02EeS4S!sX0!sM$Q4K!sN&4f0O1O2i2I1F!te$If0O1Q2rQ3IO1S4T!#E{&!s`'3F!s`$2!sS,i2J1ei2K1nn102127!#\{,J1012K!v]$7!s+$2!#ZT+f1!#E%'4KQ2Y!#E%'4KQ!#Pa%D!#E%+[Q!#]82!#D@%0127!ts$DQ2wO2Q2Yf0O6!t;$;i2L2F4!sJ$Li2M2E6!s2$Mf1f0O2!#G1'1012!t$&!#GO$Q2xg02FDS4U!tP$Y!#Fe%!#Fh$!u&%2P!sl%S4VQ3F!#J&'2Ef2!s6$S4W!s6&1!s6&XO2S4Y!#<M%4ZQ2fQ4X!sJ&0!sJ$!#PK'2Pf2f1O2S4[!sc&!#?u&4]Q4Y!sL,3!~K$3F!#AD&g02F`!tg'^f0!#Ie,1!vT$000i2N2b!x/%Ni2O2b!}i%!#do$EQ4]!|X$N!s+$Of0Q2TQ2XQ4N!#_W,!{3$4P!~7&!s>03S4_Q2TO2!s^$!zs$4_!ub/Q2X!uJ&`O2f1Q4_g02GB!xy,!vl$4`Q4OQ!{a8!{M%!sj&a!{Q$!zd&3FO2S4b!{/-4TQ!{g+!z|&!s_&cf9Q3R!}p%!{m$4O1!{=/!{371!{32O3i2P1E!s[$P!|G'4_O1g02G\!tE&3F!uH,b!zp&P!t061!|=7O3!{0%O4!st,!|9-!#N<'!#L{I1!|W9!#L{M2!sh8!#L{93!sS7S4d!#I5B4d!#L{K4d!#L{B4d!#L{I!#3P$R!vjFb!#L1-4e!vT@b!v;6b!#L-Cb!uwL2b!uwC2b!uw>S4fO2S4gO2S4hO2S4iO2f\!|$$7Q4if=!s1$zQ4hQ3mQ3nQ3oQ3rQ3uQ3vQ3wQ3q!#=z%3~Q!#GB%!#G7&!#G+%!s632!#GW-Q!#GC$2O2!#GA-S4j!s5/O4O4Q!#GC%!#E'VQ4<!s+$!#F9$!#m6$]O1S4k!#FA$lQ4>O3Q4Fg02H6!sQ$!#EW$lO2!s1&2>O2O3!#C&%!#ESAQ!#EuC!#EYGl!t<4!#E7_!u=%yO2!#E?1Q4JQ4L!#D<$!#D0$!#D#$!{v$A!s+$B!xQ&1FQ1z!#9S$Q2AO2Q3MQ4MQ11Q!#C3%!t-%!#C4Af0!#{=6f8f:f>O!#Bm$E!#B]$!#Bi-!#Ba+1mQ4gfCQ3RQ4eQ4fQ2{!#BX%1GQ!#BX%!#4/%!#BX$1GO2Q2^Q!#uJ2!}{&0121!#?#&}O2Q1Zf0O6i2Q2A!#>M$QQ2~Q!#>H%\Q3F!v+'!#>H'Q!#<_&m!#>H%!#o|%f2f1O3S4nO1S4o!|~'p!sF,1f0O3S4qO!sq-!#>6%r!#:E%s!s]'tQ4o!sL,!#>65HY!tU'u!#>6:R1y!uH$R!s+$4S4v!uB&4t!wb$R!s+$4S4wf0!#s2$!#U9$!#9x3\!#9x4!#9&=1!wD8!#9&9!wq8S4x!#9&Cx!#9&Lx!#9&Cx!#619!#^_$2I:S4y!#qg/fy!#5v>!#VF%!#5x+3!xm$O2S4z!#50C!~Ue1v!~U+S4{!#3YE!t#@!#3P$5O2Q!#TC-Q4{O7!#3UBS4|!|I'FQ1G!zm%}Q1Ff0!#j3&!sB%25f1O2Q3N!#\&/AS4~f!w9,IO2!#35@O4Q10Q34O1Q3R!z`9!$&y2!{4$!s:/O2S50Q2UQ2Q!#{+02S51O1Q2EQ50Q2QQ!#y;$!#|?'!sx&3>g02JdS52!#X+$KFS53O2S54O4!sQ3!w^$!tB$4!{e255!t6'P!#O]%1J!tR&6g007aS57g02L[S58!v='O1Q58!$42+O1S59O2S5:O2S5;Q2XO2S5<!uc';Q50Q3C!ta1f1Q!u-$f0O2O4i2S1s!$+|2S123S5=!uA34!uA,S5>!uD3?!#kT2`!$,{75@!#3'45@!~gC!s\%!~gH5@!~gC5@!~g6Q31!#8^%51Q3FQ4vQ4wf0!y50!#67851!#675!zOE!z?$f0O1Q55Q!v\J!vY5!t$=1!t$PS5A!wJDA!wJ8!#6<%N1Q34f!~K'0!$&g$5B!#vL,:!s:&C!$&v$5DQ3=O2S5E!sZ%5BQ5!vZH55!u:<F!yr6F!uNDF!uN6S5Gf0!tb%g02OZ!$P~-3HC0Q34g02QBS5HQ!$QD-Q34O3S5IQ14!$-f$5Jf7O3O!$/3$!sO07O3S5K!uh,!ut%!#6E&Q5CO2Q1FQ5C!vY$!sr$L!ti%!#_M$!#~V$8Q2R!sD&NO3!s?+g02Q]S5O!w:$Q5O!sI&P!sI-Q1f!sD%1f!sD$!#{0'1HQ3;O1Q1HQ1I!s_&QO1S5RO3S5S!vA'O2S5TO2S5U!x/&KQ5UQ!vV%!s1$!uP%5T!s:%!s1%3lQ37g02S;Q5K!vC$7O1f:O3!$'u$!uK'g02SVS5VO3S5W!s?2U7S5XO3S5Y!uz-SO3S5ZO2S5[!sp%5WQ5[Q3:f0Q5W!#Dz%5V!#:G%4}Q1Kf0Q!$2r$!#D]$S5\!#>+;!#>%3!#L4$!#=|+!#hc\!#<g$iO2S5]!#<d'!s^?5]g02VXS5^!sc&39O2S5_!#Iy'!#=D:!yq,2i!#s+$2i!ux&f0!#<b@!zT-V!sa%5V!sa&eQ38!#`'$!#X~'5[!wG$YQ5Z!wG&Y!wG'XQ!w+~!w+DjO2S5`!w+I`Q5^Q!vtQj!vt&j!vtUX!vt&X!vt>Z!#hZ&S!vc~!vcElO2S5a!vcIa!vcUl!vc&l!vcT2S!sa&S!vc<!$/oX!t7$<Q3:Q3@g02W?S5bQ37f<!{M$DQ3=Q5Df;Q5Df0i2T2X!sx%T!$34$=Q4SQ5Df2!#k\$!sA,!t;000!s3&O3i2U2A!sN%U!#\78_Q37!#D@'2!#:\,Q2!$Vc+Q2Rf!$Z8'!s2%!v6&!$C$+1YQ1If1O1!$C&%O1!t<7f2!t;,f2!t:+3RQ!$C&3f2!t@-2!t@+S5cQ!#A@@Q!tZ&2!#FS$d!#G/%e!#EZ23f2!$BV+Q!#H?4f2!#H>:!#>s9!#@A'!v/$!tG%3S5f!#B>A!t~'3!vZ'2S5g!t{53!$DS,5h!t~73!t~RS5i!$D%+5hQ1GO4!#fh+rQ5f!x375if3!#@q-S5jO2f6Q3RQ5cQ5jf1Q4N!ut&2Q4PQ5fQ5eO2Q5gQ!#kp$!yG/4!yG+!xD@!$LI+!v/,6!v//k!v/76!x/S6!x//!to%6!to+S5l!x8@f!#OB33f!$IP-5m!tr77!w{Tn!w{-m!w{$S5o!w~0lO1S5p!x%6nf!#Et/f!ua15!ua-qQ3RQ2d!t9-kQ53O4S5r!vD'!v,+!t]/!sJ%sQ!t`,S5tQ!t[8sf7O4S5u!sM'vO2g02XoQ5rf6!$1w$ZMS5w!wL'2O3!y{$tQ5vQ5l!#_z%5oO2i2V2_HpB012VQ5pQ4SQ5uf0!#{4$i2W1C!sB$WO4O!#x<$U!#qC&5q!#UR$2dQ2_f6!#4K,6O2S5x!u^1_f!#6&,S5y!u\$S5z!u8'{!u_9y!w<,S5|O2Q5HQ!t%%!$WC,f6O1Q2iO3S5}!s>5jO3S5~!s;2lO3S6!x7$!#69/1H!zv+S6!#6A%6!$jf&Q11Q60!#7],!sS$7!xh,62!#bL%!uf$!#V++2S63!xX,!$P7,f8Q2]!wc$2|!#3F+!zL&!t<%62g02[kS64!v9263f8!v9'!sX,5~Q!sP4!vc/Q5}Q36g02]NS65!u3&2C!#6y,Of8!$WZ%O!#KS$!{O+c!s@%d!s;&!vR&g02^kS66f8!#9j$FQ!s2%Q1MQ4kO1S67!w,3g02`JS68!sY-8!tD0!w]4h!sQ'K!s2&!wY-!#;;%:!sI'!s8%z!s8&!tU$?O1S69O2Q2y!#4T/k!sH%l!uH4alS6:Q1I!sz$1S6;!xy&;Q1!$<O$MQ1^O1O2S6<!t|5Y!s`-=!s`&=!u$-32Q65!sG%!t[,!#>Z%!zm$6>!sw02:!#?%,!s2$Q!tE%S6?Q!#8I$63f!$I:&!$[>+f0!zX+@O1S6A!z[,9!z[/B!z[,33f1!#=p,1GO4S6C!#5x'6@!yu56Bf1!#Tf2!s$9i2X2X!#nE$X!sV3!$/U%!#4U${Q5|Q5lQ4SQ5!#o|$!#C9&WQ5pf5f1O!$&7$V!#4E0!#~5,1!#~5&!$#?34O4i2Y3BPK!s_$Yi2Z4RST!t-%Z!s+$5Q37!#mX$!sZ$Y!s+$Zi2[3_!$SN%[i2\4FPO!sj%\!$-t'1100!$-t5!t{%!sL?2120i2]3Hor!sS$]i2^3PPf!s3$^!$/|>212!#_a$!#^'I!$'0$!#]&M6D!#Zn46D!#ZnB!s\%!y-2eQ51!$2b-_2PN!uX$_Q30!#sq0!#b&,!uA=2Qf!#C}$!uHRE!#b{B6E!#b{10121Q5<Q2E!$/7$f0O2S6F!tp$EQ5<f0O3S6GQ2EQ6G!u4Ff2Q5=Q!#f>2!u#<H!u#DH!u#0i2`3ERKpB112`f!#uZ&5<Q4KO3S6IQ3R!tp>5=!tW<J!tWDJ!tW$S6K!sK'B!#?U%3D!vg&VQ3EQ4SQ6Kf0Q2!$7b04V!tq$!s7+f!$Af$S6L!s6&1!s6&M!$&E'6NQ11Q6M!sG&0!sG$O!$7V&4[!sW&O!#4r&O!t',3!t;%6L!ss'g02cK!||%f!#P%-!#x8'!u7$!zr%OS6!$<o$EQ6N!$7?-S6Qf0Q5;Q2Xf2!uB-Q5;!tZ&R!s7&2X!s7&SO2S6T!u>$RQ6SQ3Bf0!s1&6PQ!sv%6Q5:!sv26!se&U!s7':!s7&V!}f%6UQ6V!ss&!s1%!tH$1;!#oK%3S6W!su$FQ!#oD09O2S6XQ4TO2S6Y!sW$!#},,4m!vV%4n!wI'ZQ4q!sC'r!tR&[!w7'[!tB%f3f2O3S6\!w1,l!w1?i2a1m!w0$!$Qu$K!tU&6Z!w,$a!s+$Kf0!uB%f!$77'Q3RQ!u2$!u,35!#7{$2S6]!y{&F!#~R$!u<'^Q1F!sI'_!s[,!#~v$6`!uN&!$V<%Q6a!$G,$2!yS-dL!ySD!uC2^!uC2!wN2f1O3S6b!uP'I!$~j$!||+1!$FM&!#5c$0!$e,$!|2%!t6$:f7Q2Vf0!$CW'!#vm%V!sP&S6c!v&&~!{/$c!{8%p-0f!uF$lS6dQ3tn01127!#4U&!t$$Jg02eIS6eQ4K!t-$6d!~3$d!v^%f!#82&b2E!w_%!$>;%Q4Te!#<s$c2E!~o%ci2d2E!#=i$d!#;210!#;21`!s~%!sR$!sx%`!sX=S6g!s[/!#LB$e2N!$'+$e!#>z%`!xY'<!$+H$6h!#5u/2_Q34!#Af-i!$\v$6j!#5]>i!#76,!sr$1Q6WQ6YQ6jf0!s1&11!zg&!s:%X!$AJ%6jQ!#5l'4ZQ4]Q4\!$FB+3!$@B%W!#v2'4^!#4ZFk!s{&4Z!#4Z0l!#4Z':O3S6m!t8+Q5;!v-&nQ4`O2S6oQ2fQ!s4$!xU$Q6nQ6kQ!sh%6Q5:!zk%p!sh-6!sh&q!#4O+!s7%rO2S6s!sv$qQ6r!sv&q!}i,4pQ4tQ4sQ2rQ6\O1!ub'u!ub>!$0K&6t!sn&4p!$0K/6u!#34'!tx$v!t'$WO1S6w!zz'f?!#EC$212d!z%-d!#HE$r!#3Z26]!wU%1Kf1f2O2S6x!#3T&yQ1Kf0f1!#:%'6`!us&!#RT%Q6zQ1Kf2f3!#3H,ee!#3HC!u]+{!#3K&y!u]1|Q6bQ1KQ59!#3U/O2S6}!#i%:!$Ul+!#i23!$_12!$>n4z!$>R0!$>o/6~!$?>2!sd,jO4S70!sc1!$?5`=Q1;Q2hO2S71Q4F!s7'kO2S72!$>cJ!t0?72Q5^Q71!sr4!$\w84O6S73!$=dJ!s+$!$Z?,6_Q6xf!#U</!$0|$!s+$!$YT$DS74f0Q6d!#913@f5O5S7!$=OA!s+$c!{Q-c!#kJA!#7$-`f0O1S76!$O{84aQ6d!ts$b!$Or$!#9y'4K!$OT&77!}0&9!#\b$!#8#,!$P6+c!#:=%!#L+&!#:B+Q3tQ6d!#:=6Q6eQ3F!#:8&!#:-&!t,%S78!t0,!$Xj:f2O1!s[$!#PH%!sa%!v;IO2i2f2R!#<r$fi2g2R!sf%g!#:}>012;i2h2R!#;Q$h!sRCQ3EQ5bQ34f5f4!#>/%V!#:s&!v2&1020101f0!uC&!to%7Q!#MwJQ1G!#MxU79!#JFB79!#Kw/e!$EF,0O6i2i2P!u\%iO4!t{$!$8qJ!u/+5L!u/-2!$7J05R!#k&$5:!$a1%!#NL6!uaJ:!#R}47:!#R}B!s\%!$1=3!sV%!$5a07:!vjD:!$AJ7e!vV<2a!u&52a!$RYCa!u&L2a!$RYCa!u&9i2j3PP!zj%jQ2\!#V,-k2A!#@]$k!$Q0$O4O4!$b41l2N!$[;$l!sG+11Q2nQ3kO2S7;!#i$&!%SX%2S7<Q7;!sJ+Q7<f0!s1&11!$x#$!s:%!s1%11!$x0$!sN&!s1$11!$hJ%!s:$!s1$g02fES7=!$_f-lO2g02feS7>Q2mQ2rQ2mO1S7?O2Q!s9%7?!s}&mQ7=!vG,>!sG&sQ2t!s1-!sR&s!$ii/6d!$ii&f0f5O1i2m2C!#4$$mi2n2C!#3`$n!#3`5!s-%!$e=+eQ2xf7!#zO$!%V3$[Q3f!v'&!s1$11Q27Q3e!tX&!s1$11Q2zQ3d!s:&!s1$11Q1mQ3c!sb&!s1$11Q3UQ3b!vS&!s1%=!%H='7@!u^${Q2~O2S7A!s4+!s~&{Q2B!y~$}!s+$e!u+$6S7Bg02gES7C!$7D$2]Q2|O3Q2c!#b>%!$#l$Q!#:T$DQ2~f3!uX%a!t`$[Q3`!t`&!s1%=!$E/27EQ7>Q30Q31O2S7F!s4+!s]&0!sw'_!sw$]Q3^!s@&!s1$!#\0$6FQ!#[q'7<pB112`S7Gf1Q6I!#UF+;Q2Xf1O3Q6TQ!#L60Q3B!uv&3DQ!uj$hbS7HQ3D!$:\&g02j@Q34!s%$PQ5wQ5QO2O3S7IQ3P!$9P$kbS7J!$8g$7KO2S7LQ7C!%?b$!vT$O6Q2cf5!vV%i2o2R!#dw$o!#9V$S7MQ6h!#LI0d!#LI5d!#LI'6kQ6lQ6mQ!#Jg;Q6pQ!#J466tQ6uQ6vQ!#Hv':fl!#Hv@6{Q!#G-$!#Fqc!#F,'70O4f2Q6~!#E{g!$}c%u!%%7$S7NQ4F!#E-6!#EzV1Q5^Q7N!sr3!#E_RQ74Q!#Dm&i2p!$w,$8!s6$pi2q!s6%!#AT$q!s<%!s+$!#E%e!#D~8!%9D0Q2PQ2TQ2U!$-m%!$t7<10!%9QQ!t%,4!t%=!$h6+7O!$kdC!sx,5!sx<!$Ym8!s`,6!s`;S7P!#?VCP!#?VLP!#?VCPQ!%9{LQ!v<A!tg%!un@7!un=!%<kC7!%<k<S7R!uq4!%<nC7!%<n>Q!sx5!uA28!uA=S!tI-S7T!tL9S!tL6Q!sS:!tI29!z6=!#]?+!#N_&f9!#N^%!#O#'i2r3RK2!s3$ri2s3RK1!s3$si2t3PG!s@%ti2u3PG!s@%ui2v3PGO!s3$vi2w4EBUF!s4$wi2x3PO!#n_$xi2y4PER!#Wf$y!#P9$!~J:Q!%%V$!va9U!~NV7U!~$0V!zj@U!#Ia5U!zADU!zA>W!zA4U!xv0X!xv9U!w{-S7Y!sv,Z!s1,[!}@5VQ7[Q7WQ7ZQ7XQ7YQ!#T+'A!y6%pB!#T+'!#y~$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!$i0$!#T\'!x$;!%,v$!x$9\!x$W\!x$0]!x$@\!x$6\!x$D\!x$>^!x$4\!x$0_!x$9\!x$0`!sv,a!s1,b!x$5]Q7bQ7^Q7aQ7_Q7`Q!#Wh%!wlX!$%^:S7cfofnfSfRfKfJfCfBf2O9pB!#XSX!sR$!$$P$!#XEC!s+$!#X?FeQ3EQ7H!#O$&Q34Q7IQ7LQ5H!#O?$Q34!$/0%!$7p&5N!$8+$7d!s:1jO3S7e!s7-lO3S7fO!$1G25R!$0J$5R!$1;,7f!$09+!#VL$3S7gO1Q!%J}&!x$&!sQ%7g!$/_4!%K-%S7h!sW4eQ!s;'Q7dQ36Q65!#Hw%i!$6n2P!$6j8!sU$!$6k3Q6!%eN%7jO2Q1FQ7jQ!$6^4Q68!sL&k!sL&k!$6Y=!sQ&!$OX%7l!$6Y35L!s4,zQ5LQ!$6I7!u#&!$6J1Q6:Q5QO1S7m!t-&mQ!$618!sL%n!sL&n!$6,0!vU$11Q!$5o$!$5L'2cf!$5L%!$52+cQ!$4^A2c!$4^J!{l$!$4X;O6S7oi2z3N!#Mn%!%{Q$!#`FA!~S/!|<'1!$2n9!sL$i!#QE$1!tE%Q3Z!v1$5Q3Y!#QN%!s1$!#6&$3X!s:&!s1$11Q3VQ3W!s:&VQ3Wg02m7S7pp,2c0Q34p,4HC0wQ5HQ!&5m%!}4$S7q!xF$?Q1@!y5&r!&4T/7sQ5HQ5IQ5JQ!$wT1p+02;!$Xf;4|Q!$sn-p+01KO!$sq-!#KH$!#KT/O4O3O3!#[O$!tt+7O2S7t!z?'!tw%7O1Q7rO3S7uQ11g02n_Q34!sR&v!sR':!s%U<Q1;O2S7wQ!&8['!s'f!tQO7wQ20O2!s'G!t0,!s:71;O2O2g030<S7x!vR&xQ!$hH&!$i|'MQ!$j&+!#4W$L!$Py%9Q2CQ37Q3!$RO+!sK'g031\S7y!s}&y!s}-19Q20g033>S7z!sF&z!sF-5S!#3P&w!$im%w!~q$!%f%$!s$/S7{O2S7|O2S7}O2S7~Q11Q7tQ7}!{P%!s1%11Q7uQ7|!s:&!s1$11Q7vQ7{!s:&!s1%!#:%,7g034c!#Ym&7Q7If1O5g036FQ1;Q7J!u/&KQ7Kg036d!#5K$7LO6f>O6i2{3_H!#`0${i2|!$iK&|!$>7>!#<''[!sLH!$?'=S8!#3>-{i2}3OL!tP%}!#3q>!tPmi2~2P!#tK$~!sR$_!#?O'12S!$Br5S!sL$!#A-%!#5eGk!sxH!#At%!ulCi303_H!vA$30!usH{!x9~!x9-!ug'212l!sR$Lf0O1!%R#%2DQ2wQ7BQ!#dT'NQ25!#dT$7Q!%G_'3!%G_%6!sg,!vVDM!t5$7?!#hb:!$HH+!$7?$!#hVK!#:[%!#hV~!#hV,@Q!#h@3!#gSFEQ!#g6b7Gf1Q!#e-m!#}/47cflfk!#IX~!#IXi!%tb$!#AJ~!#AJiQ!#AE77qQ!#@sA8!#@sNHO!%5fC!#@s%7~Q!#7n0!s+$!#7g~!#7g,!tF$!#7a~!#7akp!#7Z~!#7Zci312N6!tr$1!ulH!#U9%!xTH!uFx!t@5f0O4i324RESTpB2132Q2L!#}A+Q15g038K!{~0!&#r$!$'a$!&Z-%!#Ty$!%zN<15!#\%U15!%XhI15!#[~415!#[~B!s\%!#k3G15!#h@B15Q!#k3L!s6,eQ16ei333Pd3!wE$3!ye$3i343Pd!#@B$4!#74Bi353Pd1!sS$5!sS?2!sS$63RLF!t;$6i372N2!s2$7!s+/i382N1!s2$!#sO$8i393LB!{,$39i3:2W!s2%:!tkE;3RS!sS%;!zl2!sS6<3RLA!sS$<!sSE=2WB!sR$=!sRE>3HSZ!sS$>!sSE?3TIE!sS$?!sSE@3RAO!sS$@!sSEA3RAI!sS$A!sS?2120i3B1V!sQ$Bi3C2XX!s2$Ci3D1D!s1$D!wBC!xzEE1K!sq$Ei3F1H!s1$F!s\EG1P!sQ$Gi3H2H!xJ%H!s]A3Fi3I2P!s^%Io").
Qed.

  Theorem patg_core : P2g s0 -> P2g (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof PP0 as [HS0 P0]. pose proof Hfl5 as Hfl.
    unfold deflate_core.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [cbn [fst]; exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g_err; exact PP0|].
    cbv zeta.
    pose proof (P2g_slf s0 flush PP0 ltac:(lia)) as PP1.
    assert (Pd1 : ds_pending (set_last_flush s0 flush) = ds_pending s0) by reflexivity.
    revert PP1 Pd1. generalize (set_last_flush s0 flush). intros s1 PP1 Pd1.
    match goal with |- P2g (fst (let '(s, r) := ?head in _)) => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : P2g s2 /\ (r2 = None -> ds_pending s2 = 0)).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (P2g_fp s1 PP1) as [PPf Hor].
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; subst s2 r2.
        + split; [apply P2g_slf; [exact PPf | lia] | intros HH; discriminate HH].
        + split; [exact PPf | intros _; destruct Hor as [X0|X0]; [exact X0 | contradiction]].
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)).
        + unfold err_return in Ehead. inversion Ehead; subst s2 r2. split; [exact (P2g_err s1 Z_BUF_ERROR PP1) | intros HH; discriminate HH].
        + inversion Ehead; subst s2 r2. split; [exact PP1|]. intros _. destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep]. }
    clear Ehead. destruct H2 as [PP2 Hp2].
    destruct r2 as [rc|]; [cbn [fst]; exact PP2|]. specialize (Hp2 eq_refl).
    destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)) eqn:Efa; [apply P2g_err; exact PP2|].
    pose proof PP2 as [HS2 P2'].
    assert (E4 : ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)) = false).
    { destruct (Z.eqb_spec (ds_status s2) INIT_STATE) as [E|E]; [| reflexivity].
      destruct (pg_wrap _ P2') as [W|[_ F]]; [rewrite W; reflexivity | rewrite E in F; discriminate F]. }
    rewrite E4.
    rewrite deflate_zlib_header_eq.
    match goal with |- P2g (fst (let '(s, r) := ?head in _)) => destruct head as [s5 r5] eqn:Ehead end.
    assert (H5 : P2g s5 /\ (r5 = None -> ds_pending s5 = 0 /\ cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm s2)
                                        /\ (ds_status s5 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s2) INIT_STATE) as [E|E].
      - destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s2 HS2 Hp2 E) as (_ & HSz & Stz & Horz & Aiz & _).
        assert (Pz : PATG (flush_pending (zhdr_st s2))).
        { apply (PATG_CF _ _ (CF_flush_pending (zhdr_st s2))). destruct (PF_zhdr_pre s2) as (t & Et & Pt). rewrite Et.
          apply PATG_busy; [exact (PATG_PF _ _ Pt P2')|].
          pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est. exact E. }
        cbv zeta in Ehead. destruct (negb (ds_pending (flush_pending (zhdr_st s2)) =? 0)) eqn:Ep; inversion Ehead; subst s5 r5.
        + split; [apply P2g_slf; [exact (conj HSz Pz) | lia] | intros HH; discriminate HH].
        + split; [exact (conj HSz Pz)|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending (flush_pending (zhdr_st s2))) 0); [assumption | discriminate Ep]|].
          split; [reflexivity | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; subst s5 r5. split; [exact PP2|]. intros _. split; [exact Hp2|]. split; [reflexivity | intros X; exact X]. }
    clear Ehead. destruct H5 as [PP5 Hr5].
    destruct r5 as [rc|]; [cbn [fst]; exact PP5|]. destruct (Hr5 eq_refl) as (Hp5 & Ai5 & Fin5).
    assert (E6 : (ds_status s5 =? GZIP_STATE) = false).
    { destruct (pg_st _ (proj2 PP5)) as [E|[E|E]]; rewrite E; reflexivity. }
    rewrite E6.
    assert (Hfin5 : ds_status s5 = FINISH_STATE -> cs_avail_in (ds_strm s5) = 0).
    { intros E. rewrite Ai5. pose proof (Fin5 E) as E2. rewrite E2 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s2)) 0); [assumption | discriminate Efa]. }
    destruct (P2g_blocks s5 PP5 Hp5 Hfin5) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks s5 flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [cbn [fst]; exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [cbn [fst]; exact PP7|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap s7) 0) as [Hw|Hw]; [cbn [fst]; exact PP7|].
    destruct PP7 as [HS7 P7].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 s7 flush HS7 Hp7 Hfl Hfin7) Hf Hw) as HT.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    assert (Pt : PATG (flush_pending (trailer_st s7))) by (apply (PATG_CF _ _ (CF_flush_pending (trailer_st s7))); exact (PATG_PF _ _ (PF_trailer s7) P7)).
    assert (St : ds_status (flush_pending (trailer_st s7)) = FINISH_STATE).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st s7))) as (_ & _ & (E1 & _) & _).
      pose proof (PF_fields _ _ (PF_trailer s7)) as (_ & _ & (E2 & _) & _). rewrite E1, E2. exact (Hfin7 Hf). }
    assert (Wt : ds_wrap (flush_pending (trailer_st s7)) = 1).
    { destruct (pg_wrap _ Pt) as [W|[W _]]; [exact W|].
      pose proof (PF_fields _ _ (PF_flush_pending (trailer_st s7))) as (_ & (_ & _ & _ & _ & _ & _ & _ & E1) & _).
      pose proof (PF_fields _ _ (PF_trailer s7)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E2) & _). rewrite E1, E2 in W. lia. }
    revert Pt St Wt. generalize (flush_pending (trailer_st s7)). intros s8 Pt St Wt.
    rewrite Wt. change (0 <? 1) with true. cbv iota. change (Z.opp 1) with (-1). cbn [fst]. intros HT.
    split; [exact HT | exact (PATG_wrapneg s8 Pt St)].
  Qed.
End PathProofG.


Section Api.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

  Lemma api_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma api_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma api_P2g : P2g c0 d0 d0. Proof. split; [split; [exact api_DC0| reflexivity]| exact (PATG_set_strm ds c0 P)]. Qed.

  Theorem defl_pathg_intro : defl_pathg (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    apply (defl_pathg_ok (zc_input zc) flush c0 d0 api_HC0 eq_refl (proj1 (proj1 api_DC0)) HFL).
    - exact HAO. - reflexivity. - exact HIL. - exact HB. - exact HWS. - exact HHS. - exact HLBS. - exact api_P2g.
  Qed.

  Theorem deflate_core_P2g : PATG (fst (deflate_core d0 flush)) /\ RefDeflSafeI4.ST c0 d0 (fst (deflate_core d0 flush)).
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    destruct (patg_core (zc_input zc) flush c0 d0 api_HC0 eq_refl (proj1 (proj1 api_DC0)) HFL HAO eq_refl HIL HB HWS HHS HLBS api_P2g) as [A B].
    split; [exact B| exact A].
  Qed.
End Api.


