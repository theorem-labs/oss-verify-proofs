(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/F_malloc_top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import Malloc_fp F_malloc_enf AllocSlot_iface F_malloc_join F_malloc_small F_malloc_entry.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require MallocFacts_inv2.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_malloc_top () := KReplay.lz_vm "##M@I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-!uJ,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloK!v+?2!sD=8positive!sKI3!t6@1!tt<2le!sB<:mod_divideC4!sJ&9micromega9SatDivModCZ_mod_nonneg!s,&K!vO19Datatypes4list01I!sw5:ZM!s1';!tX%!x/$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_soundK!}J;1!w,=bool00K!sFA1!tZA=!tZ0C!yu<4f!x`5!ts%5False!{?4!sC%3and!#3]>!}G&!sF;3add!sC=mul!#4y9x00C!s@78eq_ind_r!vs=prod00!|4+;setoid_ring<Ring_polynom!yj&0!~zB2C!sp7:!uA%Ring>Zr!s9$_lemma1!sU88!tG$tac@!sP$subst_niterK!tvK7!sPL4!sPL3!zs84True0!u?9!sl0>mk_monpol_list!xV=sub!sC=opp!sC=eq!s`=7quotrem!xYE3Mon!y%G3Pol!#64,!sN>eq!sLE:norm!xZ%!u:=div_mod!{S83no!vs>div!sC<=mod_pos_boun!}7=2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!}q<:comparison!#3y=7!sL%eK!#5m?!#=J/3!#9-C5Psatz06!sOK4!#:K=!y\$1!#A8?!t_L2!#4L;3nat!sEC1!vBN2!taK5!sOK7!tLN!tx7!#AN+3!sD@!u07!#?n28!vG<6option!sl8!#?e1!#FyG!#@UE3!sIE5!uJF!wOE3Op2!z&F!sM$5".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma follow_steq {R} (t1 t2 : Malloc.M R) : steq t1 t2 -> forall ans, follow t1 ans = follow t2 ans.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction 1 as [r | e k1 k2 Hk IH]; intros ans; [reflexivity|].
  cbn. destruct e; try reflexivity; destruct ans; try reflexivity; apply IH.
Qed.

Lemma follow_sbind {R S} (t : Malloc.M R) (f : R -> Malloc.M S) :
  forall ans x y, follow t ans = Some x ->
  (forall ans', follow (f x) ans' = Some y) ->
  follow (sbind t f) ans = Some y.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction t as [r | e k IH]; intros ans x y H Hf.
  - cbn in H. inversion H; subst. rewrite sbind_ret_l. apply Hf.
  - rewrite sbind_vis. cbn in H |- *. destruct e; try discriminate; destruct ans as [|a ans]; try discriminate; eapply IH; eauto.
Qed.

Lemma mrun_enframe_full o st g b idx n ctr :
  m_mem (get_meta_rec st g) = Some b ->
  let stride := get_stride (get_meta_rec st g) in
  let off := fold_off (if rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) =? 0 then Z.land ctr 255
                       else Z.land (rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2)
                                    + 256 * rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) + 1) 255)
                      ((stride - IB - n) / UNIT) in
  mrun o (enframe_full st g idx n ctr (fun st2 p => ret (havoc p n st2, Some p)))
  = SRet (o, (havoc (snd (enframe_at st g idx n off)) n (fst (enframe_at st g idx n off)), Some (snd (enframe_at st g idx n off)))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hmem stride off. unfold mrun, enframe_full, enframe_read_off.
  assert (Hp0 : slot_start' (get_meta_rec st g) idx = (fst b, snd b + (16 + stride * idx))).
  { unfold slot_start'. rewrite Hmem. cbn [default from_option id]. unfold aadd, UNIT. cbn [fst snd]. reflexivity. }
  rewrite Hp0. unfold aadd. cbn [fst snd]. fold stride.
  rewrite (rd8_oracle pans_mem pans_mem_range).
  assert (OFFa : rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = 0 -> fold_off (Z.land ctr 255) ((stride - IB - n) / UNIT) = off).
  { intros E0. subst off. rewrite (proj2 (Z.eqb_eq _ _) E0). reflexivity. }
  assert (OFFb : rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) <> 0 ->
     fold_off (Z.land (rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) + 256 * rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) + 1) 255)
              ((stride - IB - n) / UNIT) = off).
  { intros E0. subst off. rewrite (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
  clearbody off.
  destruct (Z.eqb_spec (rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3)) 0) as [E|NE]; cbn [negb].
  - rewrite (OFFa E). rewrite surj_pair_let. reflexivity.
  - rewrite (rd16_oracle pans_mem pans_mem_range). unfold aadd. cbn [fst snd].
    rewrite (OFFb NE). rewrite surj_pair_let. reflexivity.
Qed.

Lemma strip_eq_proj a b : strip a = strip b ->
  s_ctx a = s_ctx b /\ s_regions a = s_regions b /\ s_next_rid a = s_next_rid b /\ s_metas a = s_metas b
  /\ s_areas a = s_areas b /\ s_groups a = s_groups b /\ s_slots a = s_slots b /\ s_reserved a = s_reserved b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros E.
  pose proof (f_equal s_ctx E) as E1. pose proof (f_equal s_regions E) as E2. pose proof (f_equal s_next_rid E) as E3.
  pose proof (f_equal s_metas E) as E4. pose proof (f_equal s_areas E) as E5. pose proof (f_equal s_groups E) as E6.
  pose proof (f_equal s_slots E) as E7. pose proof (f_equal s_reserved E) as E8.
  cbn in E1, E2, E3, E4, E5, E6, E7, E8. repeat split; assumption.
Qed.

Lemma mrun_fst {R} (t : Malloc.M R) : forall o ans o1 x, follow (mrun o t) ans = Some (o1, x) -> o1 = o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold mrun, prun. induction t as [r | e k IH]; intros o ans o1 x H.
  - cbn in H. inversion H. reflexivity.
  - cbn [eruns] in H. destruct (psel pans_mem o e) as [a|] eqn:P.
    + unfold pupd_mem in H. eapply IH. exact H.
    + cbn in H. destruct e; try discriminate; destruct ans; try discriminate; unfold pupd_mem in H; eapply IH; exact H.
Qed.

Lemma mod16_slot (B s st k off : Z) : B mod 4096 = 0 -> s mod 16 = 0 -> st mod 16 = 0 -> 0 <= k ->
  (B + s + 16 + st * k + 16 * off) mod 16 = 0.
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_top ()) [] "##sKp%1p%2p'2g0000S10Q!s%-g000Np,4CE__O1g001l!s4/3DS11!sM%3^S12f5g004>S13g004\S14Q!s%Cg005AS15O1O1S16O1S17O1S18O1!s$%S19!s1'O1S1:O2g005fS1;O3Q!tL$Q12f5Q13Q18O1S1<O2Q1;O3S1=Q1=g006DS1>Q1;f5!sb$6`f7Q1<g007DS1?f9Q1:O2Q!sI%9!s0'!s;-Q12f!s6%O2pB1000!s+%Q1?f8Q!t>%!sc$8O2S1@!s['<O2S1A!si,:!s9&B!sl5:!sl/!tF$!s^-<!s^&C!s^1g0085S1Dg008US1E!wW$9AS1FQ!s3'aS1GQ10!s3$:?S1H!s3+]S1Ig00;AS1J!s;';lS1Kg00<KS1LQ1Lg00<kS1Mg00=KS1NQ!sQ&Q1KQ!sG$Q!sB%oS1O!xr%>ZS1P!wW$!u#$Qg00?=S1RQ!s<&;O2S1SO4g00?dS1TO7O6S1Ug00@D!t+,MO2S1Vg00@ff0f2g00AXS1Wg00B2S1Xg00BRS1YO2S1Z!xo$Xg00C2f0f2O2Q1YO3dg00C^!tA%f1O3O4S1[i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!yq'<!yb&\g00D=S1]!wD%S1^f0i237__arith!s[$3i246__sat0!s6$4i25!s6%1!s6$5i26!s6%2!s6$6O3g00DZS1_!{0,7Q!{$+g00E5S1`Q1<!yr%a!yI'!s9$7O!tt+2!zG+!t{$b!sN%O2Q1_Q1b!sV&9!yW'Q1a!s_,9!s_,!sD'!sA&g00EUS1cQ!s%'f!z[&<!|V$F2S1df9f8O!w>$d!ta&S1e!sJ&!sz$f!sv+B!s6$!tZ&!xy$f!t?'f!sJ'C!tV-f1f6!zW$FOS1g!#4A&1Q10f=Q1df!y}'hO3i271zpB012!v2$!sS1>Q1hO3!sD%!uR+Q!uM/@f?!u%+df>f=!uH-<!s2%!uE/!t#'@!t#$g00FiS1i!s>$df1!td&j!sN+!tz$fA!sx'Q1df2fAO2S1kO2O3i282st!tm$8Q!~,$GGS1lg00GgS1m!{{&!s-%O2S1nO1Q1FQ1n!v:$HQS1oQ10f2Q!s-%AQ1D!sR%3O3!sO$!~<%I!s'$`S1pf0f1g00JOS1q!tm$q!}t%K9S1r!s7$5O2S1sg00Kc!s6$!uG$tO3Q!sF&4Q15!t[%uO3S1v!si%Q1t!s/'sQ1uO3O3S1wg00LMQ!}`-L!vH%;Q13!sm$!wJ$dg00MZS1xg00N7S1yg00NTS1zg00O1S1{f1O:!uD$l!s%$0g00OR!zE$P:!v9&!u]$Pb!t+$zg00QHS1|!t:7Q1xQ1yQ1zQ1{Q1pf0Q1vO<Q!sSLwO<O4i293lm!#3B$9!#3|$O7i2:7fv_lis!#3L$:i2;8hyp!s8,;!y&+Q1jf@!y'/1f@O2O2S1}O3efAf0O6!yW,A!sR%}O3Q1k!s:$!z/&Q1<f0O2S1~!z/-!{E1FfE!{%&S20f0!{A+BO2S21!{D/!|3%g00R5S2!sk1EfD!sP+~!si+A!|++g00RVS23Q1\O1S24!tY'!sf$2!tx'1!sV$21O2S25!w#'<g00RoS26Q25!sr$O2Q12!s3,!~o'g00SLS27!s@'g00T3S28!#<\'29Q1_!#<#'!u50GfF!u5+!tX$2!~B-C!w>$2!#=7%2;O2Q28Q2!s|%!#63&g00TOS2<Q!sN&Q28!#8l%2S2=Q1_!s7'!tG1HfG!tG13!tG-D!tG%>!tG&?O2Q1>Q2?!s|$!tG-U6S2@Q!sN&Q1\!v{&26!t90IfH!t914!t9-E!t9%A!x[/!t+'\S2BQ!sA+\!y\9JfI!t+15!t+-F!t+%C!v8&C!#9B'26Q!s<'!sy5KfJ!sy16!sy-G!yq+!ua$2fJ!t'&!yq&fK!yV+Q26fK!ws&Q12!s2+!tT,7!s:&Q!y91fL!w@&D!xa&D!s`&!s^'<!sH&Q!xP1fM!s^&!|g$>Q2E!wx0Q2@!sH&!wr/fN!wB3Q2B!s;+!w<,fO!s9$fO!vc-!s:&!sG&P!v5/R!v52S!v50S!v5-S!v56S!v58T!uU&F!v5&F!v54T!v58U!s^&G!v5&G!v54U!v55V!v57V!v55W!v5%W!v5/W!v5/X!v5/Z!#I7$2!#JB':!#AR$2HO1!vH&[!vH':Q26f[!#IX%Q12!s2+!vH/!s:%Q!#3u%:O2S2I!vS0\!s<&J!vS&J!#JQ/Q2<!sH&!si$!t\$2!v[':Q12f]!sf&K!v[&K!v[4!sH%Q2H!v[,^!#Kn%!v[0^!sN212f_!s9$f_!v[/!s:%!sG&`!s3'f5Q1Wg00VBS2Lg00VhS2M!uj'O2Q2IeO1!uo+f0!uG$f0!sE&f=Q1WQ2LQ!sZ&!z;%29eS2N!s]&@Q28!#F,%O2fEQ!s?+!sv$@!sv%@!sF'M!sF2H!sF%H!{>+0!s%@oQ1Eg00WIS2Og00X5S2P!#>}$X^S2Q!s1%YG!s-&h!#@g&2Rg00ZFS2S!s@%ZoS2TQ!s%4g00[NS2UO1O1S2VO1S2WO1S2X!s7%YO1S2ZO2S2[O3Q!tG$Q!tB$Q2RQ!t%$Q2YO2!sB,!s9%XO2S2\!s:1WO2S2]!sj:VO2S2^O3!s?4TQ!tj$2S2_O3!s$,Q2O!t+1TQ2ZO1O2!s<'[!t74\!ts,!tT+^Q!s}/g00[mQ!v|'\YS2`!s1%]BQ10Q13Q19!tZ%a!s^$Q!sF$Q2a!tS'UO2!sn&]kO!#=5%DQ1EO1!#FG%!#R4$^WS2b!sW$!s+,g00_5S2cQ10f4O2f:Q!s2%8O2O4f2!sQ'!s:$6!sF-9O2O4O4f1!ss/!sB&5!sN$!#SG%O4f3!sD07!sl-:!sl%O4Q!#Sh+_SS2d!#S86Q!s=:1I!s=9!#S}7Q1O!vr$!#S]$:O2S2eQ1RQ1SO4Q!#S^$g00`7S2fQ1LO1!sm@g00`YS2g!s1%a<S2hQ16!wq%iQ1Rg00aaS2j!sF%bDS2k!u~$eQ!sZ$Q2h!s%&!#Zc%2lO1!{;%!#NF$!#JL'2mO3!tn'8Q!ti'!vERUQ!uJG!tJ,2h!tP+1S2n!tW%oQ1RQ!uH$Q!uC%1Q!sX-!u612!~s,p!u6Mg00bg!x@VSg00cK!t['5O2S2q!tB&!ugBqg00d2Q1Q!tq'7!w%~!w%$j!s+:iQ2oO3Q1QO3!v}47!~C%!s>32hQ!wb%!#Ql$!wc=!x@&5!#aG%!wm$q!ymN!uHAp!|S0!sram!sr9!x3B!}|18!s$,Q1VQ1[!#]S$!#]G$!#]>$i2<4__x1pB012<i2=4__x2!s4$=i2>4__x!#O=$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x7!s4$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x10!s5$EQ1!#<|?2HQ!#^~&!#Ba%!#Oj':f:O2f!#BQ-1^!sJ&7!#FO'f:O2S2rf4!sM/!#>W&2!#>W$2!#>W'^!#Q9/!#K8$8!#f_$<O2Q1eO2Q2rO2!t,,;O2!t&1!tN$6!#Dg%sQ!s%$!sB%!s+D12<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0f6f=fKfbfefffQf<f5fJf;fBf1fPf_f`O@!#bL&F2H!x{%Fi2G2H5!s2$Gi2H3H1!s?%Hi2I3H1!s@%Ii2J2r!#bZ$Ji2K2q3!s2$Ki2L3H18!s3$Li2M3H17!s3$Mi2N3H16!s3$N!sk'O3H14!s3$Oi2P2r!zI%Pi2Q2q!t+%Qi2R3H1!t,%Ri2S3H1!s@%Si2T3H1!sY%T!tr'U2H9!s2$Ui2V2r!u2%Vi2W2q!sP%Wi2X2H!tp%Xi2Y2H!to%Yi2Z2H!tn%Z!s+$Gi2[2H!tm%[i2\1r!s1$\i2]2q!t#%]i2^2H!tk%^i2_2H!tj%_i2`2H!t?%`!s+$Fi2a1H!s1$aQ1dfCfBO2f1O6i2b1w!s>$bi2c1E!s1$ci2d2Hq!{r$di2e1!s1%ef1f0O2i2f1xn20010!s#$12112f000i2g1d!sg$gi2h2_H!s\$hi2i1D!s1$i!sg%!sb1!s/%i2j1i!sb$ji2k2HK!sW$ki2l2HT!s2$li2m2HS!s2$mi2n2HB!s2$ni2o<CEIL_RANGE__!sl$oi2p3off!sI$pi2q1k!s1$!u@%8i2r1s!s1$ri2s1!sp%so").
Qed.

Section TOPLEVEL.
End TOPLEVEL.
End WithCeiling0.
