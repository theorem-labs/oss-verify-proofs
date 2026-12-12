(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KInv MI_Tree MI_Inv. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Kit MI_Arith. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_List MI_Geom MI_Ext. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Shadow. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_Read MI_Pres1 MI_Pres2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WFree () := KReplay.lz_vm "#$\dI47Corelib4Init5Logic3and00I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4Spec6MI_Inv5inv_R!t7~!t70A!t7~!t70M!t7~!t70L!t7~!t70G!t7~!t70S!t7~!t7'6!t7$H00!{a82ex00C9!tRr!tM%!s>$4aptr!tI,7Numbers7BinNums1Z00I!tM~4area00I;!w+{8MI_WFree5BLOCK9blk_facts00C!xI~!xI$9is_blocksK!xJ19Datatypes4prod01I!sFA!xp~oc4c!xp0!z;0q!zU4!ti,6option00C35stdpp4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!zB>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!yj~!yj%5bslot!x~~c7s_slot!zr=!xg'1C56Stdlib6ZArith6BinInt1Z2leK!#3Y>1!vE~!vE%4boff!tR@2!sD=8positive01!sKG3!xc~!xc+ize!w5<3add!sC=mul!#3E~4UNIT!tL=sub!tL~c:get_stride!wL~!wL%2MR!uA~c2IB!u9~!u9%8is_valid!t8~!t8%:live_group!xn~c:m_last_idx!t5~c;slot_start'!~L~!~L&hosts!#BT~4ghdr!#?<~oc8s!xk%sK!u>~!u>%!#9D~!#9D$5ig_ok!#J%~!}T%!vP$_ok!#Er~7MI_Geom9!y|$_mem!#8l~4optr!t/~c5m!u9$!#F=66eq_indC!#@V:3fst!yQ~!yQ%6sstart!x>~!x>&>!#4Q,_eq!#LK~!#LK$g_present!wC83not!#4q~4meta!#4q~oc7s_meta!#G/D2K!#MT:!#4I~!#4I$8ia!tt%!v$~c7s_areas!#Ig=!#KY~c6NSLOTS!#86~!#86$mslot!wz~!wz,!vn$!|/~c6reg!#TM$!t3~9s_!t5%s!vS~!vS%;i!}E%kin!#L[<6modulo!#8A<snd!#;5~4PGSZ!yV~!yV&frontie!#<G~c7a_check!#DS~8c_secre!#3C~c5s_ct!#J<~c8a_nslot!#7&~c6a_next!#9a9x!#9a~!#9a%7is_p!#@Z~!#Z['one5!#dA<bool!#f<~!#f<%4tbi!#_O~c7m_availK!u`A1!tR~c7m_freedC4!#6P%5Lists4List2In!#6G+!s>%7ListDef3ma!#cq~!#cq$3blk!#Hn~!#Hn$x_pe!#JC3!|e%8!#J_$_r!v<76in_mapK!#nx~!#nx9!#dm~!#dm%g_li!ul+9micromega9SatDivModCZ_mod_nonneg!s,&!{/=list01I!sw5:ZM!s1';!#=b$!uE$!#n5=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr02!stD3Op2!tg8!sp21K!vbA1!wI<8B!u#&C!z:@CZ!sT$Checker_sound!sXA=!sX0C!z-<4find!}f~!}f+ai!#[z~!#[z%!#k0$_g!#k3~!#k3$7g_align!#z78or00!#;}A2!#7y79False!#[]5!sE%7and_!}j5!sC%5!sb$00!#\[8or_ind!#B}73and01!#9Y;trans!#]X;sym!t\84True!u|4!sB/!#8u~!#8u'sc!#k>~;m_sizeclass!#w1F2!#I]~8m_maplen!#H8~!#H8%n_lis!#ET~c:size_!vx2!|r2!#]U~!#]U%g!#wd%!#8zH5!#D>~!#D>$cnt_of!#zo<pow!sC=eqb!#Vz;4and!sD>negb!wO<2!#X@<eqb_eq!sF<7eqb_n!#g6~!#g6%5g_top!#]h~5rkin!$4{~loc6r_kindK!u=~!u=&3!#66~;round_up_pg!#YR~5r_!#5f~!#5f&4ge!#A{~!#A{%8g!#8-~!#8-0sh_!#R<~!#R<&8ish_hdr!#ME@3!sD@!#I`E3!~U~c7cellval!#i@~oc9cell_rea!#gF~!$3u%hadowK!vQ~!vQ+1!#J2~I_Read:known_byte!#o5~6!vT%!$-3~oc8s!wc&!#_Y~7r_cell!#Ih85proj!$AO,N!#=d'Nat1N2le!#;D~6s_ti!#la~oc5r_hav!#=Y~6!t0$!#b}~!#b}$9ish!vM$s".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma guard_true {R} tag (c : bool) (k bail : M R) : c = true -> guard tag c k bail = k.
Proof. intros ->. reflexivity. Qed.

Lemma size_class_28 sc : 28 <= sc < 48 -> 292 <= size_class sc.
Proof.
  intros H. unfold size_class.
  assert (E : exists n, Z.to_nat sc = (28 + n)%nat /\ (n < 20)%nat) by (exists (Z.to_nat sc - 28)%nat; lia).
  destruct E as (n & -> & Hn).
  do 20 (destruct n as [|n]; [cbn; lia|]). lia.
Qed.

(* [comment removed for export] *)
Lemma guard16_arith S stride i off n q last :
  1 <= S -> 16 * q = stride * i + 16 * off -> 16 * off + n <= stride - 4 -> 0 <= n -> 0 <= off <= 255 -> 0 <= i <= last ->
  (stride = 16 * S \/ last = 0) -> (stride <= 16 * S \/ 292 <= S) ->
  S * i <= q < S * (i + 1).
Proof.
  intros HS Hq Hfit Hn Hoff Hi A B.
  destruct A as [E|L0].
  - subst stride. assert (q = S * i + off) by lia. subst q. nia.
  - assert (i = 0) by lia. subst i. assert (q = off) by lia. subst q. lia.
Qed.

Lemma guard17_arith stride i off n q last maplen :
  16 <= stride -> 16 * q = stride * i + 16 * off -> 16 * off + n <= stride - 4 -> 0 <= n -> 0 <= off -> 0 <= i <= last ->
  16 + stride * (last + 1) <= maplen * 4096 ->
  q <= maplen * 4096 / 16 - 1.
Proof.
  intros. replace (maplen * 4096 / 16) with (maplen * 256) by (rewrite <- (Z.div_mul (maplen * 256) 16) by lia; f_equal; lia).
  assert (stride * i + stride <= stride * (last + 1)) by nia. lia.
Qed.

(* [comment removed for export] *)
Section BLOCK.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL X st L BL LS.
Variables (c : cptr) (off n : Z).
Hypothesis Hk : In ((c, off), n) BL.

Local Notation R := (MR st).

Record blk_facts (m bm : aptr) (i ai : Z) (a : aptr) (ar : area) (ka : Z) : Prop := mkBF {
  bf_slot : s_slots st !! c = Some (m, i);
  bf_hosts : s_groups st !! bm = Some (mkGhdr (Some m) ai);
  bf_mem : m_mem (R m) = Some bm;
  bf_c : c = (fst bm, sstart (R m) i);
  bf_i : 0 <= i <= m_last_idx (R m);
  bf_li : m_last_idx (R m) <= 31;
  bf_ai : 0 <= ai <= m_last_idx (R m);
  bf_off : 0 <= off <= 255;
  bf_n : 0 <= n;
  bf_fit : UNIT * off + n <= get_stride (R m) - IB;
  bf_stride : UNIT <= get_stride (R m) /\ get_stride (R m) mod UNIT = 0;
  bf_b16 : 0 <= snd bm /\ snd bm mod UNIT = 0;
  bf_notA : tbit (m_avail (R m)) i = false;
  bf_notF : tbit (m_freed (R m)) i = false;
  bf_notH : s_groups st !! c = None;
  bf_sc : (0 <= m_sizeclass (R m) < 48 /\ (get_stride (R m) <= UNIT * size_class (m_sizeclass (R m)) \/ 28 <= m_sizeclass (R m))
            /\ (get_stride (R m) = UNIT * size_class (m_sizeclass (R m)) \/ (m_last_idx (R m) = 0 /\ m_maplen (R m) <> 0)))
          \/ m_sizeclass (R m) = 63;
  bf_top : m_maplen (R m) <> 0 -> snd bm = 0 /\ gend (R m) <= m_maplen (R m) * 4096;
  bf_maplen : 0 <= m_maplen (R m);
  bf_area : s_areas st !! a = Some ar /\ a_check ar = c_secret (s_ctx st) /\ snd a mod PGSZ = 0 /\ 0 <= ka < NSLOTS /\ m = mslot a ka;
  bf_shadow : blk_shadow_ok st ((c, off), n) m i;
  bf_hdr0 : known st (fst bm, sstart (R m) (i + 1) - IB) 0;
  bf_bytes : forall q v, cell_read (get_shadow st (fst q)) (snd q) = Known v -> 0 <= v < 256
}.

Lemma block_facts : exists m bm i ai a ar ka, blk_facts m bm i ai a ar ka.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WFree ()) [] "#'rzp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,3INVg0000S10g000Kp,1Xp,2stp,1LO3S11Q!s@$24S12!s?$O!s8&3]!sR-2LSO3S13!sA%5F!s=-2S14!s=%6o!sX55!sA%8X!sA/B!tH$6g00:A!s:-2S17O2S18O2S19O2S1:O2S1;O2S1<O2Q10Q11Q1<g00;kS1=g00<ES1>Q1>Q1=Q!s/'g00=fS1?Q1?!s=$!s/+!sF,>DS1@Q1@!sF+g00?gS1Af6f5f4f3f2f1f0O7i202kapB0120O2i212ar!s4$1O2i221!sA%2O2i232ai!s4$3O2i241!s3%4O2i252bm!s4$5O2i261!s3%6S1BO2S1Cf!uN&!uW$!wK,;Q!sA%!s800Q13Q1:!sA&!s1%0Q14Q19!s:&!s1%0Q15Q18!s:&!s1%0Q16Q17!s:&6Q17g00A\!w`1f1g00CGS1Dg00CgS1Eg00DGS1FQ1?O2!vM$DQ!s4$p,1cp,3offO4p,1nO4S1Gp,2HkO6!w7/!wI'0g00EhS1Hg00FBS1IQ1E!sH$?O2S1JO1S1Kg00FdS1L!t0$Jg00G8S1MQ1>g00GLg00GjS1Ng00HHS1O!x$%HaS1PO4S1Qg00I:Q1NQ1Og00I[S1R!tH$Pg00J9S1SO6S1TQ1JO4g00JWS1U!tO$QQ!s<,K0S1VQ1GO1g00LW!wC&O6S1Wg00N;S1XQ1J!u{$>Q1?!y>$4O2O3!w#$0g00N]S1Yg00O9S1Zg00OW!su$S1[O2Q1YQ1[g00Q=S1\g00Q[S1]Q!s%4g00R@S1^O1O1S1_!s,%`O1S1aO1!s4%bO2O2S1c!tF$YQ!t9$Re!t9&dO2S1eQ!tV$TLS1fg00TiS1gg00UFS1hQ!t\%!sN$ig00VgS1jg00WDS1kg00XkS1l!us$f1O2!v'$ZOS1mO2!s$'!{F'S1n!{6'oO2!xg'o!y}&>Q1n!xr/Q1HQ1KQ1WQ!vf22!vf0!uL%e!uO$iQ1jQ1kQ!t^'2O2O1Q!tY5!t@&!t4@4!t4L4!t44!s~?5f1!s~J5!s~2!u+&!s~:7f3!s~J8!s~4!sWB9!sW0!tU&!sW?<!sW2!sO<=!sO-!s~&!sO9@!sO-g00[n!#4:1Fp,1cfAf=f9O8!|k%]XS1p!sd%A!tS&!{e&f=!|m$f=g00_DS1q!t5+AO2S1rO1!t^%HQ1>p,1cg00`kS1sQ1r!u$$3!uL+!t-&B!t-2>!t-%>Q!t%-BO2S1t!t%3Q1sQ1tf>!s|%!uy&!s|&D!|2,>g00bSS1u!s@%0fFO3i271b!{6$7!tK0!t[$YfB!tK/FO2S1v!tK8vfB!tK+pB1000!}C&!t:+H!#4`&!t/&E!t/%E!t//IO2S1w!t/8wfE!t/'!sk-F!sk%F!sk/JO2S1x!sk8xfF!{B%!v?$!sk'H!sk%H!sk/LO2!sh8!sE&MO2fIO2O3f5!uY+6fNO3!#4%,HQ1Ig00d:S1yO1Q1L!v-$yQ1M!#8R,yO4S1zQ!#8f/!s:${f8g00e]S1|!t,$O1O6!}c$yg00gBS1}!s4$>fPO2f0!|1$3!#>M$!#4E+HQ1IQ!tK2zQ1{f:Q!s|4Q!sw+R!sw,g00he!#BC0f\fSf;f1f0O8g00jL!sE2!sC$O6g00l8!sA2ef<fTf;O7Q1Hg00mdS1~g00oE!vu+T!}V%!tU$<!tO%10gS2!ya%!wE,UO2S21fQO2!s?$!wh'f0!uz&2f7Q1DQ1NQ1?g011CS22!s4%f=!s{$1`S23Q!si%O4S24g013HS25!u%2ffUf=fQf<O8O6!xy-24!sm$59!sV2Vf>f4f2O7g016dS26!xu'17=S27!wP+27!xu027O4S28!xu0!s:%9fVg018`S2:!ww+g01:DS2;Q27O1O3!s{/28Q29fWQ!sT-Q1I!sO$g01:fS2<!s6'f0!{C&!s5%!sj3X!sj/f0O3!sO%!sX>Z!sX4!uu'!t>%1Q!u%0Ci282PrpB1128i292Em!s2$9f1!t6A[!uT1XQ27!zn$!t>2!s@&1O2!tF/g01;@!y[%rf]f2f1O5!#Dj0!#Hv/Q10!|U'@!|U,@!}z1@O4S2=!}z1!s:$>f2g01<jS2?!||1@f1O2S2@O3S2A!#5#/0O2S2Bg01>NS2Cf0g01>jS2DO2O2S2E!zA%f`g01@MS2Ff!}a$S2G!#9D$i2:1k!{h$:!#@3%1!s-&2!#8T,!u]9!tW%!t1+aQ!s{'!sv9!#BM+!ssFc!ss<!w9M2=Q2>f3Q!vj/2@!#9K$!t7+dQ2Ff3!x}%!t=5!u&&!t:K5!t:AfQ2Ff5!t:5!t+J6Q!y+52!#BX&!t3+gQ2Ff6!t33!#EP2!t098!t064!t04iQ2Ff8!t0,!szA9!sz65!sz'!{++!}'$Cf1Q!zw%!t8&jQ2Ff9f1!#@4/!t8<;!t867!t844!t8%4!t81mQ2Ff<!uc%!#>p15!sW%5!sW1nQ2Ff=!u@'!#>\/7!sW%7!sW1qQ2Ff@f8!#:C%B4!#8S$+01HfA!sp$5!si$=g01C^S2HQ2H!vx,2H!uf&N!s=$M!#PQ$Q1RQ2HO4S2IQ1U!s:3JQ!#:b'BO3S2Kg01ECS2L!#5b0H!~o%M!vF$g01FiS2Nf0O1!tL'?g01HVS2Og01I6S2P!s{/Qg01ISS2RO2Q1Z!w2&YQ2RQ2QO!#P[$fQ2QQ2RO2g01K4S2S!tN$Q2Kf0!yW%!s$%i2;1!#Wa$;!yj,?g01L^S2Tf=O1g01NBg01Og!u8'1S2U!tB&!sS&QIS2Vf=O!y`$3!y6$HQ1~g01RnS2Wf>O!#>m&!ul$X!#8S-!yk71!~11;!sK$O3O1S2Y!#F5$i2<2a'pB112<O!#K?+=Q!x1@2IQ!wg/CO3S2ZQ!wb/!wX&Q!wS2Q2OQ!wI+!s]$[Q!wD7[!wD,!sG&!w?+Z!w?1!w:4Q2T!vF$!vz0Q2V!s;%!vu/Q2Wf?O1Q!vf%!v/&!v%,!|#&!v%QEO3S2\!v%T!s]$]!v%8]!v%,]!v%2\!v%;!u&QFO3S2^!u&T!s]$_!u&8_!u&,_!u&2^!u&7!x'0B!x'7B!x'7C!x'@!#NV'!v#LHO3S2`!v#T!s]$a!v#8a!v#,a!v#2`!v#1!tqJIO3S2bQ!#5]41O2S2c!t{+1!t{;!sg$d!t{8d!t{,d!t{2bf1!t{,!wt0F!wt7F!wt7G!wtI!u{FKO3!ux63O2S2e!ux+4!ux;LO3S2f!ux8f!ux,f!ux22!sd,f4!v&12Nf5!t;;MO3S2g!t;8g!t;,g!t;:MO3f5!t;'!w=0J!w=7J!w=7K!|3JNf7!u;;PO3S2h!u;8h!u;,h!u;:PO3f8!u;6!t/-QO3S2i!t/8i!t/,i!t/:QO3f9!#CT0!vB$N!vB7N!vB7O!zYM!u/1SO3!u+8!sF'TO3S2j!u9,j!u9:TO3f<!u9-!sl1UO3S2k!sl,k!sl:UO3f=!#D1'!u}'R!u}7R!u}7S!u}J!tl1W!t@%!ti%!s;'X!v7'!ts4XO3f@!ts4U!ts7U!ts7V!ts?!sx-V!sx7V!sx7W!sx;!#I&+!sx$X!sx7Y!sx7Z!sx=!sa-Z!sa7[!sa9!tY0Vf\!sa7^!sa9g01TQS2l!sR$Bp+01TQ!s4&!#sE-!#wq5!#Qa3Ap+01Z!#wj0pB!#wd$!#T-2!s-$3!s-&4!s-&5f{!tJ$!tARYp+01A!tDUp+01P!t?1!t6@Xp+01@!vA$!t9Kfq!vk1!s}7Wf~p+01Sft!szAfb!sr$!si7Vf}p+01Rfsfd!si7f^!u]-!sX$Uf|p+01Qfrfcf_!sX,fZg01Tk!#ly0!w'$f{!up%q!vU$fpfvO:!#be,!sC$O2!sC$O2Q1>g01VTS2mQ1Hg01X:S2ng01XZS2og01Z@S2p!sb/UO2S2qO1!td$O2g01[dS2rO3S2sQ1HQ2nQ!s_$\DS2tQ!sP-Q!sK%ug01]hS2vQ1>f0g01^?g01^[S2wQ1FQ1V!$$u$4S2xO3S2y!#M1,!#g:50!#g:/2;!sK$!#M1$z!s]'>O1g01`@S2{p,1X!|m&S2|O5i2=1spB212=Q!#f-'2q!u$'1>Q!v6$!uK%Q!v#1VO2S2}!uU%R!uU+~!sU-tQ!sF430Q2yQ2zQ2|O5!yE&0!#ft'!#6]+|O3Q23!tY,O4S31Q!#fh2p+01f!y<0{O8O6Q2mQ2sQ2uQ!w+$Q31Q2x!#Ps/!vh5Q31!vi;!vf-Q!va+1X!t$%O2O3O5g01ah!su$!u@4}!u@&!{_%O2O4!vuAWO2S32!vU%S!vU&!vr0!sC4!vo5p,1cfo!v#&~Q30!v#%!#i{$xO3S3!v'A!#pG$!yo:34!v/=p,1cO2O3S35!v3$bFQ!{=0Q!$+%+2vQ1F!t`+g01bap!#4j1ufffbf^p!}~$tfrfqfzg01dV!xt5!s]%fufsO!#uh$YQ1Z!#ry,!sJ$O2S36O1S37!#>$$37Q1\Q1`O1S38O2!~'$f<S39!#>?+gO3S3:!#AS%!sz$3:!s1+2RO2S3;!s4'!#B/,i!#>v%O2!#:a'000p-0!#Xo$fmS3<g01gMS3!#YJ$h9S3>Q!s3'YS3?Q1?f1O2S3@g01i7S3AQ1?!sE$iUS3Bg01j9S3C!s;'jdS3Dg01kCS3EQ3Eg01kcS3Fg01lCS3GQ!sQ&Q3DQ!sG$Q!sB%g!s?7f3O6S3Hg01mKS3I!sb:moS3J!uG%nZS3KQ1?Q1^O2S3Lg01o=S3Mg01odS3!{x$!w%$4g020GS3OO7S3PO7Q2;Q3EO1Q3PO8g020!t^-FO2S3Qg021If0f2Q2<!{k$rO2S3R!{y%g022;f0f2!{r&dg022g!tW$Zf1O3O4S3Si2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!|[$Ai2B4__p!s4%B!x0%Q10f1Q1Yf0!uK%2Q1Yf1!s2$!#@@,A!s+$Bf!zK9[O2S3TO1S3UO2Q3Uf2O3i2C7__arith!tY$Ci2D6__sat0!s6$Di2E1H!s1$Eg023F!{nAp+01Lp+01Hp+01Gg024l!sX5a!}#+Xf~O7g026X!|nB!#4b$36!#46$TO2!w^$<Q2nf0O2S3V!#52:YO2S3W!s]%UO2!#su$n!sT03T!sE%WO2S3X!#tq$0g028AS3Y!sP%f1!#9B%ZQ!s9'!#5q%!t9-\O2S3[!sr%X!#9t'\Q3YQ33!s+$4Q35O2S3]O2S3^!#Rd'6Q10Q3ZQ3\!#zu$!s9/3O2O1S3_!s<14!s<%`!s<15!s<%a!s<-\!sh&!s914!s955!s923!t3+b!s<1!t3&c!s9'4!s9+dO2S3eO2S3fO2!s$1!vd&2g028[S3gO3S3hi2F1P!zp$Fi2G1E!s1$Gf1!x9;ZO2S3i!v~%VO2S3j!#:H%0!w[-r!w=&k!wo3!xT0l!sL&mQ3^O2S3n!wP0kQ3m!v,2k!wP+o!s<1!vC&p!s<1!v0&q!s<-m!wP5m!wP5m!wP'!vb'S3r!ve,g029;S3!#C{'rQ!vi%tg029ZS3u!~V%!$@J%2S3vQ1Y!s4%Q1bO2S3wg02:7S3xQ3vQ3wQ!sY+!v~'yQ!#JR$!#3C2!vE$zO1S3{O2S3|Q3xQ!sS+[!sS2_O2S3}O1S3~O2S40!t5+!td$41Q2CffQ2DO2S42Q3xQ!s9%g!s9&3Q3u!|>$k!||>bO2S44!xB%^!||'45!x?$O2S46!wX04!{F+!x/%!ww%!wg/45!wg445!wg445!wg3!{I+3xQ!tC2!u0:cO2S47!u0%_!u0+8!toD8!to58!to58!to=u!tiDdO2S49!ti%`!ti+:!{4$4;!tl@:!tl5:!tl5:!{F44<!v^-!t1@!u&:eO2S4=!u&%a!u&+>!t]5>!t]5>!t]5?!vL,!tWR!{B$@!tW%b!tW+A!tW5A!tW5A!tW5B!v4'!tURgO2S4C!tU%c!tU+D!tU5D!tU5D!tU5E!v++!tOKhO2S4F!tO%d!tO+G!tO5G!tO5G!tO5H!u|&!tMKiO2S4I!tM%e!tM+J!tM5J!tM5J!tM5K!ut&!tGEjO2S4L!tG%f!tG+M!tG5M!tG5M!tG5N!ul$!tEEkO2S4O!tE%g!tE+P!tE5P!tE5P!tE5Q!#3-+!t?:lO2S4R!t?%h!t?+S!#;h&4T!t/-S!tB5S!tB1S4U!~Y$T!u_DmO2S4V!tF%i!tF+W!t05W!t03X!uJDnO2S4Y!t&%j!t&+!#BH'4[!t,-Z!t,/S4\!u5$[!u5DoO2S4]!t1%k!t1+^!ss1_!txC20O!#T;%l!sj+`!#?W&4aQ3f!t]$!s/%uQ3bQ3e!y_$!s/%uQ3cQ3d!s8$cQ3dg02:TS4b!#<Z?26O2S4c!tE$2!#Lf&!#Ap$4!sq%k!#9J<28O2S4e!sc%4!u&+ffDg02;0S4g!sb>9O2S4h!sb%5!sb+i!$WB%1i2H3H1!#`,$Hi2I2H!#W6$IQ3kQ4fQ3x!#M3$S4j!#kJ&f1O1Q4j!#CX$fDQ!tM%33!sy%S4kO!#N6$H!so,33!so-l!s/'mf0f3O1Q4lf0fSO1!u~'4fE!s{'4!s{'n!s{'S4oi2J2H6!s5$J!sL%!t+-p!s/'qf0f6O1Q4p!#D~$!s{,5!s{'r!s{,s!su-5!su-t!s/'uf0f8O1Q4t!w0;@O2S4v!w0%<!w0+wQ33!tI%!s]:BO2S4x!s]%>!s]+y!vo-z!vo0JQ4wQ!vc,{!s~;AO2S4|!s~%=!s~+}Q34!wz%!s]:CO2S4~!s]%?!s]'50!wQ,51!t]'i2K3H10!s3$KQ4}Q!wC+52Q4yQ35fC!t8>D!}=&2@!t5+3!wc,54!t5,L3H1!s3%LQ4yQ!w[+55!#M|$fB!xI$3!ts-6!xI+57i2M3H1!#h{$MQ33!tv-8f0f\!y;&!tK$!sp+!tV+9!sp,:!si-!tR+;f0f^!y/%34!uj+!s1%!si&<O1S5=!sl'>!sl'4!sl-?Q3sQ3xf<O2S5@pB212Mi2N3H14!s3$N!s9'O3H13!s3$O!s9%!s+$L!s+$K!s+$Ji2P2H9!s2$P!s8'Q2H8!s2$Q!s8%!s+$I!s2/i2R2H7!s2$R!s8'S3H1!~n%SQ4dQ4b!x:;7O2S5A!x=%3!x=+BQ3^Q3xQ5BQ3kQ4i!}9+!sl::O2S5!#BV$26!sl+D!#4Z&!{k-S!sw%!}_,5E!s/%Q3RQ3k!sX$1!uB%S5FQ5EQ5D!sS-G!#4$%!#3w%3fGQ!#4e+S5!t2%RQ4m!su4JS5IQ4l!#4b$W!#4b-IQ!#4S,5J!s/$JS5KQ4q!sl4QS5LQ4p!#4J+JQ!#4;,5M!sc'NQ4u!sc4PS5OQ4t!#48=F!|h'B!vc+PQ33fK!}D>H!sZ'D!sZ+Q!#42'!#4/0S5RQ5P!#42+5Sf0f?!#7o&`!v3%!t5:I!t5'E!t5+TQ34fL!ti>K!sZ'G!sZ+U!~I+!ti0KS5VQ5T!~?-Wf0fB!~?%5UQ35!t7@M!t7'I!#=8'5!t47Q5U!}q+f0fD!~\&3!u?%!#4&+!sT'8f0ff!#3l-LQ!#3]+!sK';f0fh!#3N-MQ5<!sK3!#3,&FO2S5X!~S-N!s2-O!s2-M!s2-!#3'/!s21012P!yw,!s<-Q!zr,!s^-R!xw%!{|,!s<'212S!sB$R!}7,!s<-IQ3^Q4b!u|$]!|I$3Q3kQ5DfF!~xA;O2S5!#E3$27!xt+Z!wc6I!sw$G!~l&5FQ5GQ5Z!~Z-[!sG$!sS'4mQ!~/5!}k%!}Y+!}=%!}'+5RQ5S!tw;G!yY'C!tt+\Q34fJQ4gQ!{Q%!yg8\!zr+Q5QQ35fI!zf>J!t3'F!t3+]!zi9LQ5Q!zi+!z`&H!z`-S5^!s/$MS5_!zf%b!zf/H!zf3MS5`!zi%d!zi/I!zi3M!zi,>O2S5a!xs$!zK%N!s2-!#:b;!sl$!zQOI!sB$!zQ3!s<%!zK3!s<%SQ3]!zK$4!#Cy$!s/$kQ5ZfG!zKA<O2S5b!wH%8!wH+c!#:E6S5d!sz$[!z<'e!zQ$[Q5c!zQ-f!#9|%HQ!#Gc1SS5g!za2X!#9j-J!#9j,!uv%S5h!zz/f0f:!sW,5fL!#9^,!vk%!{A1QQ33fM!zj$]!#8L3S5!%$G$Q!yk$!#8L'jQ5VQ5W!sX$5!#9Z?L!zv'H!#6^?LS5kQ5]!#AT,l!zy&J!#6[2MS5m!zv%!zN$pf0fC!uf&!t'$K!{#-S5!$z'$O!{#%g!{#/L!{#-S5o!sN'?f0fG!sN&!{3$AO2i2T3H16!y_$T!{'-N!s2-!{CAQ!t,$!{C3!{3+!{I<!#6B$!{I3!#6nA5Q5dQ!z5,fQ!yh;!yO1!yF&K!yF3J!yF/f0f=!sc&QQ!y3&PQ!y#,kQ5lQ!wg1!w^&J!#3_3!w[%f!w3$f0fE!x4&4Q!wT&N!#3X+@O2!uZ$!#3O-!#3[F!#3K-!#3aN!w>Vf0O!#QW$S!s0+!s:/C!s0&T!uQ%f0!$+4%!sd%O!s6+N!v:%!s6+O!s+$L!s6+!#DW$K!s6+L!s+$P!s6+K!s+$Q!s6+P!s+$J!s6+!zH%R!s6+!u|%If6O5i2U2H4!s6$Ui2V2H!$qe$Vf^O5i2W2H!#Mf$Wi2X2H!x8%Xp+01AO5i2Y2H!#O}$Y!s+$Ep+01PO5!$8?%F!s+$G!#3+%3jQ3g!#t213g!#6S%pQ!#s_05p!#s_35p!#^u&5q!s<1!#\g$5r!s<1!#[-$5sQ!#ru-!$$5%3gO2S5t!tt/n0112701020101f0f3!z<&G!s+$!#|F$t!#|F2!#|</tQ!#|,;3l!#{s%!#\%0pQ!#{L35!#r-$ZQ!#{<25uQ3Z!v12u!#cA35u!#`s35u!#^w&10Q!#{e$!#{U$3aQ!#yv53h!#y_$!#yZ5tQ!#yK-5v!#8&$!x?0X!u<&w!#tD&^O2S5x!u?0wQ3k!tq2w!xJ+y!s<1!xJ&z!s<1!xJ&{Q!#oj43fO2S5|O2S5}O2S5~!uQ/sQ3tQ3u!#wx&!#x%,3yQ!#wP'!#w+$41Q!#vp'!#vf'!x%/!#vQ360Q5xO2S6!uP-60!uc460!w|460!w|460!w|'!u9,Q3xQ!t'/!t\0!#u}262!tH52!tH52!tH52!tH7u!tB7!#uV263!tB&S64!sw-3!xL'65!s<1!xL%66!s<1!xL%67!tN+!un$4!un:!#t~26!#xK&S69!s~-!#xN&S6:!s<1!t<&;!t<-!ub8!#t]26<!t6+=!sx-<!t6+>!s<1!t6&?!t6&!uJ$=!uJ:!#tB26@!s|+A!s|-@!s|+B!s|+!u28!#si26C!sv+D!sv-C!sv+E!sv$!tr$D!tr:!#s>26F!sd+G!sd&!tZ8!#rU26H!s^+IQ5~!tB$!s/%uQ3oQ5}!}L$!s/%uQ3pQ5!}^%!s/%u!~R%!s8$q!#l8I!#]v0pQ!#kv2S6JQ5x!tW$J!sO0!#^836KQ3k!#e=2pQ!#kN36L!#Zy&!#Q{2!sh$!#JA+6M!#Vl'1O1Q6M!#[\3I!u=$x!tf1!#S826NQ33!#Sr$!sN/!#Hq,=O2S6!#ua$29!s]+P!#h\+6Q!tx0RS6RQ6N!#J,+6Sf0f5!#[S&U!#[S2!t;0>O2S6!$2s$2:!t;+UQ34!#NA$!vZ0!#jx26V!#fm+6W!#E{16U!#[J+6X!#l%&pQ6VQ35!t'6!#kF1!#K^8JQ6V!#[>-:!#J8%!#VM'J!#ah6KS6Y!#H:']!#NK'!#aX%!#aU7LS6Z!#HU+!#aE%K!#aB6MS6[!#Nz%!#M8$K!#\m9e!#HL'!#Lt%K!#Lt2!#H6%KQ5?Q!#\ID!#Em%!tT&!s<-L!u<,!s^-!uc&!v3,!s<'!#HO-!#\S4!s2/!#Gi%!{T&!sH-!#T|&5xQ!#w+%^!w&&!xQ0!#v>26\Q3k!#qP2pQ!#hN36]!}Z9SQ6\Q!}N'Q6L!#uc'!|s%!sW5RQ6L!|6+Q6]Q34!#p-2pQ!#VV36^!#[z8JQ6]!#[z+6NQ!#n{&6P!z|9Q!}]$!#[Q'kQ33fA!#Vo2PQ4m!}v/V!#Vl-B!#Vl2KQ4q!|j,!#P@$B!#P@2KQ4u!|;-3Q5!#yd$!zW&!#q4+!#pm%!zW&!#pa+!#p?%!#d+,9!#HQ%!#d%XP!s24!z45!#c5<!#7Y$F!xW'!#7d9L!y0-]!#xP'6^!y0<]!y0-NQ!#wJ&6P!xk<N!xk-^Q!#s}&6U!xk<^!xk3B!xk7Q!#4[,!#\Y/D!xk7Q!#4V-!#|2%KQ4uQ!#4D1F!#4D9`!#Uj-F!#j39b!#ZG-G!#j3=;!y,E!#4eQ!#S6$!#4e2!yK;!#b5<!#3J$G!xr'!#3U7S6_Q6]!yN+S6`Q6RQ6S!sX$!$%I%6!#o^+S6a!y%1S6b!xS$!#;='c!~i&D!#>,=?O2S6d!#3y$;!#3y'e!y[+S6f!y^1S6!zT$!#`%'6h!yd&C!yd4S6i!yg2Y!yg+4!#9c%S6j!y]/f0f;!#c5-G!#3S2L!ys3!#i6%L!#i3-f0fA!#a;-I!yo3!#a8%e!yo/J!#a8-6k!sN'?!#\z%4tQ!#i;%!#a&:L!s21!z$6!yp+!z-j!#`r,6_Q!yF,bQ6cQ6gQ6hQ!wI;!w=1!w4&F!#7a6!w4+f0f>!#`{%!#mA0!#m$0!#eX,4Q!vf&!#`J,=!#`JM!}f~!}f$!#`:~!#`:~!#`:3!s0$U!s+$Vf^!s6&W!s+$!#_z&!s3$!#_tE5v!#_t-!#ZM$5p!#\c4wQ5pO!#Uu%!#Z:$!#Z&$!#Yr$!#_p$!#_`$5s!#\<6!#_KQ1!%k|$!$hx9S6l!$iJ'!%RT$1y!%RT/!s@$6lf0O3S6m!s8%Q6m!sD-!%Qi$!$ie$!#]x+y!sf1!%Y5$!%Q8%!$UZ$!$ji'!s@$!%Q8%!sm%!sb2!s>+S6ng02;K!u%,;!t/22O2S6og02;i!sh6f0O4f1O!$l8/!si+oO3Q20!s>4!tu+IQ1yp-0f0Q3xg02<Ei2Z1on10112Z000210!s#$i2[1e!wc$[g02<a!th&3O2f0O6!~=$!~-$0!wo&Yi2\3Heq!s3$\!y~%Q26Q6nO1S6peQ6p!#_G8!$XJ'\O2S6q!$Wu%\!$Wu1`O2S6rO1S6s!#V}%!sP']!sP2aO2S6tO1S6u!#Vi$!$XD$hO2S6vQ2CfhQ2D!sj&!s6$i!s6&uQ3YQ63Q3YQ4:!$Wj&6w!#XU,3Q!$T6$!s3$5!s+$!s?%7Q!$SI&!t#&!s\/8Q4>!s\+9!s+$:!s+$;Q!$RH&!#Xb-6<Q4A!#XE$x!s6$=!s+$>!s+$?Q!$QJ$!t5&xQ!#[:/!#`Q'!#[S$6BQ!$PI$!t,0C!#]4'!}l$!#Ze$6EQ4H!s}+!#eA,6F!#a=,6GQ4K!su2H!#[w'!~]$6IQ4N!sm&!#er,!#NG/!$M?1!#b3&4Q!#[a;!$LX1!#[^'{Q10Q4TQ4U!tA&{!tA,4W!v/'4X!t#/4!$fP'6|!s6$[Q4\!se&|!se-^!uo'4_!se0`!ug+}!s6$!#jJ$!se$}!ug7!#{G/1O!$JX%m!us2!sj%!$K>A2!sd'n!v#3~!#^%%!s/&!#^%H6\!{R$f!#kR$70!sg$\Q6LQ5D!#R$'!$02+i2]3H18!~9$]!#9x$!sR$G!#]0/5G!#R^%DQ!#[p']S71!sW'S!$I&-!#[d%!#FT$EQ!#Zd'!t,%RS72Q6X!$HU'f0fR!#\=4!$Ey37!#Jk%!#[%2!$Ej1!#M>2!tB%PQ73!#[%-9!#D%%0!#^v5!wb0E!wb&2A!tV+4!#OS2!t1'50!#OS+53!#IS'5!#OS3!sW%LQ5!$EI+Q74!#IJ'5\!u;9MQ74!$1k2C!#N@+]S7!#@0%!#CM$_!v|'Z!#G[-D!#G[+!s|%NS76!#NO5E!#G^+!sN+7!#G^$!#Tq&sQ3xf?!#8w%!$tx$N!#B_&!#Gk1!$%{4!#Ce$!#Tb4R!s24!#[|4!$&1-TQ70Q4bQ4i!#[f%4iQ6]Q5Z!#TI'!$181!uD%T!sK$[!#TI+!{1&Q!#NX+CQ!#NI'!zw&Q!#N:'BQ!#MW'!xl'6h!yZ0!#d-378!#Z8%gQ!$Oc$!tc5KQ78!yY+!#ZM-!#T`%!$Nd$BQ!$N%'!y_&S79Q52!#ZP'!}8,!$MO$C!zD'!yk95!|$0;!xK&3Q!yd&M!yd9!yK2!y22!$Kq%!y';!$'bF!$'n4!#[34!y'%!x}%!#I>$J!#Zy6NQ5c!#Zy%P!wk1!#j027:!vA6J!sh$f!#Z4,3!#Te+!x67!#Z4$!#[>'P!#[>+e!~i9RQ6P!#[>,U!w|+!#iN$!#3s66!$EA+!uI1!#UL27;!#[[%g!yV$!z6:;!t~,4wQ34!zg&y!#4i:4w!t~,4}Q35f@!y|$0!y|;4}!#4i2?!#4i,!s+$!#4f%[!z$'V!#4f-@!#4f3Q!$Si4A!#4c3!zT%Z!#4`-4O2S7<!yJ$!#4cX!z@;!#4?&!#[n5^Q7:!#[n%UQ78!#4?6S7=!sN%!#r|'!s+%S7>!yY$!#:F%6e!z2:S7?!y\$!#qg&7@Q72Q6X!sX$!#9P%7!#;e:S7AQ6e!#[E+7B!#4S%CQ!$\U'!yB&S7CQ4{Q79Q!$Zl'AQ5!x]2S7DQ!$Y|'@!xW4S7E!#gL-!$S9,3!sv&!#:B3F!x]%_!x]/B!x]:[!#4B%!xSw!#3m'5Q7=Q7>Q7?Q!w1+7AQ7BQ!v?/!u~%!ue;!uL1f0f<!#YY'35Q!$[a%!uQ%S!uQ%\!sP'?!sP&!{9$6!#<s%S!ug-S!umw!#Y6'T!s0+!s:/!#YJ&!#d%%!#Wz'!#YZ~!#YZ+R!#YZ1!#Yj+!$QN&=!s6&!#fP$Uf`!s6&V!s+$Wp+01C!s9&X!s+$Yp+01RO5!uz$E!#YP%Gi2^1g!s1$^f0O1Q6n!#WE,!#Ug'!sS&!#T2-112^00!#]]'!#XT$Zg02==!%6dA3YQ1!%u$+g02>cS7GQ36O1S7HO2Q2CQ7HQ1\g02@KS7IQ!s%+1]Q!&C[%7J!&CO$O1S7!#OW$1Yg02A0S7L!sq&MQ1\Q!sd/!sp0^!sf'!sn,NO1S7O!ss%0Q!%T{$!tW$Q1aO1S7P!%VZ-37!%\C'26!sS'M!s:$O1S7QQ26g02BUS7R!u},O!&7,%!#QX$!u~0Q7GQ3WO1S7S!uy&SQ!uP+Q7L!sC&TQ!tp4SQ!th11q!sR$!tm6T!tm&Q26Q!te-Y!te,!tc7iO1S7U!tc&U!tc&S7VQ!$;D%YQ1k!sL&WQ1gQ1hg02D>S7XQ7UO1O2S7Y!%E1%!wV'!&Ha$O1S7ZQ7U!tG+!tt%WQ7Y!uF3!t+$[!u5$S7\!uI-L!sB&]!w@+^!w#+!sI&U!v>$S7_O2!%|8$7V!vq$]!vi/!ug/TO1S7`!ug&`!wL2!sC$a!sa$!vK7[O1S7b!sb&b!sb+!vH/!sI$c!vH%Q7XQ7b!vC%!%lN%7ZQ7b!v12cQ7d!v13[!xQ'!v'0!s<'!y~-!sC&b!u}$O2S7ef!u'1!#]1,]O2O1S7f!u7&f!us2zO1S7g!us$g02EeS7h!ux4}O1S7i!sg&i!ux8!sI$j!ux-i!ux%k!ux,i!y{%l!u{-jQ7k!}80~!x~&m!uy1!t+$n!x~+o!v#3i!v#$g02F?!#4X4_p+01Gf|fzQ!%ME-mO3S7p!%ME-7pO2Q!%M:7o!%M:=Q3<Q3=O1Q!%M'%Q3@Q!%Lo%Q3B!%KV6Q!%LQ8Q3HQ!%L/8Q3J!t7$Lg02GiQ!%Kj$!wL$4Q3OO7S7q!%Ke,7qO8Q3QQ3!#<F$>!s+$?!s+$@pB012A!s+$!%J?/2Cf0!xF'2Cf1!s2$!ub+!%J?47GQ6tO1S7rO2S7sQ7rf3O!$r?$C!s+$DO8!}N$l!s+$mQ!#4c/LQ6r!{;+S7t!#3O%!&UA$!#8U&S7u!t5$rO1S7v!wB,Q2CQ1gQ7jg02HPS7w!y5$!z|$J8!#4>%!#8Y$!#4K,]!#8o32S7x!y['!{/-!t=%y!{/-v!sS%z!{/,!t[$S7{!zv,6s!zv&|!u_4!vD$}!ub+~!sk$uQ7r!uH5yQ7w!tO$O2Q!tk%!}@&7s!}0$r!}07!t/$80!u#-!sg$S81!u#,!t:$!},,80Q81!},/6u!u5%82Q7!$GK'f!t3-44O1!t0-G!s7$S8!#4A%!t5&83!u%+!#5$&47!#:S7LQ49!xn,84!v2'G!s>$S85!v:41k!sr%7w!s-$!v?1!t<+!s{'S86!t?4=O1S87!tB+8!tB-!sA$9!tB8!t]$:!tE$9!tE+Q!#5v-89!#5n$89!wd7!t&%;!vZ,8!sm$S8<!vU,9!wd2;Q8<!#8h14=!vf'88!wf-!sF,@!w-;CO1S8=!um+>!um-!sA$?!um8!sA$@!um$C!um,4gQ!#8e-4FO1S8A!uu&A!uu8!sI$B!uu-A!uu%C!uu,AO2O2S8D!ux-BQ8C!ux3!sp$E!#;e44F!#;e/S8FO2f:Q4gQ8DQ8Ff5g02JUS8GQ!sd%!$X708G!t'$I!sj%!$X51!sC&O!sC/!ts+2nQ1?g02K2S8Hf1g02KPS8IQ8G!td$RO1S8J!s^$S8K!vb$1jQ1gQ8J!#FB3N!#F0,8LO2S8MQ1hO2!}$1R!#4e%8Nn01!#v,$20000Q8N!vJ3R!#?-3!tY%!vB&i2_2E!#7~$_!$X`'!uc&L!uc&S8O!#i#$!uF&OO1S8P!sA&Q!vb1Kf0O3S8R!vX07LQ4YO1S8S!v[+S8T!v^2Q8HQ2rQ8If1!vA-7LQ4]O1S8UQ8LO2!v&$S8V!v,1]!v,'W!v,3W!v,3!sr$X!v03U!v0+S8YO2i2`2EM!v3$`!v3/7LQ4VO1S8Z!us&[!#]O$8\Q7h!t3'!tg/Y!tg']Q8]!tY3Y!#4P'^!tY-S!}V+_O2S8`Q2<!s>$]O2O3S8a!vT;Q2r!yp/S!vM$S8b!vP&cQ8]!v;3]O3Q8`O2!#|T$`!u^'[!%Ug$8dg02KnS8e!ti'c!sY'!|`$^Q8_!uA$!&IO&!vB$f1f0O2S8f!yH%!s`$f2f1O3S8g!#ZQ%8!vJ&!sR$3S8i!sd,2f!vM$!%Z3$S8k!#4<%8k!sX&3f!u|$!#\$%g02LH!t@%f1n20!uV'1!uW$00!$f@$6i2a!&kL%a!u#&8!$a@$6!s+$af0Q!y%$f4!#@E%E!uN4f!$,j$26Q8gO1!u>'m!s7$iO!y9+!$g/$S8n!u-'n!sH$l!sY'g02Lh!u#?i2b1y!ty$bi2c1x!s1$c!u+'!&Vr$b!s+$cf0!zv%f1!u+'O4!#4C3!y5,3g!y5$!xwG!$/22!#UZ%`!s+$!$Fy$_!uh'O!v7%!~e+!~X%!~;83g!~;,8VQ!}c98YO2!}/+8\Q!{W8!sp$!{W'!{AH8d!sp?!v:r!sJ:_!sJ%Q8FeO4O4i2d2S!$nQ$di2e2S!#Y|$e!y5%!y3+101!$/8&!sF$Ei2f2S!#b%$f!sR+1!sR3i2g2a!%kE$gO3i2h3Hml!s[$hi2i3Hsc!s3$i!t<Cf!&An%7_!s+$\!s+$^!#V`1Z!#V`,!#59'7`!#W_13!#6d$!#?}0a!#5E%!sx2[!sx'Q!#R,$!sS%f!sx3{!sx6g!sx9^!sx+!#KK'7o!sJ2_!sJ%!y>$!#RU-v!#RM%v!#@f,7{!ye,7yQ7z!tV%7|Q7tO!#QI1v!#TJ%f0Q82Q!#Bu24O1S8o!u+9b!t`&!sZ37O1S8p!sZ9c!$'V$!u:18!&VI$Q85!#Bz38:!#Br,5!#:N$q!#Br+5O!#Ei0:Q8q!ub%86Q84!ub285!ub-8!th2f!th$8e!th1?!th&?!th5@!th-?!th%r!th,?!th2@Q8r!#<S2C!#GS'>!tx3?!tx$f9O3i2j2_!#g0$j!|2%!};Ek3Hl!$~n$k!sSC!|xM!sD-2!~1$!s'$!#eR$Q7Qg02MI!#W{4!&6^%vftf0!#Sq$!#5<%!#WY%!sE$O3!|:&!&PlOp+01BO3!&Mk71Hg02O0S8sg02PTS8tf0O1g02R7S8uO3S8v!wR-gQ7]!#?z%wg02S[S8xg02UCS8yf0!#Fn$!|R$Yg02VeS8{Q3iO1Q8w!w~'!vE$;O!#3k/!uY/B!uY]C!uY:!u83a!u8&|Q!tz&Q8{Q3TO1Q8|O2S8}!tx1!tv9C!tv'8}!#Nx,!sH/D!u@]F!u@Jg!u@&~!u@0zO1Q8~!w73!tUVG!tUJn!tU%90!tU0}O1Q90O2S91!tX/!vm9G!vK'91!vm$!tuOI!tuJ}!tu&2!tu/6tO1Q92!#3]+!tDKJ!tD3!&UO%1HQ8sQ8tf1O1Q8uO!#4y-gQ8o!tS&3Q8xQ8yf!#P5$!t\'44O1Q93!tZ1!vH1K!ym+!sX%7O1!t#$p!t#$O!#VF+!u9EL!u93e!u924!u987!u9&4!u9&4!u91=O1Q94!u90!st%5!st77L!#X:$!sy%5!sy&5!sy1@O1Q95!v2=O!v22C!v2&=!v22!tV%7!tV;I!tV+6!tV&8!tV1IO1Q96!tV1!sb&L!sb+7!sb&9!sb1LO1Q97!u8;S!u82O!u8&P!xD3?Q8M!t/&;!t/1V!sY&Z!sY&Q!$>d$!t72V!t72YO1Q8bO2fAf0O4i2l3Hg!#GL$li2m3_!%5j%m!#;?10!#<:4n3_!%6+%n!#FP10!#<:7j!sLCi2o2r'!s2$o!sR712c!sx1Y!sx?212!#|2$hg02XK!#{FA!vZ&!&lA8f!&s-5b!&s-'!w9%TfbO!&Qa$S9!#=d-!#nB,fO3S99!&Wb+S9!'F$$!#B2%f^!#l%$^Q!&|z%9;!sk$>!t{$Q2Ffff^O2O3S9<O2S9=O2S9>O2fZQ4gQ98Q9>f9!s1$:Q9=!$6P$9;Q9<fVfUO4!s$%g02Z5!u~'!&KJ$\Q1G!v-+Tp,2Hkp+01!&;%$[^!sS2p!&7#'Q!&FL$TQ1\!#k_$2S9?f~Q39Q!u\+YQ1ZQ99!#qL:h!#qL7!|t$!#qL3g02]!vq$!&?T$2O2f!s:$fQ1?O1O4!#qiZ!#qf?N!tZ$ZO2S9@Q3MQ3L!#qg%!#rFB!sS$KQ1?!#nu'2S9A!sc&!&?0-!tdV!tY$g02^DS9B!t='!tx%!wP,CO3S9D!t|H9DQ3MQ!sq%9AQ9CO3!tw+!#t7Bi2p4__x!#>&$p!x$&10Q2BQ1Yf0f!#N{'!xk%1ff1!tt/!'<P$Q9EQ1ff2!s@,!y%0!#tk&pf0Q7[p+01Vf|!#tZ0!t0,9?!sy&?Q7wQ36!st%eO8Q1E!z4%O!'Np$Hg02^gg02`Mg02b3!{N$!&Lx+1O3O2!zh,!s5$g02cZf0O1O3g02e@!sY22O3!sW,2O3!z^$fmS9F!v6'N!#3k%9F!#=?'9F!&}3/9FO4!&}0/!s7$!t1+6!tH$hR!#4</9Ff3!#4<$!#4p$!#^G$NO2S9GO1S9H!t9$?Q9G!t9$?Q1PQ1SQ9GO4S9!&~F$!s:1Jf3g02j7S9Kf4!t4+GQ1D!t$%f2!'IQ&g02k[S9L!#4s+!vT$Cf3!$'N%g02l6S9Mf!s0$RS9N!u1'2Q9L!v60!tv/9IQ9Jf2Q9Kf8!tO71f0!'Pp-!tJ&2!tJ%2!$+r&9Mf1Q!t@-S9O!ym'i2q1t!yl$qi2r1v!s1$!'88$Z!sw$?Q3>Q!v^%P!tI$!x#%P!x#&?Q9P!vl1P!x#&!s7/!ul$n5!u:-P!',r$Q2vQ9Gf1!yJ$9M!yM$!vx%O3!u$/!#5m-i2s2c!#d1$si2t2hl!s2$ti2u1u!s1$u!y{01N!tz+1N!tz01N!tz21NO4!zl$oWf7!#;''N!$h@%9O!}A-qi2v2pg!s2$vO2g031:!#8q0e!zm,8O3f5f1O6!&a}%0O7O3i2w2H!#]_$wi2x3Hsh!s3$!#de$qi2y2v!#>D$yi2z2o!s2%zi2{2!sP&{f0O6i2|2Hq!s6$|!s+$ri2}1!s7%}OMi2~1U!~{$~!s+$F!s+/!#;T&!s$%!sY$ji303HnspB0130!#@9C313Hck!sS$1!sSE23Hfr!sS$2i333Hpg!s3$3!#WWC343Hal!sS$4!sSE53Hm!tb%5!sSE62H!ta%6!#XXG;!u\21!#Bp2!sF'1!#Bj9i373E!tm&7i383H!'a|$38!#EAC392H!sR%9!sRC!s+$0!#DlG1!sLH2!sL?212[!sL$!$b}$9i3:2m!vt%:!#eZ$!#NV$!'DQ5Y!'DQ/!'D,'!#ag&!s[&!s>&!sF,S9Q!$ss'!s@02Q9QQ3sQ1C!u#$1O!$H@$\!tm/!$Cq&1!$Cq$601!&W4$!sP$!%|g$Z!s+$8i3;2EcpB213;i3<4Hmem!s4$<i3=2GO!s2$=i3>3Hm!}V$3!%5C$3!wf7!vL-!vr$3;i3?2Hi!s2$?!xlE@2Hm!sR$!#?Z$!{B8!zH7!sx72122i3A4Hfit!sz$Ai3B2Hn!s2$B!tZEC4Hoff!sT$C!y07!sT1D2H!#3W$D!|+?!z&+4!zPH6!zPCi3E3ISH!tG$Ei3F2IS!s2$F!uUEG2IG!sR$G!sREH2IL!sR$H!sREI2IM!sR$I!sREJ2IA!sR$J!sREK2IR!sR$K!xcB4o").
Qed.
End BLOCK.

Section HDR.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (c : cptr) (off n : Z).
Variables (m bm : aptr) (i ai : Z) (a : aptr) (ar : area) (ka : Z).
Hypothesis BF : blk_facts st c off n m bm i ai a ar ka.
Local Notation R := (MR st).
Let p : aptr := aadd c (UNIT * off).
Let stride := get_stride (R m).
Let e : Z := snd c + stride - IB.
Let res : Z := e - snd p - n.
Let q : Z := (snd p - snd bm - UNIT) / UNIT.

Lemma p_snd : snd p = sstart (R m) i + UNIT * off.
Proof. subst p. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma p_fst : fst p = fst bm.
Proof. subst p. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma gbase_bm : gbase (R m) = bm.
Proof. unfold gbase. rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.
Lemma c_snd : snd c = sstart (R m) i.
Proof. rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF). reflexivity. Qed.

Lemma q16 : UNIT * q = stride * i + UNIT * off /\ 0 <= q < 2^16.
Proof.
  destruct (bf_shadow _ _ _ _ _ _ _ _ _ _ _ BF) as (_ & _ & _ & _ & Q & _). cbn [bslot boff fst snd] in Q.
  rewrite gbase_bm in Q. subst q p. cbn [snd aadd] in *. rewrite c_snd in *. unfold sstart in *. rewrite gbase_bm in *.
  destruct (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [S1 S2]. subst stride.
  replace (snd bm + UNIT + get_stride (R m) * i + UNIT * off - snd bm - UNIT) with (get_stride (R m) * i + UNIT * off) in Q |- * by lia.
  split; [| exact Q].
  unfold UNIT in *. pose proof (Z.div_mod (get_stride (R m)) 16 ltac:(lia)). rewrite S2 in H.
  replace (get_stride (R m) * i + 16 * off) with ((get_stride (R m) / 16 * i + off) * 16) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.

Let SH := bf_shadow _ _ _ _ _ _ _ _ _ _ _ BF.

Lemma p_mod16 : snd p mod 16 = 0.
Proof.
  rewrite p_snd. unfold sstart. rewrite gbase_bm.
  destruct (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [S1 S2]. destruct (bf_b16 _ _ _ _ _ _ _ _ _ _ _ BF) as [B1 B2]. unfold UNIT in *.
  pose proof (Z.div_mod (get_stride (R m)) 16 ltac:(lia)). pose proof (Z.div_mod (snd bm) 16 ltac:(lia)).
  rewrite S2 in H. rewrite B2 in H0.
  replace (snd bm + 16 + get_stride (R m) * i + 16 * off) with ((snd bm / 16 + 1 + get_stride (R m) / 16 * i + off) * 16) by lia.
  apply Z_mod_mult.
Qed.

Lemma res_nonneg : 0 <= res.
Proof.
  subst res e p stride. cbn [snd aadd]. pose proof (bf_fit _ _ _ _ _ _ _ _ _ _ _ BF). pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF). unfold IB, UNIT in *. lia.
Qed.

Lemma get_meta_eq {T} (k : aptr -> Z -> Z -> M T) bail : get_meta st p k bail = k m q i.
Proof.
  pose proof SH as S. unfold blk_shadow_ok in S. cbn [bslot boff bsize fst snd] in S. rewrite gbase_bm in S.
  destruct S as (K4 & K3 & K2 & K1 & Q & K5 & Kr & KU).
  pose proof res_nonneg as RES. pose proof (bf_i _ _ _ _ _ _ _ _ _ _ _ BF) as Hi. pose proof (bf_li _ _ _ _ _ _ _ _ _ _ _ BF) as Hli.
  unfold get_meta.
  rewrite (guard_true 10) by (apply Z.eqb_eq; exact p_mod16).
  unfold rd16.
  rewrite (rd8_known st (aadd p (-2)) (byte_of q 0)) by (eapply known_at; [exact K2| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd (aadd p (-2)) 1) (byte_of q 1)) by (eapply known_at; [exact K1| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd p (-3)) (i + 32 * Z.min res 5)) by (eapply known_at; [exact K3| cbn; lia| reflexivity]).
  rewrite (rd8_known st (aadd p (-4)) 0) by (eapply known_at; [exact K4| cbn; lia| reflexivity]).
  cbn [Z.eqb negb].
  rewrite (u16_bytes q Q).
  assert (Ebase : aadd p (- (UNIT * q) - UNIT) = bm).
  { pose proof q16 as [Q1 _]. pose proof p_snd as PS. pose proof p_fst as PF. unfold sstart in PS. rewrite gbase_bm in PS.
    subst stride. unfold aadd. destruct bm as [br bo]. cbn [fst snd] in *. f_equal; [exact PF| lia]. }
  rewrite Ebase. unfold get_group. rewrite (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF). cbn [g_meta].
  rewrite (land31_idx i (Z.min res 5)) by lia. fold (MR st m).
  rewrite (guard_true 11) by (rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF); apply optr_eqb_refl).
  rewrite (guard_true 12) by (apply Z.leb_le; lia).
  rewrite (guard_true 13) by (unfold testbit; rewrite (bf_notA _ _ _ _ _ _ _ _ _ _ _ BF : Z.testbit _ _ = false); reflexivity).
  rewrite (guard_true 14) by (unfold testbit; rewrite (bf_notF _ _ _ _ _ _ _ _ _ _ _ BF : Z.testbit _ _ = false); reflexivity).
  destruct (bf_area _ _ _ _ _ _ _ _ _ _ _ BF) as (Ha & Hck & Hal & Hka & Em).
  rewrite (guard_true 15) by (rewrite Em, (area_of_mslot a ka Hal Hka), Ha; apply Z.eqb_eq; exact Hck).
  pose proof q16 as [Q1 _]. pose proof (bf_fit _ _ _ _ _ _ _ _ _ _ _ BF) as FIT. pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF) as N0.
  pose proof (bf_off _ _ _ _ _ _ _ _ _ _ _ BF) as OFF. fold stride in FIT.
  unfold UNIT, IB in Q1, FIT. fold stride in FIT.
  rewrite (guard_true 16).
  2:{ clear K4 K3 K2 K1 K5 Kr KU RES Ebase.
      destruct (bf_sc _ _ _ _ _ _ _ _ _ _ _ BF) as [(Hsc & Hle & Hst)| E63].
      - fold stride in Hle, Hst. unfold UNIT in Hle, Hst.
        pose proof (size_class_bound _ Hsc) as SB.
        assert (A : stride = 16 * size_class (m_sizeclass (R m)) \/ m_last_idx (R m) = 0) by tauto.
        assert (B : stride <= 16 * size_class (m_sizeclass (R m)) \/ 292 <= size_class (m_sizeclass (R m))).
        { destruct Hle as [Hle|H28]; [left; exact Hle| right; apply size_class_28; lia]. }
        clearbody p stride e res q. clear SH Hle Hst.
        pose proof (guard16_arith _ _ _ _ _ _ _ (proj1 SB) Q1 FIT N0 OFF Hi A B) as [G1 G2].
        destruct (Z.ltb_spec (m_sizeclass (R m)) 48); [|lia].
        apply Bool.andb_true_iff. split; [apply Z.leb_le; exact G1| apply Z.ltb_lt; exact G2].
      - clearbody p stride e res q. clear SH. destruct (Z.ltb_spec (m_sizeclass (R m)) 48); [lia|]. apply Z.eqb_eq. exact E63. }
  rewrite (guard_true 17).
  2:{ clear K4 K3 K2 K1 K5 Kr KU RES Ebase.
      destruct (Z.eqb_spec (m_maplen (R m)) 0) as [|NM]; cbn [negb]; [reflexivity|].
      destruct (bf_top _ _ _ _ _ _ _ _ _ _ _ BF NM) as [B0 GE]. apply Z.leb_le.
      unfold gend, cnt_of, sstart in GE. rewrite gbase_bm, B0 in GE. fold stride in GE. unfold UNIT in GE.
      pose proof (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [S1 _]. fold stride in S1. unfold UNIT in S1.
      clearbody p stride e res q. clear SH.
      eapply (guard17_arith stride i off n q); try eassumption; lia. }
  reflexivity.
Qed.

(* [comment removed for export] *)
Let ea : aptr := aadd (aadd bm (UNIT + stride * i)) (stride - IB).

Lemma ea_snd : snd ea = e.
Proof. subst ea e stride. cbn [snd aadd]. rewrite c_snd. unfold sstart. rewrite gbase_bm. lia. Qed.

Lemma ea_off d : snd (aadd ea d) = e + d.
Proof. pose proof ea_snd as EA. unfold aadd at 1. cbn [snd]. rewrite <- EA. reflexivity. Qed.

Lemma get_nominal_size_eq {T} (k : Z -> M T) bail : get_nominal_size st p ea k bail = k n.
Proof.
  pose proof SH as S. unfold blk_shadow_ok in S. cbn [bslot boff bsize fst snd] in S. rewrite gbase_bm in S.
  destruct S as (K4 & K3 & K2 & K1 & Q & K5 & Kr & KU).
  pose proof res_nonneg as RES. pose proof (bf_i _ _ _ _ _ _ _ _ _ _ _ BF) as Hi. pose proof (bf_li _ _ _ _ _ _ _ _ _ _ _ BF) as Hli.
  pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF) as N0.
  pose proof ea_snd as EA. pose proof p_fst as PF. pose proof c_snd as CS.
  assert (CF : fst c = fst bm) by (rewrite (bf_c _ _ _ _ _ _ _ _ _ _ _ BF); reflexivity).
  assert (Hres : res = e - snd p - n) by reflexivity.
  assert (He : e = snd c + stride - IB) by reflexivity.
  assert (Hst : stride = get_stride (R m)) by reflexivity.
  assert (Hp2 : snd p = snd c + UNIT * off) by reflexivity.
  pose proof (bf_hdr0 _ _ _ _ _ _ _ _ _ _ _ BF) as H0. rewrite sstart_succ, <- CS, <- Hst in H0.
  (* [comment removed for export] *)
  assert (OFF : forall d, snd (aadd ea d) = snd c + get_stride (R m) - IB + d) by (intros d; rewrite ea_off, He, Hst; reflexivity).
  clearbody q. clear SH.
  unfold get_nominal_size.
  rewrite (rd8_known st (aadd p (-3)) (i + 32 * Z.min res 5)) by (eapply known_at; [exact K3| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
  cbv beta. rewrite (shiftr5_res i (Z.min res 5)) by lia. cbv zeta.
  destruct (Z.leb_spec 5 (Z.min res 5)) as [R5|R5].
  - (* [comment removed for export] *)
    destruct (K5 ltac:(lia)) as (B0 & B1 & B2 & B3 & B5 & R32).
    rewrite (guard_true 20) by (apply Z.eqb_eq; lia).
    unfold rd32.
    rewrite (rd8_known st (aadd ea (-4)) (byte_of res 0)) by (eapply known_at; [exact B0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 1) (byte_of res 1)) by (eapply known_at; [exact B1| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 2) (byte_of res 2)) by (eapply known_at; [exact B2| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (rd8_known st (aadd (aadd ea (-4)) 3) (byte_of res 3)) by (eapply known_at; [exact B3| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (u32_bytes res) by lia.
    rewrite (guard_true 21) by (apply Z.leb_le; lia).
    rewrite (rd8_known st (aadd ea (-5)) 0) by (eapply known_at; [exact B5| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 25) by reflexivity.
    rewrite (guard_true 22) by (apply Z.leb_le; rewrite EA; lia).
    rewrite (rd8_known st (aadd ea (- res)) 0) by (eapply known_at; [apply Kr; lia| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 23) by reflexivity.
    rewrite (rd8_known st ea 0) by (eapply known_at; [exact H0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 24) by reflexivity.
    f_equal. rewrite EA. lia.
  - (* [comment removed for export] *)
    replace (Z.min res 5) with res by lia.
    rewrite (guard_true 22) by (apply Z.leb_le; rewrite EA; lia).
    assert (Kr0 : known st (fst c, snd c + get_stride (R m) - IB - res) 0).
    { destruct (Z.eq_dec res 0) as [E0|NE]; [| apply Kr; lia]. rewrite E0, Z.sub_0_r, CF, <- Hst. exact H0. }
    rewrite (rd8_known st (aadd ea (- res)) 0) by (eapply known_at; [exact Kr0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 23) by reflexivity.
    rewrite (rd8_known st ea 0) by (eapply known_at; [exact H0| clear OFF; subst e stride res p; cbn [fst snd aadd]; unfold UNIT, IB in *; lia| cbn [fst aadd]; rewrite ?CF; first [reflexivity| exact PF| symmetry; exact PF]]).
    rewrite (guard_true 24) by reflexivity.
    f_equal. rewrite EA. lia.
Qed.

Lemma free_hdr_eq : free_hdr st p = SRet (Some (wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st), m, i)).
Proof.
  unfold free_hdr. rewrite get_meta_eq. cbv beta zeta.
  unfold slot_start. rewrite (bf_mem _ _ _ _ _ _ _ _ _ _ _ BF). cbv beta zeta iota.
  match goal with |- get_nominal_size st p ?e ?k ?b = _ => change (get_nominal_size st p e k b) with (get_nominal_size st p ea k b) end.
  rewrite get_nominal_size_eq. reflexivity.
Qed.
End HDR.
