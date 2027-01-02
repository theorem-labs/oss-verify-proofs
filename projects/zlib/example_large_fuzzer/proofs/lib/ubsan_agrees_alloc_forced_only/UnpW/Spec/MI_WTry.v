(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KInv MI_Tree MI_Inv. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Kit MI_Arith MI_Bits. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_List MI_Geom MI_Ext MI_Ext2. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import MI_Shadow. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree2 MI_WKill MI_WNtf.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_WTry () := KReplay.lz_vm "##&}C47Corelib4Init5Logic3notI!s?8and00!sA82or00!st87and_ind!sC86or_indK!t<<1!t<85False00K!tY;2!t<89!s]$!t[$:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4Spec6MI_Inv4one5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma one5_A_to_E (A B C D E A' E' : Prop) : A -> ~ A' -> E' -> one5 A B C D E -> one5 A' B C D E'.
Proof. ltac2:(KReplay.run1z (kr_t_MI_WTry ()) [] "#%#|p%1p%2p%3p'2p-0!s%5f6g0000S10f2O1f2g000IS11g000dS12f9Q12f8Q12f7Q12f6f5O2!s$%Q11Q10Q11f9f8O2O1S13!s:/7!s:%4!s:/6!s:%5!s:/5O2O1!s7,8!s_'6!s:/!s_&7!s:/!s_27!sK'8!s:/!sK&!s4$!u3%1!u7'!s$/g001>S1!ud$:Q!un1!s~$!s$$S1:!t&,:f9!t>%;!s:/!v$&<!s:/!uG&=!s:/!tz&>!s:$!vV%!vH%!v:%!us%7Q18!tz5!sA$2f5!tu34!sG0!t6$5!tr%!s7/8!s737!s734!s7+!tf/!wt&!sC,!wf04!w,-!tX%!w,8Q!v_/;f:!u{%?!s:/!vs&@!s:/!vs&A!s:/!u,,!wF%!w8%=!u-16!tQ79!sj&<f;!s~%B!s~,<!tb'C!s:/!tb&D!s:/!tb&E!s:$!u8%!u&%A!tc13!tO51!|]+;!z-,!y|,!t4,7!tp%!s7/:!s73!xO,8!tY4!vI&6!vI2>Q15!td3!tG%!v$-=!v<'F!s:/!v<&G!s:/!tP,!se%!vY%D!t\1;!t;5!wN'>f<!s|%H!s|,>!tL'I!s:/!tL&J!tL/!sb&K!s:$!tz%G!t[1?!tG31!|H+=Q12f<!wP$f8!sG0!t+$9f=!w519!t=%!s7/!wh,!z4%!tW/!tq&8!v?2EQ1A!v,3!tG%!ux-?!uP'L!s:/!x~2>!to%S1M!s:$!se%I!tV1B!t33!w>'@!sc'N!sw,@!tD'O!tD/>!s:%P!s:/!sb&Q!s:$!tr%!tS+K!t?11!{Q+?Q12f>!w@$!x;$!sG,!s|$;f?!uV1;!tI%!s7/!wX,!yr%!tc%Q!ti/!|2,!t`%JQ1G!u{1!tG'!up-A!xZ3@!t[%S1R!s:/!v%&S!s:$N!tP1M!t'1!w-'B!s['T!t</@!s:%U!s:/!t?&V!s:/!sb&W!s:$!tY%SQ1P!t7/1!{1+AQ12f@!w0$!x7$!sG,!st$=fA!uZ1=!tU%!s7/!wH,!yX%!to%!ta0!{j,!t^%OQ1LO!v|4O2Q!uh/B!tJ%S1X!s:/!u|&Y!s:/!tP,!tJ+RO!vv6CfB!sd%Z!sd,C!t4'[!s:/!t4&\!s:$!tN%YQ1U!v?0!z[&CQ12fB!vj$!wA$!v`2?fC!vO1?!tS%!s7/!w&,!y0%!tm%!t_0!{<,!t\%TQ1WO!v`8!uR-D!uf']!s:/!t<,!t6+XO!vJ4E!u-%S1^!sb,E!sv'_!sv/!sN&`!s:$]Q1Z!uy-!yw&EQ12fD!vL$!vy$!vB2AfE!v11AfD!s73C!xR2!t_&!sN$S1a!s:$!ty0!zf,`!t|/!s=&\O!v[8!sh-F!tA-!t,+`!vE3G!tP'b!s`/!uE$S1c!s:/!uH&a!v:-!yQ$GQ12fF!vD$fB!v:5CfG!v%1CfF!s73E!x@2!th&!sN$S1d!s:/!th&e!s:/!zN,!u#0!s=&_!vH9!uf%!t&%eQ1c!v51H!u+%S1f!sx,H!u/'d!uw+!y-$IQ12fH!v%$!vC$!uw2EfI!uf1EfH!s73G!wp2!s=$I!sN%S1g!s:/!tf&h!s:/!z',!t}0!s=&b!uw9!sQ%hQ1f!uo/J!tC'iQ!tF&!xP&KQ12fJ!uf$!u~$!u\2GfK!uK1GfJ!s73!u~,!xA-K!sN%S1j!s:/!vQ2K!yJ3J!sH%S1k!s:/!sK&!v4&!s4$!ur9iQ1kg001[S1lfNQ12fMQ12fL!u_$!t_$2O2S1m!uw&I!sH3H!uw5IfM!tq1IfL!s73!vA,!xA-M!sN%S1n!s:/!vl2M!yJ3L!sH%S1o!s:/H!uw-!tt%!uw8fNfOfOfDg0027S1pfQfPf1f0O4O1i203H14pB0120i212H3!s2$1fOfOg002RS1qpB1000!s+%f0fIO1fOQ!s='!st$DQ1pfSfQ!s}'!sv%!sp&QfPQ!sk4KO1!s=-!sb$!sk$UfR!sk8SfQ!sk5MO1!s=-!sb$!sk$WfS!sk8UfR!sk5OO1!s=-fVfV!sk%XfW!sk8VfV!sk3WfVfCQ1pfY!sZ3i222H7!s2$2fW!s`5XfVfBQ1pfZ!s`532H8!s2$3fX!s`7XfA!s`%Y!s`%S1r!sc,42H9!s2$4fXfX!sc2S1sfYfXf@Q1pf[!sf'!sc,53H1!ue%5fY!sd4fYfY!sa'Z!tI't!sd,63H1!s3%6fYfY!tJ4uQ1pQ12fXQ12f\Q12f[Q12fZfWO2S1vO2S1wO2S1x!}#/Xf\O2S1yO1S1z!s=/[O2S1{O1S1|!s=/ZO2S1}O1S1~!s=/WO2S20O1S2!|l-\!sk$22O1S2!#[%,\!sk$24O1S2!#Zp,\!sk%6O1S2!#ZN,[!sT%8O1S29!s=/!sT$:O1S2;!s:&!u`%2<O1S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2g002oS2FfXQ1xQ2Ff\Q1wQ2Ff[Q1vQ2F!yZ$TO3!s$%!w'$zQ2EQ1yQ19fYf]Q1qfYf^fXf1O1Q1qf@!s/':f2O1f`!{l,:f3!s734!s70g003IS2GQ1qf4O2pB212!s+%1i272H!s2%7i282H0!s2$8i293H13!s3$9i2:3H15!y=$:!yP%f0O!s6%9Q1ze!u6$|Q2DQ1{!u6%\!u6%]!u6,>!s/'7!u6$_!t},7!u6$!s7,Q!tx%3O2S2H!tP$4i2;2H4!s2$;!to%!th%!ta;|!ta%~Q2CQ1}!ta%[!ta%\!ta,<!s/'5!ta$^!tP32O2S2Ii2<2H5!t>$<!tJG~!tJ$21Q2BQ20!tJ%X!tJ%Y!tJ+!t0&0!wT&!ss;21!ss%3Q2AQ22Q19f]!vz%]f]f?!u6'9!vq39!vq2f9!y%$!s7-Af4!ye'5O1fb!yT/6!s715f7!u&/7!u&&!v1%!w[/!yE%!yp&!s+$7!uTA3!uT%5Q2@Q24!uT%!wm$]f\!uT`?!uT'8!uT$a!s@,3f6!uC/6!uC&6!xN-!u=T5!u=%7Q2?Q26!u=%!x`$]fY!u=_Q!{e&!tYN7!tY%9Q2>Q28Q19f\!vp%\f\f=!tY'6!{V2f6!tY$!s7->f3!}d'!#3R0f3f5!v_/5!v_6!y05!t~<9!t~%;Q2=Q2:!t~%!vY$\fY!t~NQ2I!tBM;eQ2<Q19f[!t9%[fYf;!t9'4!t9$]!t$-!u]$1!u]&<!t%A=eO4!s$5!v?-!v9/!y~0i2=2H!sJ%=!s8%!t>-1!uM-!xu/1i2>3H12!tM$>Q1mQ!#G[0fKO2O2S2!#c'$!#JC%!sF/I!#GT4JfN!#IG2!#Ge1J!#Ge,!#I[,N!sN%S2K!s:/!#H81N!#J^,!#G|/I!#GF,!tf%!#GF:PfPfEQ1pfR!#FB7>fP!#FB6J!#FB00f!t=$qfSfRfF!#FK$!#E^1S2L!s/$7fS!#Ea3S2M!#FQ%!#Ed,UfS!sq%WfT!tg67fUfS!tg5OO1!s=-!sb$!sk$YfU!sk8WfT!sk5QO1!s=-fXfXfFQ!#E9+!sa%Q1sf0f:O1!#DT,fZfY!t>%\!#DN&!uv,N!tA&Z!#DG42Of0f<O1!s@-!sh$!sq$^f[!sq3P!sq&\fZ!sq4Qf0f>O1!s@-f]f]!sq%_f^!#F4%2R!v#2]!}\-!sq'Sf^f]!y4%`!s`'!s]05f^!s]4f^f^!sZ'_!u/3T!s/$6f^!#3t,!t<'U!#GC%]Q12faQ12f`Q12f_f!#[I'S2!#c3,]faO2S2WO1S2!#bW,]f`O2S2YO1S2!#Y[,]f_O2S2[O1S2\!s=/\O2S2]O1S2!#\A,a!sk%_O1S2!#]',a!sk%aO1S2!#\5,a!sk%cO1S2!#UG,`!sT%eO1S2!#WU,`!sT%gO1S2h!s:&!uZ$S2iO1S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sQ2GQ2Vf?O2Q1pQ2XQ2rQ2WQ19f^fbQ1qf^fcf]!#A]0CO2S2t!#6y$S2u!wY$!#6|5X!#9C$ZQ2qQ2Y!sy%a!sy%b!sy+fA!#D,+!~b&8f3O1fe!z=,8f4!s70!tU&G!#8S%7!#7_,!#EeF2Z!tg%\Q2pQ2[!tg%`!tg%a!tg,?!#IX/!#;>$3O1fd!tV3FO2S2v!tA$3!#8t,!tSB\!tS%^Q2oQ2]!tS%]!tS%^Q!vs=^!s]%`Q2nQ2_Q19fb!vs%bfbf@f0!tx%;!#IT0!u%,!#IT%!u:/v!vc:!u0<`!tQ%bQ2mQ2a!tQ%!v]$bfaf>!tQ'9!#ID0c!vT3EO2S2w!vT4!tD<b!tD%dQ2lQ2c!tD%!vN$bf^!sy&BO2S2x!sg;d!sg%fQ2kQ2eQ19fa!u,%afa!#O5+;!x['!vG3!#BY%!s7-B!#FT&=!#Bb%f9f6O1fg!sI,4!#Hz0J!#B|/!um/5!wKSf!uD%hQ2jQ2g!uD%!v,$af^!uDW!xvVheQ2iQ19f`!tH%`f^!#Pe+9!tH'5!tH$!xm/!xcNj!#CGH!u'%4!s2-3!uC4!s2%=!s2-<!s2-;!s2->!s210121Q2J!#CR+fLO2S2yQ11Q!#fm&O!#CP+!#dC&!#CK-KfO!#BV0K!#C\2K!#C\,!#f^,O!sN%S2!#ZV,O!#D/2O!#gg+!#Cs0J!#CK,!tf%!#CK:QfQ!#=w$S!#az9Q!#az6K!#az0SQ!#C%%1Q!#Bn60!|='VfTfG!#a]$!#B21S2{!s/$;fV!#B53S2|f0fP!#B82U!sq%ZfV!sq3}!sq&XfU!sq4~f0fRO1!s@-fYfYfGQ!#_s+!sd%Q1ufZQ!#BY%2Q2Of[fY!#@+$]!#C$2!s+$3f[!#B}3f[f[!#dG$]f\!sZ64f[f[!v}5=O1!s=-!sb$!sk$_f]!ub23!sn'!#W4$!ub031f0f?O1!s@-f^Q!#B#%4Q!#Al$2VQ!#>I'<!#>IGfC!#=N/!#=E-0fG!#5n&4O1ff!s@,=f5!s70!~j'2!}@:!#<1A!#?GG!#6y%@O2S3!t6%9S33!sy;!#>YH!#5<'8!#>Y<!#AV$!#]?L!#>O@!u$=!#>O?B!#8W/!#8N-0fF!x,'!#B;0f<!wk$!#BL3D!#c0/!wr59S34!tr;!#>p?!trgfB!#<q&<!#\?%f:f7O1fh!sI,4f8!y#/H!uF&4!wn43!u^A!u[;!#@/?!v:=!#?}?=!#B+&7!#B+<x!u74!#>sW!v5&?O2S35!sg;!#>16=!#EB/Q!#>17!trN!#>1=!#>7-!w}/!#Z^4!ww%=!s2-<!s2-!#Z^;!tR$>Q2yQ1lfNf!$81$!#zj%P!#=~+fK!#=y4LfP!#=+0L!#>22L!#>2,!#z&,P!sN3P!#>Z2P!#{&+!#>F0K!#=v,!tc%!#=v:RfR!#;n$T!#x,7>S36fR!#YM437f0fL!#=]0TfS!sq%V!#YM7>S38fT!#YP3S39f0fN!#YS0VQ!#>-%>S3:Q!#=v60!~+'YfVfHQ1pf[!#yQ7<fY!#x540fSO1!s=-fZfZ!sk%\!#X`33;!sn&Z!#X`43<f[fZ!uk%]!s`3!s+$2S3=f[!s`6>f\Q!#Yc%3S3?Q2Qf\f\!#>~$^!#=]2!s+$4S3@f\!#=]5Af]Q!#=~%5S3BQ31f]f]fDQ!#Z$16S3CQ2S!#>3%!#dh,!#=}19!#=}H!#7D1!#6q,;!#TU2!#>6'<!#=}3x!}:-!#f8-!#=}-6!u5$!~p36!#VFJ@!#=&/!#9=79!#VF8AO2S3D!~r-!#u04!tj<!#>nG!t6&=O2S3E!sv%S3F!sy;!#>F@!s]<!#>F?!#Y[':!v;3:!#P#2!vL+;!#<R2D!#<R/!#<I-0fJ!s@%=f8O1fi!s@,7f9!uy&!#Pm$5!w,:!#Ot-!y75!wE<!#???!ukgQ!y/&!th<S3G!tk;!#>O@!s]<!#>O??!#<[/!#<R,f0fE!{f'!#U0132!w;:6S3H!tT;!#>i?!s]=!#>_5!{d&<O2S3I!s^;!#>4=9!xq'!#>-=!wY%=!s2->!s24;!s2-!#U3/fMQ36Q!#;25Q38Q!#:V5Q!#:K9XQ!#Q&%>Q!#Po60!#EV%fZQ!#9d%=Q3<Q3=Q3>Q3?Q2QQ3@Q3AQ3BQ31Q3CQ2SQ!#iH$\!#iC+Q12f^f[!#=r&S3!$WX,\f`O2S3KO1S3!$U1,\f_O2S3MO1S3!$QL,\f^O2S3OO1S3PQ11Q!$17$!#h90!sI$QO1S3!$Qa,`f[O2S3SO1S3!$NE,_!sT%UO1S3!#k-,_!sT%WO1S3X!s:&!u8$S3YO1S3ZO2S3!s5$\O2S3]O2S3!so$!u+$!uH$aO2S3bO2Q2GQ3Jf6!#:Y$3LQ3bQ3KQ19f]!#5B$]fbf\!|1'!~^N:!#`j2!#:j&Q35!z'4!#\2-!#O:@3L!|T$3NQ3aQ3M!tw%!~&$]fa!tw,!~3=7!#Gp1!#4W'!|c&>O2S3c!tR$!#}|4!tjBN!tj%PQ3`Q3O!tj%_!tj%`!tj,=!#K?0b!#3w4Q!#:r&!s+$!#RIF3P!#3c$3Q3_!$/m4\!#;|0:!$0bB!$-4%fQ3^!#fV=9!vy39!vy3!#>\$!w26fC!#;?&;!#f^2;f7!s71!#;P'!#;?+t!w_-!wk5!uS%!yu;!#O0A3RQ3]Q3Q!uk%!x'$af`!ukiA!#iK0!#Zd,0fI!y%'!#SX&!#Cf-!xv/!uTY3R!uT%TQ3\Q3S!uT%!y6$af]!uThQ!|C&!thTT!th%VQ3[Q3U!#;/$!w>$`f`!#[]+6!|:3!#[e$!|K6f@f!$51/!#Gu/H!w,'!#m[%!#?r/!w,/!ys;!u=<V!u=%XQ3ZQ3W!u=%!w#$`f]!u=W!~b'!tQNXeQ3YQ19f_!tH%_f]!$=X+!$1m$!$86,0fD!t7&I!ut4!t1<Z!$1uZ!xy%>!s24!#?5H0O!#F-$>!s0+!s:/C!s0&!u+%6!t~+!sd%5!#AK+!s+$4!s6+!s+%3!s6+!#\?$2!s6+!#aW$=!s6+!$3L$<!s6+=!s+$;!s6+<!s+$7!s6+!#?y$1!s6+7i2?2H!#Ph$?!s+$8i2@1!#D$$@f6Q!$}n,3hS3df9f8f7f6f5O5Q3df5!s7&4O5!x3%!s+5ei2A2E'!sy$Ai2B2A!s2%Bi2C1E!s1$Ci2D1D!s1$Di2E1C!s1$Ei2F1B!s1$Fi2G1A!s1$Go").
Qed.

Section TAFIN.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (m bm : aptr) (ai : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HP : x_pend X = None.
Hypothesis HF : x_fresh X = None.
Hypothesis Hm : s_groups st !! bm = Some (mkGhdr (Some m) ai).
Hypothesis HEAD : head_of (LS (LActive (m_sizeclass (MR st m)))) = Some m.
Let mask := m_avail (MR st m).
Hypothesis MNZ : mask <> 0.
Let first := lowbit mask.
Let idx := ctz32 first.
Let st' := upd_meta m (m_set_avail (mask - first)) st.

Lemma tafin_listed : In m (LS (LActive (m_sizeclass (MR st m)))).
Proof. destruct (LS (LActive (m_sizeclass (MR st m)))); cbn in HEAD; [discriminate|]. inversion HEAD. left. reflexivity. Qed.

Theorem ta_fin_ok :
  INVL (xpend X (Some (fst bm, sstart (MR st m) idx))) st' L BL LS
  /\ 0 <= idx <= m_last_idx (MR st m) /\ first <> 0 /\ 0 <= first
  /\ UNIT * size_class (m_sizeclass (MR st m)) <= get_stride (MR st m).
Proof.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (ig_ok _ _ _ IG _ _ _ Hm) as GO. pose proof (g_masks _ _ _ _ _ _ GO) as (M1 & M2 & M3 & M4 & M5 & M6).
  pose proof (g_li _ _ _ _ _ _ GO) as LI. pose proof (g_ai _ _ _ _ _ _ GO) as AI.
  assert (Hmh : hosts st bm m) by (exists ai; exact Hm).
  assert (MPOS : 0 < mask) by (unfold mask in *; lia).
  destruct (lowbit_idiom mask MPOS) as (k0 & K0 & EL & EC & TB & A0 & TA).
  assert (Eidx : idx = k0) by (unfold idx, first; exact EC).
  assert (Hk0 : k0 <= ai) by (apply M3; [exact K0| exact TB]).
  assert (NU : UNIT * size_class (m_sizeclass (MR st m)) <= get_stride (MR st m)).
  { destruct (g_sc _ _ _ _ _ _ GO) as [[Hsc _]|(E63 & _)].
    - destruct (Z.lt_ge_cases (get_stride (MR st m)) (UNIT * size_class (m_sizeclass (MR st m)))) as [LT|GE]; [| exact GE].
      exfalso. destruct (g_under _ _ _ _ _ _ GO ltac:(rewrite HF; discriminate) ltac:(lia) LT) as [A _]. unfold mask in MNZ. exact (MNZ A).
    - rewrite E63. change (size_class 63) with 0. pose proof (stride_ge _ _ _ IG _ _ Hmh) as [SG _]. unfold UNIT in *. lia. }
  assert (Ef : st' = upd_meta m (fun r => m_set_avail (mask - first) (m_set_freed (m_freed (MR st m)) r)) st).
  { unfold st', upd_meta, MR. destruct (get_meta_rec st m); reflexivity. }
  rewrite Ef.
  assert (FNZ : first <> 0 /\ 0 <= first) by (unfold first; rewrite EL; clear -K0; pose proof (Z.pow_pos_nonneg 2 k0); split; [lia| apply Z.pow_nonneg; lia]).
  rewrite Eidx.
  pose proof (stride_ge _ _ _ IG _ _ Hmh) as [SG _].
  split; [| split; [clear -K0 Hk0 AI; lia| split; [exact (proj1 FNZ)| split; [exact (proj2 FNZ)| exact NU]]]]. replace X with (mkX (x_idle X) (x_zomb X) (x_pend X) (x_orph X) (x_fresh X)) at 1 by (destruct X; reflexivity).
  apply (INVL_mask_change X st L BL LS m bm ai (mask - first) (m_freed (MR st m)) (Some (fst bm, sstart (MR st m) k0)) INV Hm).
  - unfold first. split; [exact A0|]. split; [exact M2|]. split; [| split; [exact M4| split; [| exact M6]]].
    + intros i Hi. unfold tbit. rewrite TA by exact Hi. rewrite Bool.andb_true_iff. intros [H _]. exact (M3 i Hi H).
    + intros i Hi. unfold tbit. rewrite TA by exact Hi. rewrite Bool.andb_true_iff. intros [H _]. exact (M5 i Hi H).
  - intros j Hj. cbn zeta. unfold first, tbit. rewrite TA by (clear -Hj; lia).
    pose proof (is_part _ _ _ IS _ _ _ j Hm Hj) as P. cbn zeta in P. rewrite HP in P. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hmh) in P |- *.
    unfold tbit in P. destruct (Z.eqb_spec k0 j) as [<-|NE].
    + eapply one5_A_to_E; [exact TB| rewrite TB; cbn; discriminate| reflexivity| exact P].
    + rewrite Bool.andb_true_r. eapply one5_iff; [reflexivity| reflexivity| reflexivity| reflexivity| | exact P].
      split; [discriminate|]. intros E. exfalso. inversion E.
      destruct (Z.lt_total k0 j) as [LT|[EQ|LT]]; [| lia|].
      * pose proof (sstart_lt _ _ _ IG _ _ k0 j Hmh LT) as SL. clear -SL SG H0. unfold UNIT in *. lia.
      * pose proof (sstart_lt _ _ _ IG _ _ j k0 Hmh LT) as SL. clear -SL SG H0. unfold UNIT in *. lia.
  - right. split; [rewrite HP; discriminate|]. intros s Hs. inversion Hs. subst s. exists k0. split; [clear -K0 Hk0 AI; lia|]. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hmh). reflexivity.
  - intros _ sc Hin Hnh. exfalso. destruct (il_active _ _ IL sc m Hin) as (_ & _ & Esc). subst sc. exact (Hnh (eq_sym HEAD)).
  - intros _ _ NI. exfalso. apply NI. eexists. exact tafin_listed.
  - intros _ Hsc LT. exfalso. clear -LT NU. lia.
Qed.
End TAFIN.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section SETAI.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (m b : aptr) (ai ai' : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hm : s_groups st !! b = Some (mkGhdr (Some m) ai).
Hypothesis Hai' : ai <= ai' <= m_last_idx (MR st m).
Hypothesis AV : forall i, 0 <= i -> tbit (m_avail (MR st m)) i = true -> i <= ai'.
Hypothesis LISTED : ai' < m_last_idx (MR st m) -> In m (LS (LActive (m_sizeclass (MR st m)))).
Let st' := Malloc.set_groups (<[b := mkGhdr (Some m) ai']> (s_groups st)) st.

Lemma sa_lookup bb : s_groups st' !! bb = if aptr_eqb bb b then Some (mkGhdr (Some m) ai') else s_groups st !! bb.
Proof.
  unfold st'. cbn. destruct (aptr_eqb_spec bb b) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity.
Qed.
Lemma sa_hosts bb x : hosts st' bb x <-> hosts st bb x.
Proof.
  unfold hosts. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [| tauto].
  split; intros [a H]; [rewrite Hm; inversion H; subst; eexists; reflexivity| rewrite Hm in H; inversion H; subst; eexists; reflexivity].
Qed.
Lemma sa_live x : live_group st' x <-> live_group st x.
Proof. unfold live_group. split; intros [bb H]; exists bb; apply sa_hosts; exact H. Qed.

Theorem INVL_set_ai : INVL X st' L BL LS.
Proof.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (ig_ok _ _ _ IG _ _ _ Hm) as GO. pose proof (g_ai _ _ _ _ _ _ GO) as AI.
  assert (GNE : forall bb h, s_groups st' !! bb = Some h -> (bb = b /\ h = mkGhdr (Some m) ai') \/ (bb <> b /\ s_groups st !! bb = Some h)).
  { intros bb h. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [intros H; inversion H; auto| auto]. }
  assert (GN : forall bb, s_groups st' !! bb <> None <-> s_groups st !! bb <> None).
  { intros bb. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [rewrite Hm; split; discriminate| tauto]. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - destruct IR; constructor; try assumption.
    intros rid Ho. destruct (ir_orph rid Ho) as (r & Hr & K & NG). exists r. split; [exact Hr|]. split; [exact K|].
    intros bb Hbb. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [| exact (NG bb Hbb)]. specialize (NG b Hbb). rewrite Hm in NG. discriminate.
  - destruct IA; constructor; try assumption.
    intros sc Hsc. change (usage st' sc) with (usage st sc). rewrite (ia_usage sc Hsc). unfold gcnt.
    change (s_groups st') with (<[b:=mkGhdr (Some m) ai']> (s_groups st)).
    rewrite <- (zsum_perm _ _ (Permutation_map _ (map_to_list_delete (s_groups st) b _ Hm))).
    rewrite <- (zsum_perm _ _ (Permutation_map _ (map_to_list_delete (<[b:=mkGhdr (Some m) ai']> (s_groups st)) b (mkGhdr (Some m) ai') ltac:(apply lookup_insert_eq)))).
    cbn [map zsum fold_right snd g_meta]. rewrite delete_insert_eq. reflexivity.
  - destruct IM as [Q1 Q2 Q3 Q4 Q5]; constructor; try assumption.
    + intros x bb Hx. destruct (Q2 x bb Hx) as [H|H]; [left; apply sa_hosts; exact H| right; exact H].
    + intros bb h Hbb. apply GNE in Hbb as [[-> ->]|[NE Hbb]]; [| exact (Q3 bb h Hbb)].
      exists m. cbn [g_meta g_active_idx]. split; [reflexivity|]. split; [exact (hosts_mem _ _ _ (mkIM _ _ _ Q1 Q2 Q3 Q4 Q5) _ _ (ex_intro _ ai Hm))| change (MR st' m) with (MR st m); lia].
    + intros z Hz. destruct (Q5 z Hz) as (A1 & A2 & A3 & bz & A4 & A5). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      exists bz. split; [exact A4|]. rewrite sa_lookup. destruct (aptr_eqb_spec bz b) as [->|NE]; [rewrite Hm in A5; discriminate| exact A5].
  - destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor; try assumption.
    + intros h. apply (dll_ext_metas st st' eq_refl). apply L2.
    + intros sc x Hx. destruct (L7 sc x Hx) as (B1 & B2 & B3). split; [exact B1|]. split; [apply sa_live; exact B2| exact B3].
  - destruct IG as [G1 G2 G3 G4 G5]; constructor.
    + intros x bb aix Hbb. apply GNE in Hbb as [[-> E]|[NE Hbb]].
      * inversion E. subst x aix. destruct GO; constructor; change (MR st') with (MR st); try assumption.
        -- lia.
        -- destruct g_masks as (W1 & W2 & W3 & W4 & W5 & W6). split; [exact W1|]. split; [exact W2|]. split; [exact AV|]. split; [exact W4|]. split; [exact W5|].
           intros i Hi. apply W6. lia.
        -- intros NF Hlt. apply LISTED. exact Hlt.
        -- intros Hsc0. pose proof (g_full0 Hsc0). lia.
      * apply (group_ok_ext X st st'); [reflexivity| reflexivity| auto| exact (G1 x bb aix Hbb)].
    + intros bb aix Hbb. apply GNE in Hbb as [[_ E]|[NE Hbb]]; [discriminate| exact (G2 bb aix Hbb)].
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2 P1 P2 Esc. change (MR st') with (MR st) in P1, P2, Esc.
      apply GNE in H1 as [[-> E1]|[N1 H1]]; apply GNE in H2 as [[-> E2]|[N2 H2]].
      * inversion E1. inversion E2. subst. reflexivity.
      * inversion E1. subst m1 ai1. eapply G3; [exact Hm| exact H2| lia| exact P2| exact Esc].
      * inversion E2. subst m2 ai2. eapply G3; [exact H1| exact Hm| exact P1| lia| exact Esc].
      * eapply G3; eassumption.
    + intros rid r Hr K Ho. destruct (G4 rid r Hr K Ho) as (x & Hx & Hml). exists x. split; [apply sa_hosts; exact Hx| exact Hml].
    + intros bb h Hbb. apply GNE in Hbb as [[-> _]|[NE Hbb]]; [exact (G5 _ _ Hm)| exact (G5 bb h Hbb)].
  - destruct IS as [S1 S2 S3 S4 S5 S6]; constructor; try assumption.
    + intros s x i Hs. destruct (S1 s x i Hs) as (B1 & B2 & B3). split; [apply sa_live; exact B1| auto].
    + intros bb x i Hbb Hi. apply (S2 bb); [apply sa_hosts; exact Hbb| exact Hi].
    + intros bb x aix i Hbb Hi. cbn zeta. change (MR st') with (MR st) in Hi |- *.
      eapply one5_iff; [reflexivity| reflexivity| reflexivity| apply iff_sym; apply GN| reflexivity|].
      apply GNE in Hbb as [[-> E]|[NE Hbb]]; [inversion E; subst x aix; exact (S3 b m ai i Hm Hi)| exact (S3 bb x aix i Hbb Hi)].
  - destruct ISH as [D1 D2 D3 D4 D5 D6]; constructor; try assumption.
    + intros bb x i Hbb Hi. apply (D3 bb x i); [apply sa_hosts; exact Hbb| exact Hi].
    + intros bb x o Hbb Ho. apply (D4 bb x o); [apply sa_hosts; exact Hbb| exact Ho].
    + intros bb x p i Hbb Hml Hs. apply (D5 bb x p i); [apply sa_hosts; exact Hbb| exact Hml| exact Hs].
Qed.
End SETAI.

(* [comment removed for export] *)
Lemma span_loop_ge f : forall cnt span size, cnt <= span_loop f cnt span size.
Proof. induction f as [|f IH]; intros; cbn; [lia|]. destruct (_ <? _); [| lia]. pose proof (IH (cnt + 1) (span + size) size). lia. Qed.
