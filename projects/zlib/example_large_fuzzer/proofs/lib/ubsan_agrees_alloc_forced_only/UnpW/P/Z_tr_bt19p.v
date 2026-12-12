(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_tr_bt2 Z_tr_bt13.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_bt19p () := KReplay.lz_vm "#$1cC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z>GenBitlenModel7bt_safe!t7u6ZIface3arrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!s@49Datatypes4prod00I!u't<DeflateState=d!s3%_state00!vBu5Trees@build_tree_loop1C56Stdlib6ZArith6BinInt1Z6to_natC!un~ate8sd_elemsC;!t6q4UnpW1P:Z_tr_bt19p4Flat4btX0K!y:?1!sD@3!sD=8positive!sK/!yc81!|yvBuildTree!|y$6bt_upd!y\~!y\02!ug<3nat0!sEB1C!}L76eq_ind!z>~tate<set_heap_max!t:~!t:1len!t:~tate9HEAP_SIZE!#5I73and00!~Z<2le!sB>!~rv9!zx+5tsiz!#8q|7arr_ge!#5,~tate7!|%$fc!#3R?2!#3RF2!tx~tate:ds_opt!zQ$!xa;3pow!tU~!#;F$s_static!|'~!|'';ds!}>~!}>0!~R$max_code!#75z8!uC$get!ygG1!tT{9depth!|k~!|k'4Freq!zk=add!yV~!yV0!#9&w!xB/s!vkw!#=Z84!t7~!t703!x%=div!sC=sub!xF~tate8SMALLEST!#8l~!#8l'dl!t5u!#N016gb1_ok!uE~!uE$set_L!#6I~!#6I+bl_coun!{|v!#>_%8arr_fill!#3J~!#3J%!uC}!{=1MAX_BITS!~@|gen_b!z5$!#Pc%!uG~ate=sd_extra_base!t;~!t;'max_length!#Kq73not!~&~!~&+2!~&x!t653!t6x!yB9!#F^~tate3!#4Gw!uB%:!uB,!#We~!#We,7btX0_eq!xtv!#V?0?bt_!#F9~!t?4;b!#Rz~!#Od-!t/~!t/%!#C;w!t/&6wrap16K!#U';1!wp~!wp2!#I`w!t;2<bt_!#Jv}!t<27bt_Fr!|m~!|m'!vb+!#J`w!~&:!t?~!t?1!uT+s!wz~!wz';b!#DD~!vi:!t?~!t?1:!t?&L!#4c}@!#^R%!t7$sameC4!#NB%9micromega9SatDivModCZ_div_nonneg!s,&!#if<list02I!sw5:ZM!s1';!#OP$!uI$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!u>N1!v^B1I!sFA!vR76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|35!sJF4K!uHL1!y<>5PExpr!sI8!st13Op2!x38!sp2!#pt<!v>%!y|=6option!{dF!tZ$!uLF4!spI5!x`<8B!vb&!sH6!|U-CZ!sT$Checker_sound!#AR72eq!|U?bool00K!sFA1!tZA=!tZ0!sR6!|G&4f!#u,w!#9/5!#\U&:!t:q!#Kb%8Z_tr_rod:zforall_ltC!v`<andb!#`j<le!#`j~tate?!#mt&!v3'!tZ=tb!x'+5Lists4List7!u[%b!vlz7Z_dview4zseq!tN+4Bool!s'$=andb_true_iff!$'<<leb_!#wd=6ltb_lt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Section Flat.
Variable s : deflate_state.
Variable t : tree_id.
Local Notation E := (sd_elems t).
Local Notation ML := (sd_max_length t).

(* [comment removed for export] *)
Definition btX0 : deflate_state :=
  bt_upd s t (tree_fc s t) (tree_dl s t) (ds_heap s) 0 573 (ds_depth s) (ds_bl_count s) (ds_opt_len s) (ds_static_len s) (max_code s t).

Lemma btX0_eq : set_heap_max (set_heap_len s 0) HEAP_SIZE = btX0.
Proof. unfold btX0. rewrite <- (bt_upd_self s t) at 1. rewrite bt_set_heap_len, bt_set_heap_max. reflexivity. Qed.

Lemma safe_s0 : bt_safe s t ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_fc s t) i < 65536) /\ 0 <= ds_opt_len s < 2 ^ 64 /\ 0 <= ds_static_len s < 2 ^ 64.
Proof. intros H. destruct H as (A & B & C & _). split; [exact A|]. split; [exact B| exact C]. Qed.

Lemma safe_s3 : bt_safe s t ->
  forall FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1 mc1 FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 MC2 mc2,
  build_tree_loop1 (Z.to_nat E) btX0 t E 0 (-1) = (bt_upd s t FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1, mc1) ->
  build_tree_loop2 2 (bt_upd s t FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1) t mc1 = (bt_upd s t FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 MC2, mc2) ->
  (forall i, 1 <= i <= HL2 -> 0 <= arr_get HP2 i < tsize t)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256)
  /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536)
  /\ forall FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3 FC4 DL4 HP4 HL4 HM4 DP4 BC4 OL4 SL4 MC4,
     build_tree_loop3 (Z.to_nat (HL2 / 2)) (bt_upd s t FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 mc2) t (HL2 / 2) = bt_upd s t FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3 ->
     build_tree_loop4 573 (bt_upd s t FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3) t E = bt_upd s t FC4 DL4 HP4 HL4 HM4 DP4 BC4 OL4 SL4 MC4 ->
     arr_len HP4 = 573 -> 1 <= HM4 <= 573 ->
     (forall h, HM4 - 1 + 1 <= h < 573 -> 0 <= arr_get (arr_set HP4 (HM4 - 1) (arr_get HP4 1)) h < tsize t)
     /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL4 i < 65536)
     /\ gb1_ok t mc2 573 (bt_upd s t FC4 (arr_set DL4 (arr_get HP4 1) (wrap16 0)) (arr_set HP4 (HM4 - 1) (arr_get HP4 1)) HL4 (HM4 - 1) DP4 (arr_fill BC4 0 16 0) OL4 SL4 MC4) (HM4 - 1 + 1) 0
     /\ (forall X10 ovf,
           gen_bitlen_loop1 573 (bt_upd s t FC4 (arr_set DL4 (arr_get HP4 1) (wrap16 0)) (arr_set HP4 (HM4 - 1) (arr_get HP4 1)) HL4 (HM4 - 1) DP4 (arr_fill BC4 0 16 0) OL4 SL4 MC4)
              t mc2 (sd_extra_base t) ML (HM4 - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
           gb2_ok ML 573 X10 ovf /\ gb3_ok t mc2 (Z.to_nat ML) (gen_bitlen_loop2 573 X10 ML ovf) ML 573)
     /\ (forall i, 0 <= i <= mc2 -> 0 <= Len (gen_bitlen (bt_upd s t FC4 DL4 (arr_set HP4 (HM4 - 1) (arr_get HP4 1)) HL4 (HM4 - 1) DP4 BC4 OL4 SL4 MC4) t) t i <= 15).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_bt19p ()) [] "#-+xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000p,1sp,1tO2g001YS10Q!s%$g0036S11Q11!s7%Q!s2&!s8/0Q!sG:g003TS12g003nS13g004NS14Q11O2S15g006=S16g007fS17g008FS18!tX$1O1S19g009nS1:p,1tQ!s@'g00;ZS1;g00<8S1<g00<VS1=O1O6S1>g00=;S1?Q!t8$g00=[S1@!uY'fEfDfCfBfAf@f?f>f=f<O<f;O4O3Q12Q!te$?CS1Ag00@lS1BQ1Bg00AKS1C!td%DQ!su-F!sw5O<!s@$<O4Q!tT'!sX/;f:f9f8f7f6f5f4f3f2O<f1O4O3g00AjS1EQ14g00BFS1Fg00D2p,1sQ1;!we$E^S1GO2!sI%GGS1H!t-$Hg00GbS1IQ1;f0O2S1Jg00H>S1Kf0g00HZS1L!vx&2O2S1MQ1HQ!sU$g00J<S1N!vL%K]!x|,f1O3S1OO2Q1KQ1Og00MDS1Pg00MbS1QQ!s%Q=O1!v_%RO1S1S!s2%T!s,%U!sB%!s$/S1VO2O2pB1000i201ipB1120S1W!u1$!u4,NGS1Xp,1sO1!ty&!s4&g00P1Q1P!tM,S1Y!s6$TO!zB$Z!v&%[!sw2PNS1\!sw0!s4&Q!sX']Q13!xI%p-0Q16Q19f0!zd0Q1;Q1<!tE%6!sT1AQ1Df1!x{$0O4Q!x0'!tM$P!sX$!x0%^Q1I!x'$R;S1_g00SfS1`f2!s`$!wa$aO1S1bO2O2!u5/URS1cQ1`f3!sP$2O3S1df!ug$e!uF&eQ!x|/!w&%!v}%!t]-JQ1Kf0Q!x_$W3S1f!vf$f!s%-R!wy3gO2S1hO2S1i!t`/WXS1jQ!tS'k!tS&k!ue$UO1S1l!tU;!ze0Y:S1mQ1d!uw,n!sq&nQ!yD/!u@4Ig00Z^S1og00[;S1pg00\fS1qQ!|p$^GS1rQ!~I$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%jD!#Al4!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$CS1sg00`0S1tQ17g00aYS1uQ1bQ1YO2S1vO1Q1a!#L|$vO4!#M,/O4S1wg00b6S1xQ1pQ1wO1!#Le&!#Mr$y!s=$yO1Q1cQ1yg00bSS1zO2O3!sQ/f0O2!#Kg%GO2S1{!#Ls,!s`$qQ1FQ1rQ1sQ!tw$Q1uQ1_Q1dO1!tw&|O1!#Jl%Q1|!tw6}Q!tr&}!tr3~!s=$~!tr&~Q!tm%S20f1O2S2!#PE%21!#M}5i211hpB1121!#LS4Q!#T5&d;S22Q20!#T7,23!s|&3!#L[8g00ebS2!u=$f0Q!wk$gJS25g00i1S26!v1=`!#QE'3S27!v>'28O1Q27!v5$28!v>529!v>&29!v>22:!s=$:!v>%2:!v>+;g00j]S2<!u\%l?S2=Q2;!#S5%og00mj!sp,S2>Q1;O5O2S2?!tL%cQ2?!t&$?!#TJ$;O4S2@Q1o!s;$@!tV/S2AQ1;O6!v{$!#T-+g00oRS2BQ1sQ2@!um%g011;S2C!uQ%g012hS2D!s4%Q!sm%8g014US2EQ12Q11f0Q1;O3O1S2F!wB$14nS2GQ!s\+1sf2f!vD$Hg016VS2I!t:$3Q17!sL+O1S2Jg018>S2K!sY$!sA+!sb%L!sw-GO6!yZ,21xi233s10i243ovfn2001122000121123124!#Tw,If!zY&M!#V&/19gS2Ng01;JS2O!z-+p!#Sg&2PO2Q1IQ2P!vv$!#UO'=!~j+2Q!zI3O2!s$/S2Ri252s2i262mc!tu35126S2Si272s1i283mc1!sJ37128!ss%i291dpB0129fHQ1:g01<m!xP&!#[\$!#Zi$!#Z=1>Q2S!s{=Q1EQ15Q1>!s+$!sp?f0!so@i2:1p!tl$:f0!#a27HfG!#ah2O<S2Tf>O4f2!u?EAQ1DQ2T!sr$>O4Q2R!vn7!uM1!sZ$!tR-I!tT5O<S2U!sC$?O4!u|H!tF>!uw@>f=f<!#d10O<S2Vf4!uw=!#Zd'!#^N$!#4_$!s{/?!s}5O<S2W!sC$5O3S2XO1S2YO2!#8q2!sm0@!so5O<S2Z!sC$6O3S2[!|Q%\!#7-%\!#_'C!#^C+Q1jQ!sf']!sf&]Q!#^6FQ1mQ2[!}H,^!sd&^!#^1A!#5j%!#8B72Y!#80%_O1Q2Xp,1tQ2_!#805`!#80&`!#802a!s=$a!#80%aQ!#=7:!#=,J2[!#9m'bO1!uh&Q2b!tc6c!tc'c!tc3d!s=$d!tc&d!#9m'e!w?%f!vY&f!x#;!#=$;Q22Q2ep!#<{,g!sr&g!wM:!#<v%4Q1sQ25Q!#<l?Q2V!sS%O3S2h!u~+iO1Q2h!u~%i!u~6j!u~'j!u~3k!s=$k!u~&k!u~+lQ2<!uD$=Q2l!#<c$!#<Q,mp!#<Q&m!sf$m!#<Q,n!#<Q&n!#<Q0o!#<Q6Q!#<L%n!uy&!#<G&!#:k+!s^%8Q2F!vJ$HQ!#;d%7Q2JQ!#;<:!#;%E5!~B12NQ2O!x#+p!|R+p!#:t%pQ!#:]BO!#6J+4Q2X!uY$!#4QFf1!wR%!{b/f2!zE%q!yQ&q!zE0S2r!#3IC!sh's!sh&s!#3HJ!#mK,2t!sc&t!#3G]!uW%!zf&uO1!#Dn$Q2u!ze6v!ze'v!ze3w!s=$w!ze&w!#3Jbf2!ta+xO1!ui%Q2x!ta6y!ta'y!ta3z!s=$z!ta&z!|H+{!w?%|!vZ&|!#3HX{p!#3H,}!sr&}!#3H@6!#3HCf0!un+~O1!#t6%2~!un530!un&30!un231!s=$!xB$cQ31!un'32!#38+32!#38233!t0%cQ33!sf$3!#38+34!yV&34!#38/35!#38=3!ui'!#384!s^%!#3849!#38>S36!#3;E7!uy%7!wx,!#3>%!wu&p!|I'38!#3>$38!#3>I!#F%%0!#@<@5O<S39g01>\!#@b>f5O=!#AXL!#@f>6O<S3:O1S3;O!#AJ3!s_,A!sa47O<S3<!{q$3=!z}%3=!#A<Q!sf'>!sf&>!#A<K3<!wP,?!sd&?!#4s]3;!|D%3@O1Q3!$,;$3@!|E6A!|E'A!|E3B!s=$B!|E&B!#A<c3<!~%'3CO1!uh&Q3C!tc6D!tc'D!tc3E!s=$E!tc&E!~&+F!w?%G!vY&G!#4rW3Fp!#4r+3H!sr&H!#4r@5!#A<D39!up+IO1Q39!up%I!up6J!up'J!up3K!s=$K!up&K!up+L!#4t,L!#4t3Mp!#4t&M!sf$M!#4t,N!#4t&N!#4t0O!#4t>N!uk&!#4t5O!#4t88!#A-a6O!#A-5!wq'p!|D+!#T|%3P!#A-N1!|7$!t=%!#4#<!#VW/!#3O1!$6-1f;f9O<S3Q!zN%R!yZ&R!#AE03S!#3RE!si&T!si&T!#3R5S3U!{67mQ3Q!v7,V!sg&V!{-6S3W!u`-!#3X>f!{$'XO!#RT/!ut3:f8O<S3Y!{I%X!{I6Z!{I'Z!{I3[!s=$[!{I&[!#3x_f2!t~&\O1!v,&Q3\!t]6]!t]']!t]3^!s=$^!t]&^!}$+_!w_%`!vv&`!#3rX_p!#3r,a!sr&a!#3r@7!#3r@f0!uj&b!#6^,!#Pt53!#Pt&3!#Pt23d!s=$!#Pt%3!#Pt'3e!#3l,e!#3l3fp!#3l&f!sf$f!#3l,g!#3l&g!#3l0h!#3l>g!ue&!#3l5h!#3l8:!#Ab@i!#3oE8!uy%j!wt,!#3r%!wq&p!|a+k!#3r%k!#3rIi2;1zpB012;f0f=g01@M!#@R@!#ACGf>O!#@q23Y!z[%l!yg&l!#@PR!sf&m!sf&m!#@PLY!v>,!$9q%3n!#@P\f>!{2&o!{2-o!{26p!{2'p!{23q!s=$q!{2&q!{2+r!#3XY?!t`&sO1!ud&Q3s!t`6t!t`'t!t`3u!s=$u!t`&u!t`+v!w;%w!vU&w!#3XXvp!#3X,x!sr&x!#N@_f=!uj&y!#Du,y!uj6z!uj'z!uj3{!s=${!uj&{!uj+|!#3X,|!#3X3}p!#3X&}!sf$}!#3X,~!#3X&~!#3X/40!#3X>~!ue&!#3X4!s^%8Q!#Mf<!#MU4!w2'p!{Y'4!tm$IQ41!#?eK!~=E?O2S42O2Q!#>n4!#>7$!#=T73v!{FZ@!xZ%43!#;x+43!xZ544!xZ&44!xZ245!s=$5!xZ%45!xZ'46!{F$47!zR%47!{FX46!{F-48!sr&8!#;xK3r!z0-r!z0349!z0'49!u<$9!z0,4:!vy&4:!z01;!z0>4:p!#:b:!s^%8Q!#:4<!#9{4!ut'!z0,<!z0&<!z0H!yt5@O2S4=!y/0NQ11fB!t,%!#Qz%4>!#98O!sh$?!sh%!#Q~%4?!#9:I!sb$D!sb%@!sb&@!xM8!$YT@!sDA2!wo$!{Z'S!{Z&AO!#FT/VfUfTfSfRfQfPfOfNfLO<S4B!{{%AO4S4C!#I|@:O<S4D!$Y/%4!|y'!sX,!$Y`3f;!$Xk$!|y-!sV/!$Xg3f1O<O3S4!#}K%g01B:S4FQ11f9O2Q1gO3S4G!v}'!zr%f!#['$f8Q1g!}h%H!#3G3xf:!{I,!#3N2h!yE4g01C[S4IQ11f=Q1xf;!|//J!xD&=!s;+3S4KO4S4L!xV%M!xV&M!~q<S4N!yC<>!sk%!$Y|%4O!#LP64P!~m-P!wL2=Q!u0%<!sw&;!tv/Qg01E<S4RQ1;!wU$!sR%;Q1xf9!u\/SQ4QO4f:Q4Sf8!#3k$f7!tt$PQ1SO1S4TQ1;O5!x'%O<S4UQ1oQ4S!sk/V!#3R+4!zg'5!#3R%!#_I-!tT&>Q4KQ!ti-Lf<Q4Jf:!tM&9Q1;Q!tE'!#y,&4!#y,$R!#4A51oQ4J!t]/X!#4Q$!#{/&f1f0O4S4YO3Q!$+V'1Q!$+V%4Z!w&$!$+Q03f2O4S4[!#Hp&TQ2JQ!$+9$3!$+9+!sJ$\!s_-g!#I,+!x6-4i2<3X1!s3%<!zp'!#I/%QO!#Ux5!#bu0!v?,!#|5+p!#6O1]!#6O%]!#6O%S4^!#6R6!tj2!s++i2=3MC4!sS$=i2>3SL!s3%>i2?3O!s3&?i2@3B!sM&@i2A3DP!s3%Ai2B3HM!s3%Bi2C3H!sZ&Ci2D3H!sM&Di2E3D!s@&Ei2F3F!st&Fi2G3MC3!s3$Gi2H3SL!s3%Hi2I3O!s3&Ii2J3B!sM&Ji2K3DP!s3%Ki2L3HM!s3%Li2M3H!sZ&Mi2N3H!sM&Ni2O3D!s@&Oi2P3F!st&P!v@%f0!#@iCBO!#es=!$g_4<O<S4!#S~$4!#S~%4`!#LIQ!sf'!#Sr%4a!#LIK4_!y;,b!sd&b!#LI]B!#9k%c!#9k0!$kE4!#8a&4c!#Be5d!#Be&d!#Be2e!s=$e!#Be%e!#Be'f!#DGYC!t~&gO1!v&&Q4g!t`6h!t`'h!t`3i!s=$i!t`&i!t`+j!wY%!$c|%4k!#DGXj!~$%!wg%!#RX%4l!#DG@:!#LgAA!uj&m!wj1!#=M4:!wj'm!v06n!v0'n!v03!#D~$o!v0&o!v0+p!#E{+4p!#E{3qp!#E{&q!sf$q!#E{,r!#E{&!#R>/S4s!#E{>r!v'&!#E{5!s^$!#Y_4=!#fMa;!#7S6!x1'p!|v+t!#73%t!#F\L!#3s;CO2S4u!#3v<!$9o3f=O<S4!#TD$4!#TD%4w!#3vR!sf&!#T8%4x!#3vLv!u~,y!sd&y!#3vH4j!~BZD!{V&zO1!tN&Q4z!{86{!{8'{!{83|!s=$|!{8&|!{8+}!u}%~!u?&~!~BY}p!~B,5!$LM$Q50!~BA;!~B,4f!|f-f!|f35!$'i$1cQ51Q1pQ51!|f,52!vy&52!|f053!|f>5!{0%;!|f6!s^%!|f5>!|fb<!|f8!vU&!yf+54!|f%54!|fFQ!|X4DO2S55O!#PB3F!t'%6!w^&6!#PBTC!sh%!#Uy%57!#PBNH!sb%!#Ui%58!#PB~1ufW!|9%59!#8i0ZfYfXfW!#PJ,P!#8i%59O4S5:Q4DO3Q4EQ4GQ!#N7$!#LI$!#Kh/TQ1sQ4UQ!#J-?!#I?%V!#7]6!#I/%4YO3Q!#Hf$!#HQ+XQ2JQ!#H<F!s+$!#H52U!y&$!#G;P!sL$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#E_,!#8d;FO!#EY=J!$J&3@O<S5;f!~Y$<!z$&<!#8aQ!sf'!$,6%5=!#8aK5;!}y,!#Z8%5>!#EY]F!{&&?!{&1!$Lo4?!{&'?!#8[45@!#8[%5@!#8[15A!s=$A!#8[$5A!#8[&5B!#:=YG!t~&CO1!v&&Q5!$+h55!$+h&5!$+h25E!s=$!$+h%5!$+h'5!$+h$5!$+h%5!$+hX5!$+h-5!$+h%5!$+hA>!#EYAE!uj&IO!$S/A>!wj'!$,$55!$,$&5!$,$25K!s=$!$,$%5!$,$'5!$,$,5!$,$35!$,$'5M!sf$!$,$,5!$,$&5!$,$05!$,$>5!$,$$>!#;q6!$,$9A!#;q\4!#;k55!$+z25!$+z%5P!#;kJ!#3e5GO2S5Q!#3h<K!#3j3AO<S5R!zM%S!yY&S!#3hR!sf&!$+d%5T!#3hLR!uv,U!sd&U!#3hH5F!~4ZH!{H&VO1!tN&Q5V!{&6W!{&'W!{&3X!s=$X!{&&X!{&+!#ze$5Z!u?&Z!~4YYp!~4-[!sr&[!~4A?!~4,5B!|X-B!|X4\p!|X'\!u<$\!|X-]!vy'!$,l/S5^!|X?]!tO&!|X6^!|X9B!|X^=!|X6!vO&!y`,_!|X&_!|XDQ!|P4HO2S5`O!#EC3J!t%%!#Zf%5a!#ECTG!sh%!#Zj%5b!#ECN!#i/$5c!sb&c!#EC~1uf[!|1&d!#8S0^f]f\f[!#EK,T!#8S&dO4!#E@GX!#E@MZ!#E@R\!#E@_!$bm$!#E@~!#E@v!#8S5JO!#E:=NfMfL!#8V/DO<S5!$_w$5!$_w%5f!#8PR!sf&!$_k%5g!#8PLe!}n,h!sd&h!#E:]J!zy&i!zy1!uk3EfC!zy'!$`X55!$`X&5!$`X25k!s=$!$`X%5!$`X'5l!#:+YK!t~&mO1!v&&Q5!#`c55!#`c&5!#`c25!#7Y$!#`c%5!#`c'5p!wY%!$]s%5q!#:+Xpp!#:+,r!sr&r!#:+@B!#E:AI!uj&s!wj1!wh3DfB!wj'!$4`55!$4`&5t!v03u!s=$!$4`%5!$4`'5v!#;`,v!#;`3wp!#;`&w!sf$w!#;`,x!#;`&x!#;`0y!#;`>x!v'&!#;`5y!#;`8E!#;`]u!#;`5!x'&p!|p+z!#;`%z!#;`UKO2S5{!#3`<O!#3b3EO<S5|!zE%!$_C%5}!#3`R!sf&!#`X%5~!#3`L|!un+6!#`J%60!#E2Ip!~+ZL!{@%61O1!tN&Q61!zz562!zz&62!zz263!s=$3!zz%63!zz'64!u}$65!u?&5!~+X6!tX$!~+&6!#^w%66!~+AC!#E2,!$nn,5!$nn36!%,p$1cQ67!u<$7!|P,68!vy&68!|P069!|P>68!tO&!|P5!s^%!|P5F!|P]!#bA0!|P%!vO'!y`,:!|P%6:!|PBQ!|N4LO2S6;O!#E03N!t#%<O2S6=!wW$<!#E3TK!sk%!#ZD%6>!#E3NP!sb%!$5P%6?!#E3~1uf_!|2&@!#8L0bfaf`f_!#E;,X!#8L%6@!#E3I\!#E3M^!#E3R`!#E3_]O!#E3~!#E3z!z~0MO!#E,=!$9h&!#8O+GO<S6A!#4d$B!yq&B!#8KQ!t/-R!t14HO<S6C!t/%D!t/&D!#8lK6C!~2,E!sd&E!#EN]N!{<&FO1Q6A!zv%F!#8H5G!#8H&G!#8H2H!s=$H!#8H%H!#8H'I!#:&YO!t`&JO1!ud&Q6J!t`6K!t`'K!t`3L!s=$L!t`&L!t`+M!w;%N!vU&N!#:&XMp!#:&,!$;T%6O!#:&@F!#E0AM!uj&P!#3b0!zZ3HfF!#3b&P!v06Q!v0'Q!v03R!s=$R!v0&R!v0+S!#;^+6S!#;^3Tp!#;^&T!sf$T!#;^,U!#;^&U!#;^0V!#;^>!%8&$F!#;^6V!#;^8I!#;^]Q!#;^5!x'&p!|R+W!#;^%W!#;^I!~G<S!~I4IO<S6X!z2%Y!y>&Y!~GMX!ts,!#`$%6Z!~GI6M!}1ZP!zE&[O1!tN&Q6[!z#6\!z#'\!z#3]!s=$]!z#&]!z#+^!u}%_!u?&_!}1Y^p!}1-!$:9%6`!}1AG!}1,6I!{U-I!{U4a!{U+a!u<$a!{U-b!vy'b!{U1c!{U?b!tO&!{U6c!{U9J!{U^`!{U6^!{U3d!{U&d!{U@!yj-!#<3%PO!#<30NQ11fR!sz%eO2S6f!wR$e!#D0TO!sk%!#Yx%6g!#D0NT!sb%!#Yv%6h!#D0~1ufc!|,&!#ZB1ffefdfc!#D8,\!#7L&i!#D0I`!#D0Mb!#D0Rd!#D0_aO!#D0~!#D0}!#7P;!$Vl2MfKO<S6!$AU$6!$AU%6k!$98LB!|n,!$AG%6l!#Bq]R!y}&mO1Q6j!y_%!#_A56!#_A&6!#_A26!#4Y$!#_A%6!#_A'6!#UuQ4C!tB4q!tB'q!tB3r!s=$r!tB&r!tB+s!vu%!%>'%6t!#8HX!x$$!#8H&u!sr&u!#8H@J!#BSAQ!w-&v!~,1!y33LfJ!~,'!%a{56w!v0'!%av26!s=%x!v0&x!v0+y!#9|,y!#9|3zp!#9|&z!sf$z!#9|,{!#9|&!$>N/S6|!#9|>{!v'&!#9|5|!#9|8M!#9|]{!#9|5!x'&p!|4+}!#9|%}!#9|G!||1!wp-W!$aq3MO<S6~!t7+7!#^~%7!#^~I6sO!#AoXT!ya%71O1Q!tN%Q7!#^~57!#^~&7!#^~273!s=$!#^~%7!#^~'7!#^~$7!#^~%7!#^~X7!#^~-7!#^~%7!#^~AK!#Ao,!$M?,6!$M?37!#^~'77!u<$!#^~,7!#^~&7!#^~07!#^~>7!#^~$K!zq67!#^~9N!zq]!#]r0!zq%7!#^~27!#^~%7!#^~>!yh-!#Am%TO!#Am5V!sx%;O2S7<!wP$;!#AmTS!sk%!$:{%7=!#AmNX!sb%!#_[%7>!#Am~1ufg!|'&!$;E1jfifhfg!#Au,`!#6f%7?!#AmId!#AmMf!#AmRh!#Am_eO!#Am~!#Am}!#6l;!$H?2QfOO<S7@!|2,A!yg&A!#A3]V!yC&BO1Q!t&%Q7B!#6H5C!#6H&C!#6H2D!s=$D!#6H%D!#6H%!#8#P5:!t?4E!t?'E!t?3F!s=$F!t?&F!#7a'G!#7a$!$@/%7H!#7aXGp!#7a,I!sr&I!#7a@N!#A0AU!w'&J!}H1!xN3PfN!}H'!#_g57!#_g&7!#_g27L!s=$!#_g%7!#_g'7M!#9=+7M!#9=3Np!#9=&N!sf$N!#9=,O!#9=&O!#9=0P!#9=>O!v'&!#9=5P!#9=8Q!$UnaO!#8>0!#9C%!x1&p!|7+Q!#9C%Q!#9C=g01F\S7R!t0'!#9H%W!w$%S!yA2fY!t$%!$?q%7T!#9HH!#9v+!#943S7U!zV;f[!t;%!%F'%7!%F'77W!#9:nj!zp&!%FO1mflfk!#9@/c!zp'X!#9:%S7Y!#9=Bg!#9=Mi!#9=Rk!#9=_h!x]%Z!#9@~!#9@mS7[O2S7\O2Q11Q7S!%Nv%!#q&0[!$Z\3QO<S7]f!~M$1Q1M!%B\$S7^f;f!&VB$7_Q7Tg01G7S7`!sp?f1O=O6i2Q2Hi!sm$Q!s+$0Q7RQ7UQ7\Q!{c&!tg%jQ!tF-!w=%Kf0!{u+012;f7!tR%Q7;g01Hd!tLE!tF4WQ7[!uP%!tF'mQ7]!~n'!tJ3V!tJ-3!tJ'Vg01JR!tJR!}7_!|E0E!}C0n!}C&a!}C1qfpfofn!}K-g!}C'aO4!sh$!#>B>!%l%%!#9X-b!#9X&b!#9X2c!s=$c!#9X%c!#={V!%k^%!t>/!$x4&7!$x427e!s=$!$x4%7!$x4'7f!#=z$!#cD%7g!#=zXfp!#=z,!#cT%7h!#=z@h!#=z7!&`K1O4S7i!uK'i!uK3j!s=$j!uK&j!uK+k!#==,k!#==3lp!#==&l!sf$l!#==,m!#==&m!#==0n!#==>m!uF&!#==5n!#==8k!#==>S7o!#=@Ei!uy%p!wU,!#=C%!wR&p!#=C'q!#=C%q!#=C=!&2%+!{u,!$u?4>O<S7rf3!v$&!#G4<!&0$$!x40s!x4's!x43t!s=$t!x4&t!#FnW!&0D$!t?0u!t?'u!t?3v!s=$v!t?&v!yM+w!{r%!$w%%7x!{rYwp!{r-!$w7%7y!{rAg!#Fn87r!uL4!%Li&7!%Li27{!s=$!%Li%7!%Li'7!%Li,7!%Li37!%Li'7}!sf$!%Li,7!%Li&7!%Li08!%Li>7!#]S$g!{s6!s^%!{s5j!#F2V7Z!{_4!w?&p!{_'8!u@$IQ8!%M<>!#8i%7s!#8,=f1!w;%!%}@$!w:-82Q1pQ82!w:%82!zyQf!#_3%f!#_2283!s}$!#_2%8!#_2'8!#_2$8!#_2%8!#_2X8!#_2-8!#_2%8!#_2Ai!z_2f!%{G%f!%{F287!u2$7!u2&7!u2+8!zE,88!zE38!%L~'89!sf$!%L~,8!%L~&8!%L~08!%L~>8!%L~$!#Fk6!s^%!zE5l!#7:?8<!#7:Ej!uy%=!zY38!#_t28>!zY&>!#7:D0Q2V!#6q?2!$cw&2WO1S8?!wV1@!vY$@!wV&@!#6\Q2!%j^&2!%j^28A!t#$!$qk%8!$qk'8B!zc%C!yo&C!zcYB!zc/!$8t%8D!#?8Q2V!u4'V!u43E!u4$!$r?%8!$r?'8F!ze-F!ze4G!ze+G!sf$G!ze-H!ze'H!ze1I!ze?Hp!#>y:!s^%8Q!#>K<!#>:4!vT'!y~,J!y~&J!#5YB1Q8?!yu'!#=n7!#>V+!&$\48O<S8KQ1xf!w+2L!v/$!#Y>%8L!#=qR!tB,!%rW49O<Q1xf!%PC,S8MO2S8N!tB$N!tB&N!xH+O!zV%P!yb&P!zVYO!zV/Q!sr&Q!zVAj!zV4ZQ1xf0!vJ1R!u-$!$:A%8!$:A'8!$:A,8!$:A38!$:A'8T!sf$!$:A,8!$:A&8!$:A08!$:A>8!$:A$j!zP7!$:A9m!#67@W!#67Ek!uy%X!{74O!{73Y!{7&Y!#67B;f0f;g01L;S8Z!y^+!&Kh7!#6Z>!wp$<!v\/[O2S8\!vv$\!ws&\!{?R!|:%=!s|/]O2S8^!s|$!%xR%8!%xR'8!%Jj$8!$8?%8!%xRX8!%xR-8!$ov%8a!#>6PQ2WQ4JO2S8b!tz$b!tz&b!tz+c!zm-c!zm4d!zm+d!sf$d!zm-e!zm'e!zm1f!zm?!$hT$!#=~7!s^$8Q!#=P<!#=?5!%v{28g!z-&g!#DrD8\!#Dr:f1!#Dl'cf1!yCNf2!#DN'cf!#E5&S8h!x~%i!x2&i!x~Yh!x~/j!sr&j!x~Ak!x~/f0!#D0'cf0!tl+!#T+,8!#T+38!#T+'8l!x[$!#T+,8!#T+&8!#T+08!#T+>8!#T+$k!xp7!#T+9n!#4_@!#T+Fl!#4_$!#<p4h!yW3!#T+%8!#T+E!&@+/!#;4%Q8[!&XT/8rg01Mh!sM3!#5%-Q8[!&@-'!#5&4!#=^3Q8]!#=_0s!wI$sO1S8!wo%s!xI$S8u!#58J!#=N3Q1xf>!x@/v!#=^-S8w!tA$wO1S8x!tA$!&KI&S8y!{R%z!z^&z!{RYy!{R/{!sr&{!#=MN8r!tr$!$8-%8!$8-'8!#Sf,8!#Sf38!#Sf'8}!sf$!#Sf,8!#Sf&8!#Sf09!#Sf>8!#Sf$!#=66!s^%8Q!#<`<!#<O5y!zn29!#S;%91!#D`EuQ!#D`;!xq,!#\,%Q1xf!#Ka,S92!%n|/93Q1pQ93O1S94f1!z$U!#]>%Q1xf@!t5/5!%oY-S96!t5$6O1S97f2O3S98!yw$99!y'%99!ywX98!yw-9:!sr&:!ywAl!yw1wQ8xf0O3S9;!yi,9;!yi39<!yi'9<!uC$<!yi,9=!wI&9=!yi1>!yi>9=!t\&!yi6>!#6@8o!#6@?9?!#6@EmO2O2S9@!zP3!vh'!zP,A!zP&A!#CyE!#x-%?Q1zO3S9BQ!#p{,!#5F6Q1z!#6&<!wX$!sx&@!sx&CO3S9D!z[H93Q94!se&A!se&EO3S9!%D3$9!%D3%9!%D3X9!%D3-9!$'&%9H!#=UMQ8sQ8tQ9BO3S9!$Up,9!$Up39J!z1+J!yt$J!z1-K!z1'!$%|/S9L!z1?K!t]&!z16L!#4t%!#<u;!#<d49!%B229M!yJ&M!#C=D9D!#C=7!#`{0!xS,!&aS/!wh?!#qU$!wg'!$eJ%9N!wgAm!wg+f0!wX+!#BA$!wW0O!wW+O!wB$O!wW-P!wW'P!wW1Q!wW?P!tM&!wW6Q!~b9p!~bAR!~bFn!~b%S!x>2!vX'!x=,T!x=&T!#A{QBfA!%z`%@Q8xQ9CO4f?Q!#?d19Ug01OY!#@B3!sM/!sd&>!#318!#;3/!t?&AQ94Q9EO4S9Vf@Q!#;52WO1S9X!#3LC!#:~/!t$&BQ97!#3]%B!#3]%YO4fAQ!#;22Z!#3n$!%Dy%9[!#3nXZ!{,/!&vp%9\!#:xK9U!#3`,U!{/4]!{/+]!zr$]!{/-^!{/'^!{/1_!{/?^p!#:k;!s^$8Q!#:=<!#:+5Z!zI3`!zI&`!#AVD9XQ!#AV3f1!xbNFfE!xb&D!y~2!#w@%Q1xfB!v9/a!#^f+O<O1!y=&D!y=&bO4fCQ!sK1S9c!y=%d!xI&d!y=Yc!y=/!']4%9e!y=An!y=-Z!y=-Z!y=4!&Nr'9f!y$$!&Nr,9!&Nr&9!&Nr09!&Nr>9!&Nr$n!y=7!&Nr9q!#5F@!&NrFo!#5F$!&;u3!v['!y|,!&Nr%9k!#A&F92Q!#]y,CfBQ!#3y5!#4h495!zINEfD!zI&C!zI2!#~a%Q1xfA!wE/l!#QR+!zI-C!zI&mO4fBQ!sK1S9n!zI%o!yU&o!zIYn!zI/p!sr&p!#<gJQ9W!zI-W!zI4!%{\'9q!z4$!%{\,9!%{\&9!%{\09!%{\>9!%{\$!#<i7!%{\%!#<;<!#<&3!ut+!yb,!%z{%9t!#4`E7!#4`4Q9a!y>6S9u!yA;GfF!yA&Ef2!xe&E!xe&vO4fDQ1xfC!v=/w!$,8/9x!xt%!$%r%9y!xtYx!xt/!#V=%9z!xtAo!#GF,!{b8f0Q!zy:{!yK-{!yK4|!yK+|!y6$|!yK-}!yK'!'Es/S9~!yK?}!t~&!yK6~!#4n8r!#4n?:!$ITFpO2O2S:1!z24x!z22:!yi$IQ:2!#4nG5!#4n-!#Tw&!#@\0!#4m5l!#<8Y9aQ9bO4S:3!#;S4:!$&A$:!$&A%:!$&AX:!$&A-:!$&A%:6!#;SK!#C}:5Q!#Cp8:7!z;,:7!z;3:8!z;':8Q1pQ:8!z;,:9!z;&:!'Ip/S::!z;>:9!u#&!z;5!s^%8Q!#;U<!#;D4:!$%T2:;!yT&;!#4`B0Q2=!#:D:9l!}a$S:<!}d5:=O!$Cv$!yi2w!yiNHfG!t:&FQ1xfD!v\/>!#5M%FQ1zO3O4S:?fEQ:>f!'D\-:@!z&%!$[|%:A!z&<S:B!z,@@!z,/!$&W%:C!z,6S:D!z0-p!z0,:4!yX%f0!yR2E!yR+E!y=$E!yR-F!yR'!%kX/S:G!yR?F!tI&!yR6G!#4g8s!#4g@H!#4gEqO!$W=5!vU'!z6,I!z6&I!z66S:J!z9'i2R1apB012Rf0f?g01QF!zA0!z16!#4n'!#;~GQ9wQ9vO4S:KfDQ!#;f1:L!yN%!&QD%:M!#4RXL!yK/!#WE%:N!#;fK:=!yH&?!yH2!#WA':O!y3$!#WA,:!#WA&:!#WA0:!#WA>:!#WA$!#;16!s^%8Q!#:[<!#:J4!un'!xd,R!xd&R!#[rD!|8/@!un-S:SO2!#\55:>!#3WMIfH!xn&GQ1xfE!v?/T!#3W%G!#3W'UfFQ:Tf!'Oa-:V!y/%W!x;&W!#3W=X!y2@V!y2/!%<i%:Y!#3W7Z!y5-q!y5%!$NB&c!#xo'!xo+[!xo'[!xo1\!xo?!'MJ$q!xo7\!#398t!#39@]!#39Er!#397V!yS3^!yS&^!#397_O!#]3=FfEQ!#?j'Q:S!#?k+`g01S3!sO9!#3[&Q:S!#i0&!#8l$!#8%7:`!wQ&Q:`!w>$`!wS-a!wS'a!wS1b!wS?ap!#7f;b!}D&!#788!#6>+!$[J&p!#5T2!#5D'!|q&A!|q0c!#5X+dO1Q!#Ko4:T!||NJfI!||&HQ1xfF!uw/e!||&H!||+ffGQ:e!$R,+O<S:g!||%!$WU%:h!||>i!||@gp!||-!$&g%:!$&g6S:k!xR-!$Qo$5!#?z2!#?Q'!vc&B!vc0l!#?e+!'P4':m!vL%!y'$!'P-&:!'P-0:!'P->:!'P-$r!y'7!'P-9u!}XAp!}XFs!}X8!vk&p!}X+!$&_%:!$&_6S:rO!#KT3w!#KT-!zU1!zB,!}0&X!s+$!#5Z5Q:!$4Y':dQ9w!v~+s!v~'!$Wn/S:t!v~?!tZ%!#5X7t!}'&!#5&8!#40+!$hX+:mQ:>O2!|O7e!t`/u!|RDKfJ!|R&IQ1xfG!sd/v!|R&I!|R+wfHQ:v!$[[+O<S:!#UA$:!#UA%:!#UA<S:z!|R@!#UD-:!$'g%:!$'g6S:|!wt-s!|R5IfHQ!#<L'!|R&C!|R0}!#<`+!$&l$0!xJ%;0!xJ&;!$R4/S;1!xJ>;0!tW&!xJ5!s^%!|J5v!|J@;2!|JFt!|J8!#Tu2;3!|J%;3!|J7;4!|J4!wV%:?Q:>O3S;5!#|m-!#4J0!#47&Q:>!#:e'i!s+$!#596!#4Z%;5!w/&6!w/'6!w/17!w/?6p!#4S:!s^%8Q!#3}9!#3'+!#D5&5Q!xh%!ug'UQ:TO3S;8!tn$!#D76v!tu/9!|hDLfK!|h&JQ1xfH!sd/:!|h&J!|h&fIQ;:!$eD+O<S;!&I0$;!&Ip%;!%mn;1S;=!|e?;;p!|e,;!%5F%;!%5F6S;?!w~-tQ1sf!{t&!$[%0S;@!wj=!#Dg$ft!wi7@!{r9w!{rAA!{rFu!{r7!up'p!{r+B!{r&B!{r8CO!#Cp=!#?P+;8!&u],!#3l+!#3Y,;Dg01Td!#4=9!sO'Q!z%%!#z-%!#5r$!#5/4;D!|6'!$-0/S;E!|6?Dp!#4?;!s^$8Q!#3i9!~o,!#Ch7!#8z,!|D%fQ:eO3!v/,S;FQ!#BH'!#6x%D!#6x-;G!#B\';H!#D17;!&~M,S;If0O2S;J!|y@MfL!tg&KQ1xfI!sg/K!|y&K!|y'JQ;K!&,~+O<S;!#T;$;!#T;%;!#T;X;!#T;-;!#T;%;!#T;AuQ1!&|[/!#38,!v~%wQ:v!v~/Q!#<q'!v{&E!v{-!#=&';OQ1o!$V[-S;!%3'>;!%3'$u!yE7!%3'9x!%3'avO2O2S;Q!}j4!#U12;!#U1%;R!#hUF:e!#D#-JQ!zL0!z9,!v#%!#66$!#5K3Q;HQ:u!vM?!$`@$!#596!s^%8Q!#4c9!#3i+!|l'!xT$!|b'!#BO-!x$&3S;SO4S;T!xv%!|<6K!xT/U!#:4$h!|9=NfM!t>&LQ1xf!'&a-;V!tM&L!tM,O4fKQ;V!&7@+O<S;W!|>%X!{J&X!#:9=Y!|A@Wp!|A-!%lO%;!%lO6S;[!wl-v!|D2!~[+f0Q!'/c2JQ!#<[-!vt,\O4S;]!#<f%!|Z&FQ!'-B+S;^!#<z+_Q;I!y#?!&}E$v!|N7I!|N9y!|N4!%5h,S;`!|QFwO!#;:6!vq&p!|N+a!|N&a!#;:7b!|Q4;Sg01VP!zP+!s6$X:f|Q1!$__%1;f|!s0'!s;-Q1uf~!s6$!t3-00!%0]%g01Xkg01YKS;cg01Z7g01ZcS;d!sC%[LS;e!sQ$DO2Q!s<'\5!s-&^!sA$!+eY%2Q!sQ&BQ1C!z4$3!s8'CO2O3O3g01]?O2g01]kQ;cO1!s9$^K!s2$g01^k!s~%_!y:$2O2f!s4$gQ11O1O4g01`E!s2$g01`cS;fg01aGS;g!s;'b2S;hg01bQS;iQ;ig01c1S;jg01cQS;kQ!sQ&Q;hQ!sG$Q!sB$d5S;l!sB;YS;m!te%eDS;n!uF$!}S,og01egS;pg01fNS;q!sF$=O2S;r!u$$g1S;sO7Q!t/9Q!t&$Q;rQ;pQ!t'&gO2S;tO4Q;sO7O7g01gQS;uQ;iO1Q;f!sm9!t+@!tc%Q!u'+vg01h3Q!t3+Q!t++k!t+V!u+%;O2Q!u|$hZ!uH'oO3S;w!t2+!sk@wg01i=Q;v!un+O8O8g01id!s],j!yR$jFf0f2g01k8g01kRS;xg01l2S;yO2Q12Q!s6%Rf0f2O2Q;yO3dg01m>!tv%f1O3O4i2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x1!}F$Vi2W4__x!}T%W!|X%!~Q$!%G0$!'AL%!':|%!'Az$!~p,8!#@_%8Mf3!}K3!~^$V!s+$Wf0Q!'Be$KO2fIf@fAO4i2X7__arith!tf$Xi2Y6__sat5!s6$YO5!#5d%!t^$;J!#9k?!#B~-!#Bo-!#75+zO4S;{!#Bz5!&D1$;!&Dq%;}!#BzX|!#9_-!&D}%;~!#BzZ;S!#9],;T!#Bo5!'@W&!#Bo&<0Q;!%`|><!#ML$!#B`79!#B`Jg!#B`D!#BO5|!#9#1<!$[D%<!$[D@HQ!#=r$!#=/HQ;\!vQ/!#<f'!#<S,<2!#<S@<!tq%!#<S>!#;}9!#;'&!zm,!#Aq%V!#6^+!#An6!#Bz,MQ1x!zo-2S<3!{+&M!{+-<4O4S<5!ve%!$+a%<6!zpI!&D,+!zR?w!w#2!#CR+;z!w#/!|X'!zR&G!zR/!|i&Q;U!w4,!#?B$!'I78O!t2&NQ<4!t2-<5fLQ<3fJ!t2&I!t2/!}y$O<S<7p!#@|%!w{41oQ<3!vp/8!x3$S<9!%PR8{Q!%PR^xO!#Ac5!u[/fN!uH,!#Fl&!%I0$!|&/!%ix%<!%ix>f0!y|,<8!#H_CP!w#-1x!#HJ,2S<!zC&fN!y{/<O4S<=fMQ<;!&Sv+O!+'O$<!#Z~%<>!#5~W!te-QfP!te&OQ1x!{M-2S<?!te&O!te/@O4S<AfNQ<?!&<Z+O<S<!%1=-<!$-X%<C!{NAy!~P$7Q!y'%!~p4<9!#5e3|!#5eV!y7-z!y77<!%/s2<D!xo&D!xo<!v~JRfQ!v~&PQ1x!xP-2S<E!v~&P!#NF/OQ<E!&@V+O<S<!$a5-<!$b%%<G!vxAz!~<2!xT,<<!~</!yw'!~<&J!~</!z0&S<H!}|$!'Y7-<!#7i?!#S?$z!~l6!s^%!#;+4}!xEb{!xE8!$ab2<!%5:%<!%5::!xC'!#91&<E!#91KQQ1x!|8-2S<!#A7&Q!|M/LO4S<M!t\%!#\'%<!&H'I!&9-+!xg?{!xg2!z=,<@!xg/!}y'!xg&K!xg/!~2&!ux$!$r#,!#9>HS!t?&RQ<L!t?/MfPQ<KfN!t?&M!t?/!{S$O<S<O!x|'!#9>7!#=0/!#]H$S<Q!#9>7p+01@!#9A_|O!#9A@SfR!uK,!}g'!#9A4!#]n%<R!#9AD!#3QAT!vy-1x!#3<,2S<S!z&&R!z&/TO4S<UfQQ<S!&H9+!tp'!tl%!%iM%<V!ykA}!~5$OQ<!#b=8<Q!~/3p+01A!~2b~!wGBUfT!v-&SQ1x!|u-2S<W!v-&S!v-/XO4S<YfRQ<W!&4`+!wx5Z!wx&Z!#3'=!v6&~!{b2!t_,<T!{b/!wK'!{b&N!{b/!w\&S<[!{J$!'eR-<!$6&><!$6&$~!#6d6!$6&8p+01B!w[a!|e$!w^BVfU!u}&TQ1x!zQ-2S<]!w^&T!w^/^O4S<_fSQ<]!&9B+!w^5!$ee%<!$ee8Q!#7a2]!tF/a!#7dAUQ1xf!wA0b!tx&U!tx/cO4S<d!t]%!$d#%<e!#7dH!%t,+!|w>!#4d$!yj1!vk,<X!yj/!{/'!yj&O!yj/!{@&!u~$W!#7gRW!t?&VQ<c!t?/dfTQ<bfR!t?&Q!t?/!w{$!wy%!y|&!#7g7b!tZ18S<f!#7d;D!#7d^p+01A!zfBWfV!uK,!z7'!z55!%=m%<g!#7g@!x/,A!vn2V!yz+<^!vn/!{X'!vn&P!vn/!{i&Q<a!#6o8f!~:7E!~:eC!vRBYfX!uD&WQ1x!|'-2S<h!|@&W!|@/iO4S<jfVQ<h!&&J+!w'5!$i{%<k!~:=!#5W3!te-!tc-!tQ$V!tQ/l!#mC3VQ1x!#41,2S<mQ<lO4fUQ<mf!%M\%fR!wW/!y5$!{G,C!{G:m!{G2!wm7F!wmeD!wmBZfY!ua&XQ1x!v,-2S<n!vB&X!vB/oO4S<pfWQ<n!&/;+!wm5!$<O%<!$<O6Q!#7#2n!tD/r!#7#AYQ1x!yP-2S<s!tv&Y!tv/tO4S<u!t[%v!#7#%v!#RbSfZ!sh%!'dp%<w!#7;CD!z/2!v},<i!~2/!{P'!yY&S!yY/!{a&!v:$h!#7;R[!t?&ZQ<t!t?/ufXQ<sfV!t?&U!t?/!x5$!zr,F!zr:s!zr3!#78:H!#78bE!zuB[fZ!uH,!zF'!zD5x!zD&x!#GyA!#38>Z!z6+<o!vn/!{j'!vn&T!vn/!{{-!#6m%!#BX4r!~U<H!~UeG!v^B]f\!uM&[Q1x!|H-2S<y!{a&[!|],O4fZQ<y!&&9+!w15!'2k%<!'2k6Q!&6o+!~O%y!t>,!~L+S<{!~O9\Q1xfZ!tp/|!tp&\!~O/}O4S<~!t[$=!sz$KQ=0!~OU]!sh%1!sh&1!$#b6=2!~R1G!yI2!vz-!#3K$!tv-=3!#9[3ZQ1x!#6c,2S=4Q=3O4fYQ=4f!$yo%fV!yw/!{X$!#3$$=4!#3$1S=5!#3'C^!tI&]Q<}!{;/~f[Q<|fY!tB&X!tB/!xi$!{;,I!#3'9|!#3'6S=6!#3-6K!#3-PS=7!{Q5H!{QB^f]!uN,!{$'O<S=!%DB2=9!{%%=9!$%O6=:O2S=;O2S=<O2Q11Q<{!$MU+=8f1O2Q7^f?!&3b%=0!$Ff-!tS8!&6T&Z2HhpB012Z!s+$1Q7RQ=2Q=<!z`'!$o;$2Q!u%'!$nd&!zu-0f2O3S=!&Qp%==!zu+012EQ7_f]g01m]!v4C!&6e4=5Q=;f5!s1$7Q=:!yn&!x>&E!yt8`!yt&_!tk&^!{f/>!{f4^Q1x!~&-2S=?Q=>O4f]Q=?f[!zJ&Z!zJ/!u%$!zJ,K!zJ9=!#]%18Q15!#8;-f0!#6}6O!#6}R!vK$:f5!+8y+3f2O4f1O6!+8x+!tO$3O!z|$!+8u14f3O4!tO-L!tO$K!sA$!sO+!sJ%!ta7f0f1O1i2[4OK23pB212[i2\2N!ye%\i2]2E!x@%]!s+$!u#%<f0O4!s$%i2^3LEN!s=$^!s+$[!{+%n211100001012!s/$00i2_1H!sK$_i2`3OK!$$$$`!sX=!sS'a3RDL!s3$a!sSEb3RHP!s3$b!tZ?c4REST!uk$c!s+wi2d4RHM!vQ%di2e4LHP!s4%ei2f2E!s2%fi2g2E3!s2$g!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!w'%I!s+$J!s+$K!s+$!va%!&CU$!wz%O!s+$P!x;%!s2$ci2h3RF!t/%h!w4Ei3RD!w4%i!sSEj2P!ye%j!sR'0!sR<k3_H!y7%k!sSEl3_H!s3%l!sSEm2_!v@%m!y6?n4SAFE!x:$n!s+;i2o2E!#6%$oi2p2E!u#%pi2q3mc!s?%qi2r3MC!s3%ri2s3SL!s3%si2t3O!s3&ti2u3B!sM&ui2v3DP!s3%vi2w3HM!s3%wi2x3H!sZ&xi2y3H!sM&yi2z3D!s@&zi2{3F!st&{!s+$8i2|3MC!tp%|i2}3SL!s3%}i2~3O!s3&~i303B!sM%30i313DP!s3%1i323HM!s3%2i333H!sZ%33i343H!sM&4i353D!s@&5i363F!st&!#8p$no").
Qed.

(* [comment removed for export] *)
Lemma build_tree_flat :
  forall FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1 mc1 FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 MC2 mc2
         FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3 FC4 DL4 HP4 HL4 HM4 DP4 BC4 OL4 SL4 MC4,
  build_tree_loop1 (Z.to_nat E) btX0 t E 0 (-1) = (bt_upd s t FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1, mc1) ->
  build_tree_loop2 2 (bt_upd s t FC1 DL1 HP1 HL1 HM1 DP1 BC1 OL1 SL1 MC1) t mc1 = (bt_upd s t FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 MC2, mc2) ->
  build_tree_loop3 (Z.to_nat (HL2 / 2)) (bt_upd s t FC2 DL2 HP2 HL2 HM2 DP2 BC2 OL2 SL2 mc2) t (HL2 / 2) = bt_upd s t FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3 ->
  build_tree_loop4 573 (bt_upd s t FC3 DL3 HP3 HL3 HM3 DP3 BC3 OL3 SL3 MC3) t E = bt_upd s t FC4 DL4 HP4 HL4 HM4 DP4 BC4 OL4 SL4 MC4 ->
  build_tree s t = gen_codes (gen_bitlen (bt_upd s t FC4 DL4 (arr_set HP4 (HM4 - 1) (arr_get HP4 1)) HL4 (HM4 - 1) DP4 BC4 OL4 SL4 MC4) t) t mc2.
Proof.
  intros until MC4. intros E1 E2 E3 E4.
  unfold build_tree. cbv zeta. rewrite btX0_eq, E1, E2. rewrite bt_set_max_code, bt_heap_len, E3, E4.
  rewrite bt_heap_max, bt_set_heap_max, bt_heap_max, bt_heap_get, bt_heap_set. unfold SMALLEST. reflexivity.
Qed.
End Flat.

(* [comment removed for export] *)
(* [comment removed for export] *)

Definition STP (t : tree_id) : Z := match t with TL => 0x11e10 | TD => 0x12290 | TB => 0 end.
Definition XP (t : tree_id) : Z := match t with TL => 0x12308 | TD => 0x1237c | TB => 0x123f4 end.
Definition SDA (t : tree_id) : Z := match t with TL => 0x29370 | TD => 0x29390 | TB => 0x293b0 end.
Definition sd_cells (t : tree_id) : list cell :=
  [C8 (wz (STP t)); C8 (wz (XP t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t))].

Lemma SDA_range : forall t, 0x29370 <= SDA t <= 0x293b0. Proof. destruct t; cbn; lia. Qed.
Lemma STP_range : forall t, 0 <= STP t < 2 ^ 32. Proof. destruct t; cbn; lia. Qed.
Lemma XP_range : forall t, 0 <= XP t < 2 ^ 32. Proof. destruct t; cbn; lia. Qed.

Ltac relro_cells A cs n :=
  let RC := fresh "RC" in intros m RC; unfold relro_clean, RELRO_LO, RELRO_HI in RC;
  apply (InitMem.rw_cells_recast psegs m A [CB n (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 psegs m A (cells_bytes cs));
    [ intros a Ha; apply RC; change (Z.of_nat (length (cells_bytes cs))) with (Z.of_nat n) in Ha; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with (Z.of_nat n); lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].

Lemma sdesc_relro_l : forall m, relro_clean m -> rw_cells psegs m 0x29370 [C8 (wz 0x11e10); C8 (wz 0x12308); C4 (wz 257); C4 (wz 286); C4 (wz 15)].
Proof. relro_cells 0x29370 [C8 (wz 0x11e10); C8 (wz 0x12308); C4 (wz 257); C4 (wz 286); C4 (wz 15)] 28%nat. Qed.
Lemma sdesc_relro_d : forall m, relro_clean m -> rw_cells psegs m 0x29390 [C8 (wz 0x12290); C8 (wz 0x1237c); C4 (wz 0); C4 (wz 30); C4 (wz 15)].
Proof. relro_cells 0x29390 [C8 (wz 0x12290); C8 (wz 0x1237c); C4 (wz 0); C4 (wz 30); C4 (wz 15)] 28%nat. Qed.
Lemma sdesc_relro_bl : forall m, relro_clean m -> rw_cells psegs m 0x293b0 [C8 (wz 0); C8 (wz 0x123f4); C4 (wz 0); C4 (wz 19); C4 (wz 7)].
Proof. relro_cells 0x293b0 [C8 (wz 0); C8 (wz 0x123f4); C4 (wz 0); C4 (wz 19); C4 (wz 7)] 28%nat. Qed.

Lemma sdesc_relro : forall t m, relro_clean m -> rw_cells psegs m (SDA t) (sd_cells t).
Proof.
  intros t m RC. destruct t; cbn [SDA sd_cells STP XP sd_extra_base sd_elems sd_max_length]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS;
    [apply sdesc_relro_l| apply sdesc_relro_d| apply sdesc_relro_bl]; exact RC.
Qed.

(* [comment removed for export] *)
Lemma rod_extra_blbits : forall m, mem_inv psegs m -> bytes_at psegs m 0x123f4 (u32s (av32 extra_blbits_a 19)).
Proof. intros m MI. apply ro_bytes_at; [exact MI| lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity]. Qed.

Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. ltac2:(KReplay.run1z (kr_t_Z_tr_bt19p ()) [] "##<\p%1p'2g0036S10g00GGS11g00GbS12g00;ZS13f0O2g00H>S14f0g00MDS15g00MbS16Q!s%-g00W3!s1+<VS17O1O1S18O1!s$/S19O2O2g01oIQ10g0214S1:g021RS1;Q13g00J<S1<!sD&oS1=f0O3S1>O2g023^S1?Q1>Q15!tK'!t1&S1@O2O2i201ipB0120S1AQ19g01k8g01kRS1Bg01l2S1CO2S1Dg003TS1EQ1Bg024;Q10Q1Ag024WQ19O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA':!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1000S1H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g026;!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wb$Q!w]$Q1=f3O3S1JO2S1KQ1?Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%?Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq/\!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4?!uM04!uM1RQ14!uM1?!uM0S!uM'SQ14!uM27<!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g01]kg01YKS1UO1g01^KQ!s0&_IQ10f1O2g01`EQ10!s<$`cS1Vg01aGS1W!s;'b2S1Xg01bQS1YQ1Yg01c1S1Zg01d5S1[Q!sQ&Q1XQ!sG$Q!sB%YS1\!tT%fN!t{$7O2S1]g01i=g01eDS1^!s>$@O2O4g01g1S1_O7S1`g01gQS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$egQ1]O4Q!t+%bQ!t#&g01cQ!sj9bQ1`O7O8O8g01id!sK,Z!sw$jFf0f2Q1D!xi%g01lRf0f2!xk&dg01m>!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$!{-&!{+0!s/&!sX1212<i2=1H!s]$=!{C%o").
Qed.
Lemma static_dtree_dl_range : forall n, 0 <= n < 30 -> 0 <= arr_get static_dtree_dl n < 16.
Proof. intros n H. ztab_tac 30 (fun i => (0 <=? arr_get static_dtree_dl i) && (arr_get static_dtree_dl i <? 16)) H. lia. Qed.
Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= arr_get extra_blbits_a c < 16.
Proof. intros c H. ztab_tac 19 (fun i => (0 <=? arr_get extra_blbits_a i) && (arr_get extra_blbits_a i <? 16)) H. lia. Qed.

Lemma stree_view_of : forall t, stree_view t (STP t).
Proof.
  intros [| |]; cbn [STP].
  - right. split; [lia|]. split; [reflexivity|]. intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * node + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_LTREE; f_equal; lia].
    + cbn [stree_Len]. apply static_ltree_dl_range. lia.
  - right. split; [lia|]. split; [reflexivity|]. intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * node + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_DTREE; f_equal; lia].
    + cbn [stree_Len]. apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.

Lemma stree_view_n_of : forall t, stree_view_n t (STP t).
Proof.
  intros [| |]; cbn [STP]; unfold stree_view_n; cbn [sd_elems stree_has stree_Len]; unfold L_CODES, D_CODES.
  - right. split; [lia|]. split; [reflexivity|]. intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * n + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_LTREE; f_equal; lia].
    + apply static_ltree_dl_range. lia.
  - right. split; [lia|]. split; [reflexivity|]. intros mm n MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * n + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| unfold Z_STATIC_DTREE; f_equal; lia].
    + apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.

Lemma xbits_view_of : forall t, xbits_view t (XP t).
Proof.
  intros [| |]; unfold xbits_view; cbn [XP sd_extra_base sd_elems sd_extra_bits]; unfold LITERALS, L_CODES, D_CODES, BL_CODES; intros mm n MI Hn; split.
  - apply (u32ro_read mm Z_EXTRA_LBITS (av32 extra_lbits_a 29) (n - (256 + 1))); [apply rod_extra_lbits; exact MI| apply av32_nth; lia| lia| unfold Z_EXTRA_LBITS; f_equal; lia].
  - pose proof (extra_lbits_facts (n - (256 + 1)) ltac:(lia)). lia.
  - apply (u32ro_read mm Z_EXTRA_DBITS (av32 extra_dbits_a 30) (n - 0)); [apply rod_extra_dbits; exact MI| apply av32_nth; lia| lia| unfold Z_EXTRA_DBITS; f_equal; lia].
  - pose proof (extra_dbits_facts (n - 0) ltac:(lia)). lia.
  - apply (u32ro_read mm 0x123f4 (av32 extra_blbits_a 19) (n - 0)); [apply rod_extra_blbits; exact MI| apply av32_nth; lia| lia| f_equal; lia].
  - apply extra_blbits_range. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rw_cells_app_iff : forall m A l1 l2,
  rw_cells psegs m A (l1 ++ l2) <-> rw_cells psegs m A l1 /\ rw_cells psegs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add. split.
  - intros (([W1 W2] & BY) & WR).
    rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
    apply wr_at_app in WR; [| lia| lia]. destruct WR as [R1 R2].
    split; (split; [split|]); assumption.
  - intros (([W1 B1] & R1) & ([W2 B2] & R2)). split; [split; [split; assumption|]|].
    + apply bytes_at_app. rewrite (cells_bytes_length l1 W1). split; assumption.
    + apply wr_at_app; [lia| lia|]. split; assumption.
Qed.

Lemma rw_cells_split2 : forall m A l1 l2 B, rw_cells psegs m A (l1 ++ l2) -> B = A + Z.of_nat (cells_size l1) ->
  rw_cells psegs m A l1 /\ rw_cells psegs m B l2.
Proof. intros m A l1 l2 B H ->. apply rw_cells_app_iff. exact H. Qed.
Lemma rw_cells_join2 : forall m A l1 l2 B, rw_cells psegs m A l1 -> rw_cells psegs m B l2 -> B = A + Z.of_nat (cells_size l1) ->
  rw_cells psegs m A (l1 ++ l2).
Proof. intros m A l1 l2 B H1 H2 ->. apply rw_cells_app_iff. split; assumption. Qed.
