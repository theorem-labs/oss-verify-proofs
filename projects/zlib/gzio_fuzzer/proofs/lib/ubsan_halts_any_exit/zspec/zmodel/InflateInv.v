(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateInv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 of its 293 lines of code are new or changed and 70 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.zspec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInvW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateInv () := KReplay.lz_vm "##g$I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit5zspec6zmodel<InflateState=i!s3%_state00!t5z5icall!t,~regs00K47Corelib4Init5Logic3and01I!sA<0C!tcl:!tc&Inv5SRNGq!tD82eq00!s@,7Numbers7BinNums1Z!tao6ZIface7arr_lenC!wGy8ic_input!t-z9ic_outbuf!t/|s_window!wy9or!yt/!wy61C56Stdlib6ZArith6BinInt1Z3pow!sa@2!sD=8positive!sKI3!xM|s_wbitsC!|T8iff!vT29Datatypes6option!{9o4Prog3blk!udz=!xz+_blkK!uPC2!w;~wsize!yp<2le!tJz:ic_next_i!#38z;ic_avail_in!|I=add!tN~!uX$o!#4c{<!uY+!t2}7ir!u=$!t,~hav!y}{6ir_p!v:~r_lef!t,{5ir!|,}6ir!yL$!|$<sub!vU~bits!#3}=!z,~_hol!~Rn!#A5-get!#3S}total!y#}<!t1+!#3S|8ic_adler!z5=opp!#?oF1!u|~data_type!y<t6wrap64!#@s77and_ind!sC86or_indK!#Di:1!s@<!#>{z3w_sK!t%y2iw!xN|3w_c!t%}r!t%m!#OP-LRNGqC;!t%v:LRNGstruct4CINV!t3~!t3%R!t3~!t3+W!t3~!t3'5CROSS!t4~!t4$9!xi$_iff!ypx;rep_ok_of_!#>'z8lenfix_a!#LU;4list01I4!#8a%9micromega:ZM!s1';!#8v$!tf$!#X&-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!#;A:eq!#__3!t\-bool!#`B3!sF31!tZA=!tZ0C!yQ<4find!}[x9rep_rootb!t,x8no_linkb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Section LRNGcopy.
  Variables (NI NO WN TOT0 : Z).
End LRNGcopy.

Definition ARRB (lens work codes : arr) : Prop :=
  (forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 2 ^ 16)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get work i < 2 ^ 16)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get codes i < 2 ^ 32).

Definition SRNGq (s : inflate_state) : Prop :=
  HEAD <= is_mode s <= SYNC
  /\ - 2 ^ 31 <= is_last s < 2 ^ 31 /\ 0 <= is_wrap s < 16 /\ - 2 ^ 31 <= is_havedict s < 2 ^ 31
  /\ - 2 ^ 31 <= is_flags s < 2 ^ 31 /\ 0 <= is_dmax s < 2 ^ 32 /\ 0 <= is_check s < 2 ^ 64 /\ 0 <= is_total s < 2 ^ 64
  /\ (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) /\ 0 <= is_wsize s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32 /\ 0 <= is_wnext s < 2 ^ 32
  /\ 0 <= is_hold s < 2 ^ 64 /\ 0 <= is_bits s < 2 ^ 32
  /\ 0 <= is_length s < 2 ^ 32 /\ 0 <= is_offset s < 2 ^ 32 /\ 0 <= is_extra s < 2 ^ 32
  /\ match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ 0 <= is_lenbits s < 2 ^ 32 /\ 0 <= is_distbits s < 2 ^ 32
  /\ 0 <= is_ncode s < 2 ^ 32 /\ 0 <= is_nlen s < 2 ^ 32 /\ 0 <= is_ndist s < 2 ^ 32 /\ 0 <= is_have s < 2 ^ 32
  /\ 0 <= is_next s <= 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s)
  /\ is_sane s = 1 /\ - 2 ^ 31 <= is_back s < 2 ^ 31 /\ 0 <= is_was s < 2 ^ 32 /\ is_head s = 0
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s)
  /\ (is_window_blk s <> None -> arr_len (is_window s) = 2 ^ is_wbits s).

Lemma ARRB_lens_set : forall lens work codes j v, ARRB lens work codes -> 0 <= v < 2 ^ 16 -> ARRB (arr_set lens j v) work codes.
Proof.
  intros lens work codes j v (A & B & C) Hv. split; [| split; [exact B | exact C]].
  intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Hv | exact (A i Hi)].
Qed.

Section LRNGmine.
  Variables (NI NO WN TOT0 : Z).
  Definition LRNGq (w : iw) : Prop :=
    let s := w_s w in let c := w_c w in let r := w_r w in
    SRNGq s
    /\ arr_len (ic_input c) = NI /\ arr_len (ic_outbuf c) = NO /\ arr_len (is_window s) = WN
    /\ (WN = 0 \/ WN = 2 ^ is_wbits s) /\ (WN = 0 <-> is_window_blk s = None) /\ (is_wsize s = 0 \/ is_wsize s = WN)
    /\ 0 <= ic_next_in c /\ 0 <= ic_avail_in c /\ ic_next_in c + ic_avail_in c = NI
    /\ 0 <= ic_next_out c /\ 0 <= ic_avail_out c /\ ic_next_out c + ic_avail_out c = NO
    /\ 0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = NI
    /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r = NO
    /\ ir_in r = NI /\ ir_left r <= ir_out r <= NO /\ ir_out r - ir_left r <= ir_put r
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256)
    /\ (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256)
    /\ 0 <= ic_total_in c < 2 ^ 64 /\ 0 <= ic_total_out c < 2 ^ 64 /\ 0 <= ic_adler c < 2 ^ 64
    /\ - 2 ^ 31 <= ic_data_type c < 2 ^ 31
    /\ wrap64 (ic_total_out c + (ir_out r - ir_left r)) = wrap64 (TOT0 + ir_put r).
End LRNGmine.


Section LRNGstruct.
  Variables (NI NO WN TOT0 : Z).
  Definition CINV (c : icall) : Prop :=
    arr_len (ic_input c) = NI /\ arr_len (ic_outbuf c) = NO
    /\ 0 <= ic_next_in c /\ 0 <= ic_avail_in c /\ ic_next_in c + ic_avail_in c = NI
    /\ 0 <= ic_next_out c /\ 0 <= ic_avail_out c /\ ic_next_out c + ic_avail_out c = NO
    /\ (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256)
    /\ (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256)
    /\ 0 <= ic_total_in c < 2 ^ 64 /\ 0 <= ic_total_out c < 2 ^ 64 /\ 0 <= ic_adler c < 2 ^ 64
    /\ - 2 ^ 31 <= ic_data_type c < 2 ^ 31.
  Definition RINV (r : iregs) : Prop :=
    0 <= ir_next r /\ 0 <= ir_have r /\ ir_next r + ir_have r = NI
    /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r = NO
    /\ ir_in r = NI /\ ir_left r <= ir_out r <= NO /\ ir_out r - ir_left r <= ir_put r
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r.
  Definition WINV (s : inflate_state) : Prop :=
    arr_len (is_window s) = WN
    /\ (WN = 0 \/ WN = 2 ^ is_wbits s) /\ (WN = 0 <-> is_window_blk s = None) /\ (is_wsize s = 0 \/ is_wsize s = WN).
  Definition CROSS (c : icall) (r : iregs) : Prop :=
    wrap64 (ic_total_out c + (ir_out r - ir_left r)) = wrap64 (TOT0 + ir_put r).

  Lemma LRNGq_iff : forall s c r,
    LRNGq NI NO WN TOT0 (mkW s c r) <-> SRNGq s /\ CINV c /\ RINV r /\ WINV s /\ CROSS c r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInv ()) [] "#2r;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2g0000g001Wg0036g004US10g0050S11g005KS12f2O1Q!s5$6fS13g007@S14g007^S15Q!s1$97S16f1O1O2p,2NIO3S17Q11Q13Q14Q!sM':WS18!sM,OO3S19!sM5<8S1:f2!sM&WNO3S1;!tR%=YS1<!sU%!sA$g00>3S1=O3S1>!s>2QS1?g00>nS1@g00?LS1Ag00@1S1BO1O1S1Cg00@VS1D!t;%O3O2S1E!t8%B6S1FQ!s{$g00BOS1Gg00C1S1HO1g00DDS1If2!s2$EiS1JQ1HO1!si%K!uJ$!tv&g00FKS1L!vg%=O3!ud'!s8$!uW&O2S1M!tG%GkS1NQ1=g00HGS1O!vN%S1P!s{$!s@&IiS1Q!s@'R!va+g00KLS1SQ!s]%Q!sJ'!w[+T!sk/KiS1U!sk'V!s@/MLS1W!s@'X!wh-SQ!sX%Q!sE'!x6+Y!sf/O0S1Zf0!sf%[!s@/POS1\!s@']!t$1!sX$Q!sE'!u&+^!sf/QnS1_!sf'`!s@/SLS1a!s@'b!t$1!sX$Q!sE'!u&+c!vW/TkS1df0!wY$!tG%e!sE$!t0%!sa$g00VHS1f!sm%!s>$f!sX'OO2O2S1g!sW%g00WfS1h!sG&!tI+S1iQ!u6,j!t/-=g00XCS1k!sC%g00YbS1lQ!s7%Q1@Q1A!s%4!{-$!s$'S1mO1S1n!tW%o!t&2Z>S1p!u/'lQ!s2%Q1?Q1C!t2&O2!s`%q!s]$4!sc+f0O2S1rQ1lf0!v:%!sM$s!t+/[]S1t!s[$6f3O1f1O3S1u!t9&u!u4-m!tz'vO2O2pB1000i201ipB1120S1w!tL-!tB,!v|&x!tB+Q!t=&8!t=,y!t=&yQ!t'/!s~'z!v-2]6S1{!{&%!s\$!s2$!v-'nO2S1|!tB%}!s_2^YS1~!s_-!s2$Q!sT&20!sT2`=S21!sT,!s2%!sT+2!sT+g00a]!tM'@g00b:S23Q!s%+!xY02S24O1S25g00b_S26!t/-!s2$Q24!t/%7!{E+dCS28!{s$!u#&iO2O1Q!s:$p,4TOT0!zX+O1O3S29!y#%!s$YS2:!uO$2f3O1!u\'!#84+Q16!#8/'!|{$2;!sH48!sH,OO3S2<!xk-O!sB%S2=!s;-Q!s;'>!sr-S!sS&!sE+!t@+?!sa-U!sa'@!s;-W!s;'A!sv1!sS$!sE+!tn+B!sL$4Q!|$-!zd'6f4!zd&2C!wn&C!zd72D!sj'!{P7!sj+E!sj&E!sj8F!yk+!sd${!tu%!{K&2!z<-G!sO1~!sO-~!sO0H!sO021!sO,!s2%!sO+I!sL&25Q26!sL-!s2$!zS+JO!yM<!t`1Z!#9y%2K!s;-\!s;'L!w\1!sS$!sE+!xT+M!sa-_!sa'N!s;-a!s;'O!sv1!sS$!sE+!xT+P!sL-df1!#8}+2Q!u3-!s\$Q1f!}O'N!s2&!#4z+2R!sR'h!sB&!tY-S!tz-T!v21kf!#4%+!s2$Q!#8@%2U!sL-p!sL-!s2$!#88+!s?$!sX%V!wI?!}A/:f3O!#Bl,2W!sH$<Q!#BR/!t1'D!sS%O3O2S2!#>{$!#B#%Q1GQ1HO1Q1I!~u%!#Ak,2Y!#Ah'Q1L!sE%!#Ac/3!#Ac-2Z!t{'!sE$!#50'!y}$S!#507!un%!|N$[!uw'\O2S2]!|M%!tw$!#Fm&!s%$!#F@$!#Ew$!xe%!wz%!wX%!#Ag$!uV%!#A3$!#:Y$!#9_$}Q11Q!#8\$22Q27!w07!w61!#A]$!#AI$!#A%$!#@m$!#@Y$!#@9$!#?x$!#?J$!#>{$oQ1q!s|?!#6U$E!s+$KQ1M!sD&!#8'+S2!t;%!#7O'!#70$!#6l$!xW%!x3%2!u[$2Z!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!}k$!}\%!}<%!},%!|v%!|V%!|B%!{q%!{O%!{+%2!v{$!#5d$!#4~$!#4[$!#48$!#3m$2JQ!x7'!s$WS2_O2S2`!xk&2:g00e[S2a!v%'2_Q2]!#:_-!#:\03!#3l/b!sH48!sH,OO3S2c!sH4:f4!|c0d!sH$!|c<4!|c,!xu%!|c64!|c3f!sz'!|T'4!|f44!|f0!#F>%!#<S%!u9$S2h!s;-Q!s;'i!uG-S!sS&!sE+!v7+j!sa-U!sa'k!s;-W!s;'l!sv1!sS$!sE+!ve+m!sa-Z!#=6&n!s;-\!s;'o!sv1!sS$!sE+!tn+p!sa-_!sa'q!s;-a!s;'r!sv1!sS$!sE+!tn+s!sL-df2!#8m,t!s@$!#8m&!sc$f!#;i&N!s2&!#8m,u!sR'h!sB&!tY-v!tz-w!s}-=Q1kf!#=[+!s2$!#8m'x!sO1p!sO-!s2$!#8p+!s?$!s[%y!sX$!#@b95!#?v&z!#=}%z!#?v7{!sj'!#@b6!sj+|!sj&|!sj8!#HS/Q1{!y+%!#@b%!y?$!#?h%~!sO1~!sO-~!sO/3!#Hw/Q21!sO,!s2%!sO+!#8]'!#@e&!sO,!s2$!#@e&3!#:'3!sC$v!#:'7!w%%1O3S33O2!s$[Q2a!#4E24!{D/3!#M]$!#4E04!zn/35!sH4:f5O!#4E,36!sH$!#4E;!sS$O3O2S3!#;v$!#4E55!#4E138!sz'!#43&5!#4E35!#4E-39!xB-O!u9%S3:!s;-Q!s;'!#Jf-S!sS&!sE+!v7+!#Jj-U!sa'!#Jj-W!s;'!#Jj1!sS$!sE+!ve+!#Jj-Z!#5$%3!#Jj-\!s;'!#Jj1!sS$!sE+!tn+B!sa-_!sa'C!s;-a!s;'D!sv1!sS$!sE+!tn+E!sL-df3!#4E+3!#JL-!s\$Q1f!{I'N!s2&!#4E+3G!sR'h!sB&!tY-H!tz-I!s}-=Q1kf!}>,!s2$!#4E&3J!sO1p!sO-!s2$!#4E+!s?$!s[%!#J-$!#4E96!#3Y%3L!sn%3L!#3Y63M!sj'!#4E6!sj+N!sj&N!sj8O!u31{!y+%!#4E%4!#3K,P!sO1~!sO-~!sO0!#Jc-=Q21!sO,!s2%!sO+R!sO,!#4E$!sO,!s2$!#4E'S!#4E24O1Q3H!#4E7!w%%!uo$TO2!s$YS3!#KO$2!~3%!s%$!#47$!#3s$!}m%!}^%!}>%!}/%!|x%!|X%!wc%!v}%!vZ%!v7%3RQ3S!tI?V!t?'!}2$!|{%!|[%!|L%!|=%!{u%!{a%!{8%!zn%3JQ3K!t#7!s|'6!s+$7!s+$8Q3!#Gk%Q!vK%S3W!s4%!#6t65!}E-!sE4:f6O!#6q-!#Js$!#6q;!sS$!#5n$!#K?$!#6q56!#6q2Z!sz'!#6_&6!#6q36!#6q/!#f5+Q1O!u6%!s8-Q!s8-!#6k,!xa$Q!ud,I!ud&!#6h&!sm3W!sm7!sM$!sB+!vS/!#6_&!#7B%\!s;-\!s;'!#g{3!|D$\f!#8O0!#g{+Q1_!sa'_!s;-a!s;'`!sv1!sS$!sE+!#6_'a!sL-df4!#6_,!#J9$!s~%!s\$Q1f!}c'N!s2&!#6_,c!sR'h!sB&!tY-d!tz-!#hk-=Q1kf!#3X+!s2$!#6_'f!sO1p!sO-!s2$!#6_+!s?$!s[%!#I}$!#6_97!#5s&h!#5s%h!#5s5!sg'!#6\6!sg+i!sg&i!sg;!sa+{!y?'l!s2&!#5_%!sL1~!sL-~!sL;21!sL,!s2%!sL4!#6P$!sL,!s2$!#6P%!#6M25O1Q3d!#6M7!vo%!u`$jO2!s$Y!#Cj38!#33'!z8%!#Mc$!#3U07O!#3U-!#Mp$!#3U;!sS$!~R%!#Mt$!#3U57!#3U2n!sz'!#3C&7!#3U37!#3U/o!wm-O!u9%S3!#N<-Q!s;'q!uG-S!sS&!sE+!|e+r!sa-U!sa'!zl/W!s;'t!sv1!sS$!sE+!ve+u!sa-Z!xi%S3v!s;-\!s;'w!sv1!sS$!sE+!tn+!{^/_!sa'y!s;-a!s;'z!sv1!sS$!sE+!tn+{!sL-df5!#3g,|!s@$!s~%!s\$Q1f!zz'N!s2&!#3g,}!sR'h!sB&!tY-~!tz,4!}72kf!|i,!s2$!#3g&41!sO1p!sO-!s2$!#3g+!s?$!s[%!|{%!#3g98!~~&43!sn%43!#B\644!sj'!#3j6!sj+5!sj&5!sj86!u31{!y+%!#3m%6!~y+S47!sO1~!sO-~!sO08!sO021!sO,!s2%!sO+9!sO,!#3v$!sO,!s2$!#CH&4:!#3y26O1Q3~!#3y7!w%%!uo$;O2!s$WS4!#M3$2!~1%!s%%!#3e-6!}@14!#CD$k!s+$!~/$!}x%!}X%!}I%!}:%!|r%!w}%!w?%!vt%!vQ%49Q4:!tc=>!#7F'!}L%!}=%!|u%!|f%!|W%!|7%!{{%!{R%!{0%41Q4!t%8!s|'l!s+$m!s+$nQ3o!sD&!ve,Q!#6i78O!#6i+!sE$!#6f;!sP$O3!t@&!#6c58!#6c0!st'!#6N&8!#6`38!#6`,Q!zZ,O!#7y$S4!#QL-Q!s;'@!u;-S!sS&!sE+!xC+A!sa-U!sa'!#QL-W!s;'C!sv1!sS$!sE+!#4m&4D!sa-Z!{P'!s8+\!s8-!#6W,!|<$\!z,0!s[-_!sm4a!sm7!sM$!sB+p!#HQ3df6!#6K'!s=$!su%!sV$Q1f!sy'N!s2&!#6H'!sO'h!s?&!t1+S4E!tk1!tn+kf!#3;+!s2$!#6B%!sL1p!sL-!s2$!#6?+!s?$!sX+!#6<99!#5P&F!sk%4F!#5P7G!sj'!#6<6!sj+H!sj&H!sj8!#U<1{!xc%!#6<%7!#5B,!#U<1~!sO-~!sO0K!sO021!sO,!s2%!sO+L!sO,!#6<$!sO,!s2$!#6<'M!#6<27O1Q4E!#6<7!v~%!}4$!s$W!#C23:f9O!#Bh,4!#yn$!#3$;!sS$O3O2S4!#VX$!#3'59!#3'0S4P!sz'!~t'9!#3-39!#Bh-4Q!wO-O!#4D$S4R!s;-Q!s;'S!s;$!#31,8!#31$!#5J&!#31$!$8b+Q1U!sa'!#z'-W!s;'V!sv1!sS$!sE+!#31'W!sa-Z!#3l&X!s;-\!s;'Y!sv1!sS$!sE+!tn+Z!sa-_!sa'!#R<-a!s;'\!sv1!sS$!sE+!tn+!#Po-df7!#Bh+4!#Pc$!s~%!s\$Q1f!zV'N!s2&!#Bh+4!#P}'h!sB&!tY-`!tz-a!s}-=Q1kf!|K,!s2$!#Bh'b!sO1p!sO-!s2$!#3O+!s?$!s[%!#Q#$!#3R9:!~f'd!~f&d!~f8e!sj'!#3R6!sj+f!sj&f!sj8g!u31{!y+%!#3R%8!~X-h!sO1~!sO-~!sO0i!sO021!sO,!s2%!sO+!$<6,!#3R$!sO,!s2$!#3R'k!#3R28O1Q4`!#3R7!w%%!uo$lO2!s$US4!#NL$2!~/%!s%%!#3c-6!}>2n!sH48!|h2oQ11Q!~I%!~:%!}r%!}c%!}T%!}4%!x?%!wY%!w6%!vk%4jQ4k!u%=!tt&!}c%!}T%!}4%!|}%!|n%!|N%!|:%!{i%!{G%4bQ4c!s|7S4p!t#'N!s+$O!s+$PQ4Q!tE&4lO2S4!$%>%Q!#6dB:O!#6d'!#PS$!#6d5:!#6d2s!sz'!#6R&:!#6d3:!#6d/!#Q+$!#6d&9O!#>K&!#6a&!s8,!#6^,!xX$Q!#9''!#^}3!sm3W!sm7!sM$!sB+p!#^}58!sm2\!s8-!#6L,!|1$\!y|0!s[-_!sm4a!sm7!sM$!sB+!#B]68!#B]8!s]$f!sy'N!s2&!#B]8!t1/S4u!tk1!tn+kf!#30+!s2$!#B]9!sL,!s2$!#64+!s?$O!#B]A;!#5E&v!sk%4v!#^\Q!sg+w!sg&w!#^\E9!u&+!s2$!#^\9!sL,~!sL;21!sL,!s2%!#^\9!sL,!s2$!#^\99O1Q4u!#5w7!vl%!u`$xO2!s$UQ2a!~D>;O!~D+!#Yl$!~D6;!~D3!#Z%$!~D-;!~D4;!~D0{!v}-O!#3`$S4|!s;-Q!s;'!#Ym$!~J-:!~J%:O!#7j-~!sa-U!sa&50!s;-W!s;'1!sv1!sS$!sE+!#8@&5!}U/Z!wy%S5!}|/\!s;'4!sv1!sS$!sE+!tn'55!sa-_!sa'6!s;-a!s;'7!sv1!sS$!sE+!tn+8!sL-df9!#B&+5!#Xl,!s\%Q1f!z2'N!s2&!#B&+5!#~J'h!sB&!tY-;!tz-<!s}-!~q$!{y,!s2$!#B&&5=!sO1p!sO-!s2$!~t,!s?$!s[%!#~k$!~w:<!~6&5?!sn%5?!#A>65@!sj'!~z7!sj+A!sj&A!sj8B!u31{!y+%!~}&:!~1+S5C!sO1~!sO-~!sO0D!sO021!sO,!s2%!sO+E!sO,!#3-$!sO,!s2$!#B&&5F!#312:O1Q5;!#317!w%%!uo$GO2!s$SS5!$KG$2!~,%!|H/!#B$&!}<05I!sH48!|f2JQ11Q!~G%!~8%!}p%!}a%!}R%!}2%!x=%!wW%!w4%!vi%5EQ5F!t};KO!#6n+!}d%!}U%!}5%!|~%!|o%!|O%!|;%!{j%!{H%5=Q5>!t'7Q!uu6:!#6'$!#Q\&5LQ11Q!#64$4zQ4{!s`&!wA,Q!#6Q<<O!#]Z?<!#6N3<!#]Z:!tb$S5!$N>-Q!s;'N!u:-S!sS&!sE+!x5+O!sa-U!sa'!$d5+Q1W!s;'Q!sv1!sS$!sE+!xc+!#S&-Z!{>'!s8+\!s8-!#6E,!|&$\!yw0!s[-_!sm4a!sm7!sM$!sB+!#A{6:!#A{8!s]$f!sy'N!s2&!#A{8!t1/S5S!tk1!tn+kf!#3%+!s2$!#A{9!sL,!s2$!#6,+!s?$O!#A{A=!#5>&T!sk%5T!#5>7U!sj'!#6&6!sj+V!sj&V!sj8W!u01{!xc%!#6&%;!#50,X!sO1~!sO-~!sO0Y!sO021!sO,!s2%!sO+Z!sO,!#6&$!sO,!s2$!#6&'[!#6&2;O1Q5!$Q^8!v~%!#]ZWQ2a!~38=!~31S5!#Xw$!~6-=!~64=!#A^-5]!vW-Of<!yy%!$&b-Q!s;'!#Xc$!~9-<!~9%<O!~9/!$l$+Q1U!sa'a!s;-W!s;'!$l81!sS$!sE+!~9+c!sa-Z!~t'd!s;-\!s;'e!sv1!sS$!sE+!tn+f!sa-_!sa'!$M2-a!s;'h!sv1!sS$!sE+!tn+!$MC-df;!#A^,!$lr-!s\$Q1f!y^'N!s2&!#A^,!$MQ'h!sB&!tY-l!tz-m!s}-!~T$!{S,!s2$!#A^'n!sO1p!sO-!s2$!~W,!s?$!s[%!#~K$!~Z:>!}n'p!}n&p!}n8!$m}'!~Z7!sj+r!sj&r!sj8s!u31{!y+%!~Z&<!}`-t!sO1~!sO-~!sO0u!sO021!sO,!s2%!sO+v!sO,!~Z%!sO,!s2$!~Z+w!~Z3<O1Q5l!~Z8!w%%!uo$!#MiSS5!#=k$2!~'%!#>e46!}:2z!sH48!|d2{Q11Q!~E%!~6%!}n%!}_%!}P%!}0%!x;%!wU%!w2%!vg%5vQ5w!u%=!tt&!}_%!}P%!}0%!|y%!|j%!|J%!|6%!{e%!{C%5nQ5o!sz5S5|O!#A\9=O!#A\-!#O7$!#Q6;!sS$!#5S$!#DI$\Q5]!u,&!wc,Q!#6I4>!#6I3>!#AY:!t2$!s8-Q!s8-!#6@,!x>$Q!u5+!#\D3!sm3W!sm7!sM$!sB+p!#\D5<!sm2\!#7%%60!sp1!sP$!sE+!ye'6!|n/_!sa'!#AP0!s;&3!sv1!sS$!sE+!z;'6!#R/-df<!#61+6!#Q{$!s~%!s\$Q1f!u4'N!s2&!#61+6!#R='h!sB&!tY-7!tz-!$+#01kf!#3&+!s2$!#61&69!sO1p!sO-!s2$!#61+!s?$!s[%!#R?$!#619?!#5E%6;!sn%6;!#\bQ!sg+<!sg&<!#\bE=!u,+!s2$!#\b9!sL,~!sL;21!sL,!s2%!#\b9!sL,!s2$!#\b9=O1Q67!#5w7!vo%!#ASU!#\[&!}J'?!}\4?!#A#-6!$Ub-Of>!y8%>!s;-Q!s;'!$''$!}e-!~_$!sE&!zr+!$Ub-U!sa'!$''-W!s;'B!sv1!sS$!sE+!|++!$Ub-Z!vv%S6!$''-\!s;'E!sv1!sS$!sE+!tn+F!sa-_!sa'G!s;-a!s;'H!sv1!sS$!sE+!tn+!#T1-df=!}t-!$#1-!s\$Q1f!y/'N!s2&!}t-!$xI'h!sB&!tY-L!tz-M!s}-!}t$!zv,!s2$!}t+N!sO1p!sO-!s2$!}t,!s?$!s[%!#QA$!}t:@!}3'P!}3&P!#@;66Q!sj'!}w7!sj+R!sj&R!sj8S!u31{!y+%!}z&>!}-+S6!$y+1~!sO-~!sO0U!sO021!sO,!s2%!sO+V!sO,!~'%!sO,!s2$!#A#&6W!~-3>O1Q6L!~-8!w%%!uo$XO2!s$OS6!#Ne$2!~%%!s%%!z-%!#@}&!}81Z!sH48!|b2[Q11Q!~C%!~4%!}l%!}]%!}N%!}-%!x9%!wS%!w0%!ve%6VQ6W!u%=!tt&!}]%!}N%!}-%!|w%!|h%!|H%!|4%!{c%!{A%6NQ6O!s|>!uP0:f?O!#@z,6!#@3'!#@z8!sS$!#5N$!#OO$!#PR5!w+$!#PR,6^Q6=!tP%S6_Q!x,,Q!#6:1!t'$!s8-Q!s8-!#64,!t-$Q!u-+!#@s3!sm3W!sm7!sM$!sB+!#@s6>!sm2\!s8-!#5z,!{_$\!yX0!s[-_!sm4a!sm7!sM$!sB+p!#[<5>!#[<8!s]$f!sy'N!s2&p!#[<7!t1/S6`!tk1!tn+kf!~^,!s2$!#[<9!sL,!s2$!#5b+!s?$O!#[<AA!#4s&a!sk%6a!#@UQ!sg+b!sg&b!#@UE?!u&+!s2$!#@U9!sL,~!sL;21!sL,!s2%!#@U9!sL,!s2$!#@U9?O1Q6!$,28!vl%!u`$!$%i7!s$=Q2a!uJ'Of@!xc%!#X6-Q!s;'!#X61!sS$!sE+!#5k'!#X6-U!sa'!#X6-W!s;'!#X61!sS$!sE+!#6A'i!sa-Z!vF%S6!$~B-\!s;'k!sv1!sS$!sE+!tn+l!sa-_!sa'!$~B-a!s;'n!sv1!sS$!sE+!tn+!$~S-df?!#?},p!xy-!s\$Q1f!xW'N!s2&!#?},!$~a'h!sB&!tY-r!tz-!#WH1kf!zF,!s2$!#?}'!#WH1p!sO-!s2$!}A,!s?$!s[%!#WT$!}D:B!|['!$$W%6!$$W6S6!%GW'!}G7!sj+x!sj&x!sj8y!u31{!y+%!}J&@!|V+S6!%Gl/Q1~!sO-~!sO0{!sO021!sO,!s2%!sO+!$XL,!}S%!sO,!s2$!#?}'}!}V3@O1Q6r!}V8!w%%!uo$~O2!s$MS7!%8U&AO1!tg'!#?{0!}607!sH58!|`172Q11Q!~A%!~2%!}j%!}[%!}L%!}+%!x7%!wQ%!w-%!vc%6|Q6}!t{9!#M\%!tw&!}^%!}O%!}/%!|x%!|i%!|I%!|5%!{d%!{B%6tQ6u!t,7Q!uu6:fAO!#?~,7!#U:$!#?~;!sS$O3O2S7!#UJ$!#?~5!w/$!#?~,76!#ON/!sE$!#ON/A!#ON-7!%<G%Q!xV,Q!#6N1!tS$S7!$$x-SQ1O!t$%Q!uG+!x>%!%$6-U!sa'!%$6-W!s;'!%$61!sS$!sE+!xl+!%$6-Z!{A'!s8+\!s8-!#6H,!|,$\!z$0!s[-_!sm4a!sm7!sM$!sB+!#@K6@!#@K8!s]$f!sy'N!s2&!#@K8!t1/S7!tk2!tn+kf!#3++!s2$!#@K9!sL,!s2$!#60+!s?$O!#@KAC!#5A%7>!sk%7>!#5A67?!sj'!#6,6!sj+@!sj&@!sj8A!u01{!xc%!#6,%A!#53+7!$+61~!sO-~!sO0!$+6021!sO,!s2%!sO+!$+6,!#6,$!sO,!s2$!#6,&7E!#6,2AO1Q7=!#6,7!v~%!#Z4Q!#@X,QfB!xp%!#W+$!|s-B!|s%B!{1-S7!#W=-U!sa'H!s;-W!s;'I!sv1!sS$!sE+!|s+J!sa-Z!}V'!%PA0!s;&!%PA3!vy$\f!~c1!%PA0!sa&!%PA0!s;&!%PA3!sv$af!~c1!%PA0A!#@C+7!%PA0!sc$f!x@'N!s2&!#@C+7!%PA0!t:/S7S!tz-!%PA3!z5,!s2$!#@C&7!#V;01p!sO-!s2$!}9,!s?$!s[%!#VG$!}<:D!|P'W!|P&W!|P8X!sj'!}<7!sj+Y!sj&Y!sj8Z!u31{!y+%!}<&B!|B-[!sO1~!sO-~!sO0\!sO021!sO,!s2%!sO+]!sO,!}<%!sO,!s2$!}<+^!}<3BO1Q7!#~w8!w%%!uo$_O2!s$KS7!#|z$2fCO1!te'!#=J-6!}42a!sH48!|^2b!vK-O!}A'cQ11Q!~?%!}w%!}h%!}Y%!}9%!xD%!w^%!w;%!vp%7]Q7^!u8=!u'&!}h%!}Y%!}9%!}&%!|s%!|S%!|?%!{n%!{L%7UQ7!%Wm3S7dO!#@P;CO!#@P-!#M}$!#@P;!sS$!#?P$!#N%$!#@P5!w>$!#@P-g!#@P/!sE$!#@P/C!#@P/h!u|&!xc,Q!#6F4!sk$Q!u2+!#YT3!s?$!s8-W!s8-!#6=,!sm$W!sm,!#YT2B!sm2\!s8-!#64,!{q$\!yn2!#PI-_!yL'!#PI-a!s;'!#PI1!sS$!sE+!zD+!%Ov-dfB!#64,!$%R-!s\$Q1f!tw'N!s2&!#64,!%P+'h!sB&!tY-o!tz-!#PP-=Q1kf!#3,+!s2$!#64'q!sO1p!sO-!s2$!#64+!s?$!s[%!$WQ$!#649E!#5H&s!#5H%s!#YoQ!sg+t!sg&t!#YoEC!u,+!s2$!#Yo9!sL,~!sL;21!sL,!s2%!#Yo9!sL,!s2$!#Yo9CO1Q7o!#5z7!vo%!#@8O!$lC,!|Y$D!|Y%D!z{0!%+l-U!sB%S7!%+l-W!s;'!%+l1!sS$!sE+!z{+!wj/Z!um%S7!%+l-\!s;'!%+l1!sS$!sE+!tn+!$Q^-_!sa'!$Q^-a!s;'!$Q^1!sS$!sE+!tn+~!sL-dfC!|k,8!y</!s\$Q1f!w~'N!s2&!|k,8!sR+h!sB&!tY,82!tz,8!#K&-!|k$!ym,!s2$!|k'84!sO1p!sO-!s2$!|k,!s?$!s[%!#Pl$!|k:F!|&&86!sn%86!#?5687!sj'!|n7!sj+8!sj&8!sj8!$#@1{!y+%!|q&D!{}+S8:!sO1~!sO-~!sO0;!sO021!sO,!s2%!sO+!$Rw,!|z%!sO,!s2$!#?y&8=!|}3DO1Q82!|}8!w%%!uo$!$KT7!s$7S8!#My$2fEO1!tc'!#<q-6!}218@!sH48!|\18!#|V-O!}?&8!%$[-!~,&S8CQ11Q!~+%!}u%!}f%!}F%!xQ%!wk%!wH%!v}%8<Q8=!uG=!u:&!}u%!}f%!}F%!}7%!}$%!|`%!|L%!{{%!{Y%84Q85!s|>!un0:fEO!#@',8!#OS$!#@';!sS$O3O2S8!#~c$!#@'5!wJ$!#@',8F!#@'/!sE$!#@'/E!#@'-8GO!x@$HO2Q!xp,Q!#6,1!tV$!s8-W!s8-!#6#,!t:$W!uY+!#?c3D!sm2\!s8-!#5v,!{[$\!yZ0!s[-_!sm4a!sm7!sM$!sB+p!#Xl5D!#Xl8!s]$f!sy'N!s2&p!#Xl7!t1/S8I!tk1!tn+kf!~Z,!s2$!#Xl9!sL,!s2$!#5^+!s?$O!#XlAG!#4o&J!sk%8J!#?HQ!sg+K!sg&K!#?HEE!u&+!s2$!#?H9!sL,~!sL;21!sL,!s2%!#?H9!sL,!s2$!#?H9EO1Q8I!#5I7!vl%!#?HM!#XV,UfF!xZ%L!uV-W!s;'!#VU$!{w-F!{w%F!zA-S8!#Vf-Z!uE%S8!$XX-\!s;'P!sv1!sS$!sE+!#6\'!%+\-_!sa'!$XX-a!s;'!%+\1!sS$!sE+!tn+T!sL-dfE!#>x,!#VK-!s\$Q1f!wV'N!s2&!#>x,!&>o'h!sB&!tY-W!tz-!$Te1kf!yE,!s2$!#>x'!$Te01p!sO-!s2$!|@,!s?$!s[%!#VC$!|C:H!{Z'[!{Z&[!#>47\!sj'!|F7!sj+]!sj&]!sj8^!u31{!y+%!|I&F!{U+S8_!sO1~!sO-~!sO0`!sO021!sO,!s2%!sO+!%,u,!|R%!sO,!s2$!#>x'b!|U3FO1Q8W!|U8!w%%!uo$!#{hIS8!#k~$2fGO1!ta'!#>v0F!{@0e!sH48!|Z2!#{d-O!}='!#{d-Q!s;'!#{d1!sS$!sE+!t@+iQ11Q!~;%!~+%!}d%!xo%!x1%!wf%!wC%8aQ8b!u_7!%Uc'!u]&!~>%!~/%!}g%!}X%!}I%!}%%!|m%!|D%!{z%8YQ8Z!t,5O!#?A9GO!#?A-!#T2$!#?A;!sS$!#>A$!#T6$!#?A5!wm$!#?A-m!#?A/!sE$!#?A/G!#?A/n!t{&!y6,Q!#661!tS$S8!%}_1U!t$%W!uG+!xZ%!%VI-Z!{%'!s8+\!s8-!#60,!xT$\!xT0!s[-_!sm4a!sm7!sM$!sB+!#?26F!#?28!s]$f!sy'N!s2&!#?28!t1/S8q!tk1!tn+k!s;'l!s2&!#?29!sL,!s2$!#5p+!s?$O!#?2AI!#5%&!$Z;%8!$Z;78s!sj'!#5m6!sj+!#WW%8!#WW6S8!$Z,01{!xc%!#5m%G!#4s,v!sO1~!sO-~!sO0!&%f021!sO,!s2%!sO+x!sO,!#5m$!sO,!s2$!#5m'y!#5m2GO1Q8q!#5m7!v~%!#?DK!#?B,WfH!xj%!#V/1Uf!}E$!sE&!{u+!#V/-Z!|X'!#V/-\!s;'!#V/1!sS$!sE+!#5Q'!%$g-_!sa&9!%$g-a!s;'1!sv1!sS$!sE+!tn'9!|R/dfG!#?,+9!|21!sc$f!wB'N!s2&!#?,+9!&Pv'h!sB&!tY-5!tz-!%[/1kf!y7,!s2$!#?,&9!%[/1p!sO-!s2$!|;,!s?$!s[%!$#D$!|>:J!{R&99!sn%99!{R79!$Ux'!|>7!sj+!$Ux%9!$Ux6S9!%%U1{!y+%!|>&H!{D,9!%%U1~!sO-~!sO0>!sO021!sO,!s2%!sO+?!sO,!|>%!sO,!s2$!|>'9@!|>3HO1Q95!|>8!w%%!uo$AO!|=DO2S9!#Um$2fIO1!t_'!#;N-6!|6,!z+$C!sH48!|X19!$S[-O!};&9E!s;-Q!s;'!#k|3!v=$Q!t@2!#{D0!sa&HQ11Q!~9%!}q%!x|%!x>%!ws%!wP%9?Q9@!uv=!ui&!~H%!~9%!}q%!}b%!}S%!}3%!|w%!|N%!|+%97Q98!sv1S9I!t#0!vH0:fIO!#?:,9!#|v$!#?:;!sS$O3O2S9!#}3$!#?:5!w|$!#?:,9L!#?:/!sE$!#?:/I!#?:-9!&Eu&!yC,Q!#6-4!sk$W!u2+!#W-3!zv&!s8+\!s8-!#5},!u$$\!xK0!s[-_!xH'!#~v0!s;&!#~v3!ss$a!z82!#~v0H!#5z,!#~v0!sc$f!tt'N!s2&!#5z,!#~v0!t:/S9S!tz-!#~v3!sy&l!s2&!#5z'!#~v3!sO,!s2$!#5z+!s?$!s[%!#~v?K!#56&!#~v%9W!#WFQ!sg+X!sg&X!#WFEI!u,+!s2$!#WF9!sL,~!sL;21!sL,!s2%!#WF9!sL,!s2$!#WF9IO1Q9!#~d8!vo%!#?$I!#ob0UfJ!{a%J!y}0!&k@+Q1Z!to%S9!%Y'-\!s;'!$&#$!{j-!u^$\!|Y,!z[$!&&t-_!sa'!%##-a!s;'^!sv1!sS$!sE+!tn+!%#8-dfI!{m-!#RA-!s\$Q1f!w$'N!s2&!{m-!%#F'h!sB&!tY-b!tz-c!xo1kf!xo,!s2$!{m+d!sO1p!sO-!s2$!{m,!s?$!s[%!%Xz'!{m7L!{+'!%Xz%9!%Xz79!&&}'!{p7!sj+!&&}%9!&&}6S9!%Xl01{!y+%!{s&J!{#+S9!&m|/Q1~!sO-~!sO0k!sO021!sO,!s2%!sO+l!sO,!{|%!sO,!s2$!#>i'm!|#3JO1Q9b!|#8!w%%!uo$nO!|$DS9!#Pe$2fKO1!t]'!#:{-6!|4,!z&$p!sH48!|V2!&O\-O!sB%S9!&$5-Q!s;'s!sr-S!sS&!sE+!t@+!%V@-U!sa'!#k@-!~#&S9vQ11Q!}~%!y1%!xK%!x$%!w]%9lQ9m!v,=!ux&!~U%!~F%!}~%!}o%!}`%!}@%!}+%!|[%!|9%9dQ9e!s|>!vT0:fKO!#>s-!#NN$!#>s;!sS$!#=s$!{R%!#>s5!x0$!#>s-y!#>s/!sE$!#>s/K!#>s/zO2S9{!t~$!yP,Q!#5m1!z`&!s8+\!s8-!#5g,!x7$\!x70!s[-_!sm4a!sm7!sM$!sB+p!#VO5J!#VO8!s]$f!sy'N!s2&p!#VO7!t1/S9|!tk1!tn+k!s;'l!s2&!#VO9!sL,!s2$!#5O+!s?$!sX+!#5L9M!#4`&}!sk%9}!#>;Q!sg+~!sg&~!#>;EK!u&+!s2$!#>;9!sL,~!sL;21!sL,!s2%!#>;9!sL,!s2$!#>;9KO1Q9|!#5:7!vl%!#>;G!#V9,Z!tG%S:!#T^-\!s;'!}Y/S!sS&!sE+!#4;&:!zs/_!sa'!{B/a!s;'!%VG1!sS$!sE+!#6'&:!&V6-dfK!#=k+:!#TW-!s\$Q1f!vX'N!s2&!#=k+:7!sR'h!sB&!tY-8!tz-!$&y1kf!xG,!s2$!#=k&:!$&y1p!sO-!s2$!{B,!#4J$!s[$!$',$!{E:N!z\&:!%&{%:!%&{6S:=!sj'!{H7!sj+!$QT%:!$QT7:?!u31{fL!u3+!s2$!#<q&:@!sO1~!sO-~!sO0!$Qb021!sO,!s2%!sO+!$Qb,!{T%!sO,!s2$!#=k&:C!{W3LO1Q:8!{W8!w%%!uo$DO!{XBS:!#TD$2fMO1!t['!#=i0L!{:0F!sH48!sH,!zd$!#TZ-O!sB%S:!$Px-Q!s;'!$Px1!sS$!sE+!t@+!$Px-U!sa'!$Px-W!s;'!$Px1!sS$!sE+!tn+MQ11Q!yO%!xi%!xF%!w{%:BQ:C!vC5N!s3,!vC&!~v%!~g%!~G%!~8%!~%%!}a%!}M%!||%!|Z%::Q:!&8q7Q!wA6:fMO!#>4,:!#R_$!#>4;!sS$O3O2S:!#Rc$!#>45!xS$!#>4,:Q!#>4/!sE$!#>4/M!#>4-:R!t{&!yn,Q!#5v1!z~&!#5s0!wM$\!xE0!s[-_!s[-!#5m&!sm6!sM$!sB+!#=w6L!#=w8!s]$f!sy'N!s2&!#=w8!t1/S:S!tk1!tn+k!s;'l!s2&!#=w9!sL,!s2$!#5[+!s?$O!#=wAO!#4l&!%T}%:!%T}7:!%T}?!sj+!%T}%:!%T}7:!%T}3M!u0+!s2$!#4^'!%T}3!sO,~!sO0!%T}3!sO+!s2%!sO+!%T}3!sO,!s2$!#5X'!%T}3MO1Q:!#UF8!v~%!#>1E!#>/,\!tH%S:!&-O1Z!t}%\!}C+!#4D$!#TJ-_!sa'!%TK-a!s;'!%TK1!sS$!sE+!#4D'!&X@-dfM!#=r,!&-H-!s\$Q1f!vD'N!s2&!#=r,!$VG'h!sB&!tY-c!tz-!#T61kf!x9,!s2$!#=r'!&XC1p!sO-!s2$!{=,M!{='S:!$#+$!{@:P!zT'g!zT&g!zT8h!sj'!{@7!sj+!&Wu%:!&Wu6S:!#T61{fN!{@-N!zF-!#T601~!sO-~!sO0l!sO021!sO,!s2%!sO+!$S8,!{@%!sO,!s2$!{@+n!{@3NO1Q:c!{@8M!{@'S:!%NF5!s$/S:!#T+$2fOO1!tY'!#=p0N!{80q!sH48!sH,!zb$!#TF-O!sB%S:!xO/Q!s;'!&UU1!sS$!sE+!t@+!$@`0!sa&!$Og0!s;&!$Og3!sv$W!tn2!y>$!yM%!xg%!xD%!wy%:mQ:!#X2=Q!xm0Z!|4'y!sa$!~q$!~Q%!~B%!~3%!}k%!}W%!}-%!|d%:eQ:f!t'/S:z!t63!#>#0OO!#>#-!#y~$!#>#;!sS$!#=#$!#z;$!#>#5!xb$!#>#-}!#>#/!sE$!#>#/O!#>#/!$x#%Q!y{,Q!#5n4!wJ$\!xB0!va-_!{V'!s8+a!x<&;0!sp1!sP$!sE+!x<';!vF/dfN!#5h+;!ws/!s\$Q1f!t<'N!s2&!#5h+;!td+h!sB&!tY-4!tw+S;!%RA-=Q1k!sy'l!s2&!#5h&;!#{]1p!sO-!s2$!#5h+!s?$!s[%!$RI'!#5h6Q!#4|%;!$RI%;8!#T{Q!sg+!#{u%;9!#T{EO!u,+!s2$!#T{9!sL,~!sL;21!sL,!s2%!#T{9!sL,!s2$!#T{9OO1Q;4!#5V7!vo%!#=pC!#l20Z!t`%\!|u+!y]%!%#I-_!sB%S;;!s;-a!s;'!#~`$!zo-!sv$a!sv,!zo$=!sL-d!|_&!t8%!#~N-!s\$Q1f!v&'N!s2&!zo-!&VA'h!sB&!tY-@!tz-!${Y1k!v},!s2%!zo+!${Y1p!sO-!s2$!zo,O!zo,!#}|$!zo:R!z-'D!z-&D!#<m6;E!sj'!zr7!sj+!&S:%;!&S:7;!'L`1{fP!zu-P!z%+S;!'L`01~!sO-~!sO0!&SH021!sO,!s2%!sO+!%S=,!z~%!sO,!s2$!#=Y&;K!{%3PO1Q;@!{%8O!{%'S;LO!{&>S;!$L'$2fQO1!tW'!#=W0P!{60N!sH48!sH,!z`$!$LA-O!sB%S;!%}s-Q!s;'!%}s1!sS$!sE+!t@+!$LA-U!sa'S!s;-W!s;'T!sv1!sS$!sE+!tn+UQ11Q!yK%!xe%!xB%!ww%;JQ;K!vM=Q!xk0Z!|2'!'dQ+!~_+S;W!sv$!~^$!~O%!~@%!}x%!}d%!};%!|q%;BQ;C!tB?!#=c0QO!#=c,;!'#>A!sS$O3O2S;!'#>;!xn$!#=c,;Z!#=c/!sE$!#=c/Q!#=c-;!'H?%Q!z,,Q!#5R1!{=&!s8+a!s8-!#5L,!wz$a!wz0!sI-dfP!#T/8!s]$f!sy'N!s2&p!#T/7!t1/S;\!tk1!tn+k!s;'l!s2&!#T/9!sL,!s2$!#5=+!s?$!sX+!#5:9S!#4N&!$PT%;]!#='Q!sg+^!sg&^!#='EQ!u&+!s2$!#='9!sL,~!sL;21!sL,!s2%!#='9!sL,!s2$!#='9QO1Q;\!#5$7!vl%!#='A!#Sq,_!tA%S;!'+&0!s;&!'+&3!u0$!sE&!#31'!'+&0Q!#<[,!'+&0!sc$f!uZ'N!s2&!#<[,!'+&0!t:/S;d!tz-!'+&3!wI,!s2$!#<['!'+&3!sO,!s2$!zD,Q!zD'S;!'+&?T!y^'!$$'%;!$$'7;i!sj'!zJ7!sj+j!sj&j!sj8!#Re1{fR!zM-R!yY+S;!#Re01~!sO-~!sO0!&%K021!sO,!s2%!sO+!&%K,!zV%!sO,!s2$!#<['o!zY3RO1Q;!'+<8Q!zY'S;pO!zZ<S;!#R[$2fSO1!tU'!#<Y0RO!#;?-r!sH48!sH,!z^$!x6/O!sB%S;!$$+-Q!s;'u!sr-S!sS&!sE+!t@+!#Ru-U!sa'w!s;-W!s;'x!sv1!sS$!sE+!tn+yQ11Q!yI%!xc%!x@%!wu%;nQ;!#V]1S;z!s5/Q!xl0Z!|3'!$Lp-\!s;'|!t_1!sS$!sE+!uW+}!tG$!~p$!~a%!~A%!~,%!}\%!}:%;fQ;gO!x24O!#<|9SO!#<|-!$Mi$!#<|;!sS$O3O2S<!#7?$!#<|5!y9$!#<|,<!&#q0!sE$!#<|/S!#<|-<!t{'!zN,Q!#5^1!{^&!#5[0!x3$a!x30!sI-dfR!#<j8!s]$f!sy'N!s2&!#<j8!t1/S<3!tD&!xZ3kf!~H,!s2$!#<j9!sL,!s2$!#5L+!s?$O!#<jAU!#4]%<4!sk%<4!#4]6<!%#j'!#5I6!sj+!%#j%<!%#j7<!$Q21{!xs%!#5I%S!#4O+<!&$:1~!sO-~!sO0!#{}021!sO,!s2%!sO+!#{},!#5I$!sO,!s2$!#5I&<;!#5I2SO1Q<3!#5I7!v~%!#<|?!#<z,a!tB%S<!#RB3!tw$a!|N+NOO3S<!#RB0S!#<e+<!#RB0!sc$f!uF'N!s2&!#<e+<!#RB0!t:/S<@!tM&O2S<!#RB3!w;,!s2$!#<e&<!#RB3!sO,!s2$!z?,S!z?'S<!#RB?V!yV'!#RB%<!#RB7<!#RB?!sj+!#RB%<!#RB7<!#RB3T!zB-T!yH-!#RB3!sO,~!sO0!#RB3T!zB-!sO/!#RB3!sO,!s2$!zB+!#RB3TO1Q<!#RB8S!zB'S<!#RB;S<!#R>&UO1!tS'!#<c0TO!#8p,<!#R>6T!z\0!#R>0!sB$S<!#R>0!s;&!#R>3!v1$Q!t@2!#R>0!sa&!#R>0!s;&!#R>3!sv$W!tn2UQ11Q!yG%!xa%!x>%!ws%<JQ<!#R>M!|-&!#R>0!s;&W!t\1!sS$!sE+!uT+!&}u-!|~+Y!tY$!~k$!~K%!~7%!}f%!}D%<BQ<!#Rm,S<Z!tt5!#<r0UO!#<r,<!$L@$!#<r;!sS$!#;r$!#hA$!#<r5!yH$!#<r-]!#<r/!sE$!#<r/U!#<r/!%LG%Q!z[,Q!#5V4!x0$a!x02!$M-0T!#5V,!$M-0!sc$f!sc%!s9$f!sS'!#5V%!$M-0!t:/S<b!tM&O2S<!$M-3!~O,!s2$!#5V'!$M-3!sO,!s2$!#5V+!s?$!s[%!$M-?W!#4j&!$M-%<f!#R^Q!sg+!#x6%<g!#R^EU!u,+!s2$!#R^9!sL,~!sL;21!sL,!s2%!#R^9!sL,!s2$!#R^9UO1Q<!$Lt8!vo%!#<`=!#h]0_!tZ%a!{}+!yq%!${U-d!zo&!yq%!$PD-!s\$Q1f!u+'N!s2&!yq-!%N~'h!sB&!t:+S<k!tM&O2S<!#O%1k!vs-!s2$!yq+!&QN1p!sO-!s2$!yq,U!yq,!#O5$!yq:X!y0'o!y0&o!#;]7p!sj'!yt7!sj+q!sj&q!sj8r!u31{fV!yw-V!y'+S<s!sO1~!sO-~!sO0!%y+021!sO,!s2%!sO+!$vG,!z$%!sO,!s2$!#<I'v!z'3VO1Q<k!z'8U!z''S<!&Nd9S<!vM%2fWO1!tQ'!#<G0VO!#8W-y!sH48!sH,!zZ$z!v7-O!sB%S<!#OS-Q!s;'!#OS1!sS$!sE+!t@+}!sa-U!sa'!$uE-W!s;&=!#xz1!sS$!sE+!tn'=!uZ$!yE%!x_%!x<%!wq%<uQ<v!v?0=!vP2Q!xh0Z!|/&=!#zm-\!s;'!&wZ3!{g$!sE&!uW'=!&wZ0!sa&!&wZ0!s;&7!tq$!~[$!~G%!}v%!}T%<mQ<!$$C7Q!xE6:fWO!#<V,=!'wW'!#<V8!sS$O3O2S=!#Kw$!#<V5!yW$!#<V,=:!#<V/!sE$!#<V/W!#<V-=!$@9%Q!zh,Q!#5=1V!#Qm8!xS$f!|>'N!s2&p!#Qm7!sR$a!yF'<Q1_!s^'!#540!~,,!s2$!#Qm9!sL,!s2$!#51+!s?$!sX+!#5-9Y!#4B%==!sk%==!#4B6=!&zQ'!#5-6!sj+!&zQ%=!&zQ7=!$Jk1{!x>%!#5-%W!#44+=!#MX1~!sO-~!sO0!#MX021!sO,!s2%!sO+!%uO,!#5-$!sO,!s2$!#5-&=D!#5-2WO1Q=<!#5-7!v~%!#<3;!#<1,d!y|&!|x%!&{B,1a!tu%f!t_'N!s2&!#;c+=!&MJ'h!sB&!s\&O2S=GQ1_!s2'!#N#1k!vT-!s2$!#;c&=!'Me1p!sO-!s2$!yX,W!yX'S=!#N3$!y[:Z!xo'!%I+%=!%I+6S=L!sj'!y[7!sj+M!sj&M!sj8!&Mn1{fX!y[-X!xa-!'{{1~!sO-~!sO0!'{{021!sO,!s2%!sO+!$vM,!y[%!sO,!s2$!y[+R!y[3XO1Q=G!y[8W!y['S=!'yi7S=!#Ng$2fYO1!tO'!#;a0!tU$!yt+U!sH48!sH,OO3S=!#N?-O!sB%S=!'L}-Q!s;'!+_:1!sS$!sE+!t@+!$d1-U!sa'!$rx-W!s;'!$rx1!sS$!sE+!tn+\Q11Q!yC%!x]%!x:%!wo%=QQ=R!vG7!s$%Q!xc0Z!|&'!$F:-\!s;'!$s^1!sS$!sE+!uT+!#cp-!|z+!&s_-!}C+a!sv1_!}b0!uT+b!u<$!~b$!~9%!}o%=IQ=!+Q$'S=c!uK7!#<%0YO!#<%-!+BuA!sS$!#;%$!+Bu;!yw$!#<%-f!#<%/!sE$!#<%/Y!#<%/!#iX%Q!{-,Q!#5A1!x\$f!|E'N!s2&!#5A,!+CH'h!sB&!s\&O2S=iQ1_!s2'!$Fb1kf!~:,!s2$!#5A'!#r{1p!sO-!s2$!#5A+!s?$!s[%!#K+$!#5A9[!#4U&m!#4U%m!#PqQ!sg+n!sg&n!#PqEY!u,+!s2$!#Pq9!sL,~!sL;21!sL,!s2%!#Pq9!sL,!s2$!#Pq9YO1Q=!+`18!vo%!#;d9Q2!#VL'a!tS%f!t@'N!s2&!y,-!'w{'h!sB&!s\&O2S=pQ1_!s2'!%v01k!v/-!s2$!y,+!#Mx1p!sO-!s2$!y,,Y!y,,s!xD'!y,7\!xD'!%E?%=!%E?7=!&Gp'!y07!sj+!&Gp%=!&Gp7=!+Gq1{fZ!y3-Z!x?+S=x!sO1~!sO-~!sO0!&G~021!sO,!s2%!sO+!&G~,!y<%!sO,!s2$!#;H'{!y?3ZO1Q=p!y?8Y!y?'S=|O!y@4S=!#N8$2f[O1!tM'!#;F0!tS$!#7V'~!sH48!sH,OO3S>!$`N-O!sB%S>!vH/Q!s;'2!sr-S!sS&!sE+!t@'>!#N3-U!sa'4!s;-W!s;'5!sv1!sS$!sE+!tn+6Q11Q!yA%!x[%!x8%!wm%=zQ={!v=->!+ZR3Q!xd0Z!|'&>8!s;-\!s;'9!t_1!sS$!sE+!uW+!$690!sa&!$De0!s;&!#bq3!}c/!uW+!#qI0Y!#GA+>>!uY$!~N$!~+%=rQ=s!uX3O!#;Z;[O!#;Z,>!#qh$!#;Z;!sS$O3O2S>!#Ka$!#;Z5!z3$!#;Z,>A!#;Z/!sE$!#;Z/[!#;Z->B!t{&!{@,Q!#4|1!xp$a!y7'CQ1_!|c'!#4y0!}r,!s2$!#Or9!sL,!s2$!#4v+!s?$O!#OrA]!#4/%>!#sE%>!#sE7>!#sE?!sj+!#sE%>!#sE7>!#sE3[!u0+!s2$!#3y&>!#sE3!sO,~!sO0!#sE3!sO+!s2%!sO+!#sE3!sO,!s2$!#4s&>!#sE3[O1Q>C!#4s7!v~%!#;47!#zY&a!tT%f!t>%S>L!s<$f!yH&NOO2S>!#sf&]!#5B:\O!}O/!#sf6\!|y0!#sf0!sB$S>!#sf0!s;&!#sf3\!#5B$!t@1!#sf0!sa&!#sf0!s;&!#sf3!sv$W!tn2!$l:'!zN7^!yb'!$l:%>!$l:7>W!sj'!zN7!sj+!%C7%>!%C76S>!%lD1{!tu%!zN&\!yT-!&CU1~!sO-~!sO0!&CU021!sO,!s2%!sO+!%@W&!zK%!sL,!s2$!zK+]!yo5!s$'!t`1Z!yv'!$ka-\!s;'!$ka1!sS$!sE+!xT+!#LM-_!sa'!'A--a!s;'!,-@3!sv$a!sv,!xT$!+g|-d!{W'!t8$!#rb&>LQ>MO2S>e!t4'h!|&&!t;-f!t\-!'q~1kf!~v,!s2$!#Cr&>!+g<-p!sL-!s2$!#5w+!#8[$!sX$i!s/'j!w-9!#9i0]O!#9i-!%igA!sS$!#8i$!%ig;!~Z$!#9i-!%ig0!sE$!#9i/]!#9i/!#eS%!#4j2\O1Q>f!#4j7!uq%!|3$!$d'+!#4M'\!#4M,p!#4z&!wc$!tX$a!uJ%S>qQ1_!s2'!#H-1k!s>%!wc&]!wc-!#o$1p!sO-!s2$!wf,]!wf,!#o4$!#3:9`!~N'!,1M%>u!~N8v!sj'!#3:6!sj+!'j9%>!'j96S>!#H-1{f^!u3+!s2$!~@+!&i-1~!sO-~!sO0!&i-021!sO,!s2%!sO+!&i-,!#3=$!sO,!s2$!#3='|!xv3^O1Q>!%g\8]!xv,!&fH3S>!#G~$2f_O!#:99^O!#3I,?0!sH48!sH,OO3S?!v1/O!sB%S?2!s;-Q!s;'!$>6-S!sS&!sE+!t@+!#H@-U!sa'!#o<-W!s;'6!sv1!sS$!sE+!tn+7Q11Q!y?%!xY%!x6%!wk%>{Q>!#CZ'S?!%]f1O!#7<5!|%%?!&f9-\!s;':!t_1!sS$!sE+!uW+!#H@-!|y'?!&f9-!}B'?=!sv1_!}a0!uW+!+gZ-df]!#7<+?!%8--!s\$!~M&O!#TN&]!#TN-?@!v0$!~S$>sQ>t!v'5!#6;:_O!#6;,?!#lf$!#6;;!sS$O3O2S?!#lg$!#6;5_!#6;1?C!#6;/_!#6;3_!#6;-?!%1\%Q!{g,Q!#4{4!}t,!s2$!#HY9!sL,!s2$!#4x+!s?$O!#HYAa!#41%?!,5[%?E!#\UQ!sg+!#HV%?!#HV7?!#HV3_!u,+!s2$!#3x&?!#HV3!sO,~!sO0!#HV3!sO+!s2%!sO+!#HV3!sO,!s2$!#4r&?!#HV3!sl$hQ1f!vw%a!vq+!#5&4!s@%!#Hf5!#\p,!xC$!uE,!s2$!#:@&?L!xF3!sO,!s2$!xF,_!xF'S?M!xI?b!w`'!+k{%?!+k{7?O!xL?!sj+!'=b%?!'=b7?Q!xL3`!xL-`!wR-R!xL3!sO,~!sO0S!xL3`!xL-!sO/T!xL3!sO,!s2$!xL+U!xL3`!xL+!v}$a!vw%S?V!xO8_!xO'S?!':r1S?!#n}$2faO1!t\'!#:Q0!tb$!#5L'Y!sH48!sH,OO3S?!#o;-O!sB%S?!+=:-Q!s;'!$~y1!sS$!sE+!t@+!#nU-U!sa'!#I--W!s;'!#I-1!sS$!sE+!tn+`Q11Q!yP%!xj%!xG%!w|%?TQ?U!vA1!s$/Q!xp0Z!w<'!|4/\!s;'!#Il1!sS$!sE+!uT+!'ct-!wo&S?!&{<-!xI+!'2d1_!xh0!uT+f!sL-df_!#:N,!#J'-!s\$!yT&O!#:N&_!#:N/!#J1&?V!tg-i!vB$LQ?M!sK%j!v?;!#:`0aO!#:`-!#IuA!sS$!#9`$!#Iu;!zk$!#:`-!#Iu0!sE$!#:`/a!#:`/!#Iu&!{t,Q!#4r4!~<,!s2$!#4r+!s?$!uv%!'dk?c!#4-&!'dk%?p!#:=Q!sg+!$:i%?q!#olEa!u,+!s2$!#3r%!sL1~!sL-~!sL;21!sL,!s2%!sL4!#4c$!sL,!s2$!#ol9a!#4`'!vk$a!}k'!'1l8!w&%!#:13!$WH,k!tF%S?s!#:/%!t/$nO2S?!#Lj$2fc!#5%:bO!}9/u!sH48!sH,!|c$!$e<-O!sB%S?!$e<-Q!s;'x!sr-S!sS&!sE+!t@+!&at-U!sa'!$<;-W!s;'{!sv1!sS$!sE+!tn+!$<L$!zE:d!y\'!%``%?!%``6S?~!sj'!zH7!sj'@0!sj%@0!sj7@!w5+!zK'b!zK-b!yW+S@!zN4!sO,~!sO0!$8N-!zQ$b!zQ-!sO/!#LG&!zQ%!sL,!s2$!#<6&@!&Z]%S@6!yn1!s$%!tc1Z!yw&@7!s;-\!s;'!'3J1!sS$!sE+!xW'@!#L7-_!sa'!#m@-a!s;'!'3J1!sS$!sE+!xW'@!#mQ-dfa!#8++@!&2c-!s\$Q1f!}P'N!s2&!#8++@!'^='h!sB&!tY-?!tz-!$9E&?sQ?tO2S@!&`N-pf!#3M+!s2$!#5z+!#7k$!t9$B!w1?!#8v0cO!#8v,@!$9F$!#8v;!sS$O3O2S@!&26$!#8v5!~`$!#8v,@E!#8v/!sE$!#8v/c!#8v-@!+24%!#4y2bO1Q@?!#4f7!un%!|9$!+0q+!#4Q'b!#4Q%!#G~0p!uA%!ve&c!ve/c!ve,!#Jz$!~B:f!}V'I!}V&I!}V8!$9V'!~B7!sj+!$9V%@!$9V7@!#;n1{fd!u3+!s2$!}H+!'`T1~!sO-~!sO0!$9d021!sO,!s2%!sO+!$9d,!~E%!sO,!s2$!~E+P!wx3!sl$!{Q$!v}$a!vw%S@Q!x38c!x3,!$5\/S@!#IP$2feO!#9P9dO!~]/T!sH48!sH,!~/$!+_B-O!sB%S@!$92-Q!s;'!$`K1!sS$!sE+!t@+!$`K-U!sa'!$92-W!s;'Z!sv1!sS$!sE+!tn+[Q11Q!yN%!xh%!xE%!wz%@OQ@PO2!s$;Q!xn0Z!w:'!&,j-\!s;'!,1`3!wn$\!~p+!uT%!,1`0!sa&!$u|0!s;&!%+\3!xf/!uT+!%+\0c!#6M,!%+\0!sc$f!t&'c!s<$f!sV'OO2S@dO2S@!#k]&@Q!tm-!%'~1!~2&!~o&cO!#SK'@gQ@H!ve?!#6%0eO!#6%-!#H{$!#6%;!sS$!#5%$!$[{$!#6%5!{9$!#6%-j!#6%/!sE$!#6%/e!#6%/!+\9%Q!|@,Q!#4a@g!#3u&l!#3u%l!#GDQ!sg+!$8s%@m!#GDEe!wC+!s2$!#GD9!sL,~!sL;21!sL,!s2%!#GD9!sL,!s2$!#GD9e!#4O'!}=$a!}=%!#4L7!s@%!#GA1!#G?,p!tA%S@n!#9H%!t&$!#9H&!xy%2S@!&0B&g!#4y:fO!}1/!&0B6f!|[0!&0B0!sB$S@!&0B0!s;&s!sr-S!sS&!sE+!t@+!&0B0!sa&!&0B0!s;&v!sv1!sS$!sE+!tn+!'Xk'!zL7h!yc'!'Xk%@!'Xk7@y!sj'!zO7!sj+!,XR%@!,XR7@!'X]01{!tu%!zR&f!y^+S@|!sO1~!sO-~!sO0!,X`021!sO,!s2%!sO+!$_1&!zX%!sL,!s2$!#<+&A0O2!s$;!t`1Z!z$&A!s;/\!s;'2!w\1!sS$!sE+!xT'A!%Zz0!sa&!#nd-a!s;'!$7~1!sS$!sE+!xT'A!#nu-dfe!#7y+A!%'W-!s\$Q1f!}T'N!s2&!#GH+A!$7q'h!sB&!tY-9!tz-!&$21!|p&!#8-%!s]$!#8-$A;Q11Q@nQ@oO2SA<O2SA=!w$=!#8<0gO!#8<,A!#I3$!#8<;!sS$O3O2SA!#nb$!#8<5!~T$!#8<,A@!#8</!sE$!#8</g!#8<-A!&NR%!#4t2fO1QA9!#4d7!#3~$1O3SA!#J/'Q!#4Q'f!#4Q-!zV$O2SACQ2a!}h<j!||&A!$6F%A!$6F7A!$6F?!sj+!#ln%A!#ln7A!#ln3h!xQ+!s2$!|n'A!#ln3!sO,~!sO0!#ln3!sO+!s2%!sO+!#ln3!sO,!s2$!}k+!#ln3!sl$!zz$!x;$a!y,%SA!'}S8g!we,M!zK,SA!#Hj$2fiO!#8t9hO!~+/O!sH48!sH,!}V$!$5m-O!sB%SA!&zw-Q!s;'R!sr-S!sS&!sE+!t@+!$5m-U!sa'!,$U-W!s;'U!sv1!sS$!sE+!tn+VQ11Q!yL%!xf%!xC%!wx%AJQAK!v7%!'~Z9Q!xo0Z!w;'!,%%0!s;&!,%%3!wo$\!~K+!uW%!,%%0!sa&!,%%0!s;&!#jm1_!xg0!uW+!,%%0g!#5w,!,%%0!sc$!yS$!#5w'g!#5w/!#HF&AL!tg-!&zH01k!sf'l!s2&!#5d'!#R_0!sL,!s2$!~j,!zV%!sX$b!w6?!#6,0iO!#6,-!#k%$!#6,;!sS$!#5,$!#k>$!#6,5!{e$!#6,-e!#6,/!sE$!#6,/i!#6,/!%ql%Q!|j,Q!#4G@k!#4G&!%%Y%A!%%YFi!vc+!s2$!#FZ9!sL,~!sL-SA!,&i021!sO,!s2%!sO+!%#],!#4A$!sO,!s2$!#4A'j!#4A2i!#4A'!}1$a!}1%!#4>7!s@%!#Fc/!#8[&!vN7l!vN'k!vN&k!#7o7!%$i1{fj!vQ-j!uZ-!%$i1~!sO-~!sO0n!vT3j!vT-!sO/o!vT3!sO,!s2$!vT+p!vT3j!vT+!v^$a!w6%SA!$3f8i!vW'SAr!vX'SA!#</$2fkO!#7m9jO!#3z-t!sH48!sH,OO3SA!#HV-O!sB%SA!#jE-Q!s;'!%|R1!sS$!sE+!t@+!xC/U!sa'!#jE-W!s;'!&g&3!sv$W!tn2!#H3$!#>y9!yD+!,y_%A!,y_7A}Q11Q!yJ%!y#%!x\%AoQA!%UK=Q1!#8P0!wt&!%$T-\!s;&B!%$T1!sS$!sE+!v:'B!sv/!xO&SB2!s;-!y%'B!$7j1_!yH0!v:'B!+Md0i!#8P+B!+Md0!sc$f!~='N!s2&!#8P+B!%$G&Aq!tg-!%Lf1kf!#3w+!s2$!#8P&B!$Xz-p!sL-!s2$!#8P+!{7%!sX$9!w6?!#8P0kO!#8P,B!#Hr$!#8P;!sS$O3O2SB!#kM$!#8P5!|H$!#8P,B<!#8P/!sE$!#8P/k!#8P-B!#I`%Q!}K,Q!#4<4k!uz+!s2$!#7g9!sL,~!sL;21!sL,!s2%!#WC9!sL,!s2$!#WC9k!#40'!|z$a!|z%!#4,7!s@%!#7^,!#ia0{fl!y<%>!u]&l!ti&SB?O2SB!&L93l!uc-!sR'O2SB!&L93l!uf-!sO/!&L93!sO,!s2$!#6v&B!&L93l!ul+!uv$a!vK%SBD!uo8k!uo'SBE!up%SB!%#;$2fmO!#6t9lO!~F/G!sH48!sH,!}p$!&Ku-O!vi'I!s;-Q!s;'J!sr-S!sS&!sE+!t@+!&Ku-U!sa'!'6w0!s;&!'F/3!sv$W!tn2!#JL$!#6t9n!#6t%BO!wF%BO!#6t6BP!sj'!#=~6!sj+Q!sj&Q!sj8RQ11Q!yc%!y@%BBQB!%vi7!s$%!wd'!t;%Z!xX'!#Jz-\!s;'!$Yi1!sS$!sE+!vx+!#lF-!y3&SB!#lF-!ye+!#lF1_!z+0!vx+!$~c-dfk!#7Z,!$YK-!s\$!zp&O!#7Z&k!#7Z/!#Jm&BD!tg-!'ul1kf!#3j+!s2$!#7Z'!#l&-p!sL-!s2$!#7Z+!{s%!sX$]!w6?!#7Z0mO!#7Z-!#KT$!#7Z;!sS$!#6Z$!#KO$!#7Z5!}-$!#7Z-`!#7Z/!sE$!#7Z/m!#7Z/a!t{&!~/'O2Q!#4O4m!uz+!s2$!#749!sL+!s2%!#749!sL,!s2$!#749m!#4F'!}:$a!}:%!#4C7!s@%!#74'!#gK,{fn!xi%b!#7/%n!td&SB!#ME$2fo!#4d:nO!{P/d!sH48!sH,!zz$e!vO-O!tF'!'H^-Q!s;'g!sr-S!sS&!sE+!t@+!$\[-U!sa'!'sy-W!s;'j!sv1!sS$!sE+!tn+!$9F$!#4d9p!#3x&!#ne%B!#ne6SBm!sj'!#4d6!sj+!%#t%B!%#t6SB!#JA&BbQBcO2SB!'t41~!u-%!z'&!ww'O2SB!$}&021!sO,!s2%!sO+!#kU&!z-%!sL,!s2$!#;Q'sO2SB!$Po7O!#6'5!zt$SB!#J0-\!s;'!#k`1!sS$!sE+!x?+!$5`-_!sa'!vg/a!s;'y!sv1!sS$!sE+!x?+!#JA-d!~3&!t8%!#kB-!s\$Q1f!},'N!s2&!#6',!'A['h!sB&!tY-}!tz-!-DX1kf!~t,!s2$!#6>&C!${\-p!sL-!s2$!#6>+!#53$!sX$1!wI?!#6>0oO!#6>,C!sK%!#6>;!sS$O3O2SC!#JT$!#6>5!~`$!#6>,C4!#6>/!sE$!#6>/o!#6>-C!$6'%!#4n2nO1QB}!#4^7!un%1O3SC!$6_'Q!#4Q'o!{/&!#E%0~fp!ve+!s2$!{S'C!#KP021!sO,!s2%!sO+!%q8,!|#%!sO,!s2$!|#'C9!uB3!sl$!y3$!tk$a!vu%SC:!uU8o!uU,;!sw%!,v]&qO!#6j9pO!|7-C=!sH48!sH,OO3SC!+nU-O!sB%SC!,rZ0!s;&!,rZ3!uB$Q!t@2!,rZ0!sa&!,rZ0!s;&!,rZ3!sv$W!tn2!-hc'!#6j6r!#5~%C!$Z-%C!-hc7CF!sj'!#6j6!sj+G!sj&G!sj8!#kp1{!xa,!s2%!y2+IQ11Q!ya%C8QC!-o/=!sx1Z!xy'!&m>-\!s;'K!vK1!sS$!sE+!wC+!#HX-!yT&SC!+?8-!z-+!,A;1_!zM0!wC+!#kd-d!}c&!t8%!%H,-!s\$!{9&!#5n'o!#5n-C!#kv&C:!tg-!$X,1k!s>'S!#5^%!s|$nO2SCTO2SC!#GH-p!t:'l!s2&!#5a+!|B%!tD$!-h1MqO!#5a-!-h1A!sS$!#4a$!#H5$!#5a5!}W$!#5a-!-h10!sE$!#5a/q!#5a/!-h1&C!-#$+!#4M4qO!#4M+qO!#DS:!sL,!s2$!#DS9q!#4G'!{3$a!{F%!#4D7!s@%!#DS%!#DQ,~fr!x/%[!#6Z%r!tb&SC!#I}$2fs!#4e:r!{-0]!sH48!sH,!zX$!$7?-O!tF'!$7?-Q!s;'!$7?1!sS$!sE+!t@+!#8o-U!sa'!+?r-W!s;'c!sv1!sS$!sE+!tn+!#Fc$!#4e9t!#3y&e!#3y%e!#3y7!&hJ'!#4e6!sj+!#l_%C!&hJ7C!#kk01{!tu%!#4e%r!#4e,!#kk&C[QC\O2SC!%H\021!s`,!s2%!s`+!,>T&!z+%!sL,!s2$!#;P'!,o,=!tq1Z!zo%SC!+f$-\!s;'!+f$1!sS$!sE+!x<+!->--_!sa'!'fc-a!s;'!->-1!sS$!sE+!x<+!&;m-d!}`&!t8%s!u3-!s\$Q1f!}$'N!s2&!#5^,!$3i'h!sB&!tY-u!tz-!'bp1k!sy'l!s2&!#DN'!#G0-p!sd'x!#5n%!sO$!#5n&!#4c$2SCyO2SCz!wO?!#5q0sO!#5q-!&fRA!sS$!#4q$!&fR;!~c$!#5q-!&fR0!sE$!#5q/s!#5q/!&fR&!#4o1rO1QC!,gS8!uq%1O3SD!$3q'Q!#4T'sO!#DT521ft!{0+!s2$!{V'D!#4p'!{Y'!sO,!s2$!{Y'D!tq4!sl$!xh$!tB$a!vL%SD!&5V8s!u+,4O2SD!#k2$2fuO!#6B9tO!{j-D6!sH48!sH,OO3SD!$Ve-O!sB%SD!#k'-Q!s;'!%E#1!sS$!sE+!t@+!$Ve-U!sa'!${e-W!s;'!%E#1!sS$!sE+!tn+!'5&'!#6B6v!#5V%D!'5&%D!'5&7D!+_X?!sj+!+_X%D!+_X7D!+_X3!x_+!s2%!y0+!+_X3!ue&C!z$&!sR'SDDO2SDEQ11QD1QD!}A6O!}I2!#5r&!yH&!,60-\!s;'G!vt1!sS$!sE+!wl+!#g9-!y{&SD!#g9-!zU+!#g91_!zt0!wl+!#Ep-d!}a&!t8%!$Tg-!s\$!{`&!#5r's!#5r-D!#E~&D3!tg-!%g?1k!sf'l!s2&!#5_&D!%AI-p!sL-!s2$!#5\+!|c%!sX$P!w6?!#5Y0uO!#5Y,D!#FK$!#5Y;!sS$O3O2SD!#F`$!#5Y5!}z$!#5Y,DS!#5Y/!sE$!#5Y/u!#5Y-D!-dN%QD4!u-+!#4E4uO!#4E+u!#C~;u!#4B'!z\$a!zr%!#4?7!s@%!u#$!#C|+21fv!wq%U!#6&%v!{L+!#i5$2fw!#4`:v!zX0W!sH48!sH,!z&$!$5+-O!tF'!$Vk-Q!s;'!$Vk1!sS$!sE+!t@+!$5+-U!sa'!#i%-W!s;'!$V,1!sS$!sE+!tn+!#El$!#4`9x!#3t&_!#3t%_!#3t7`!sj'!#4`6!sj+!,/K%D!,/K6SD!-721{!tu%!#4`%v!#4`,!&7<1~!sO-~!sO0!%CX&DUQDVO2SD!#ez&!z&%v!z&-v!#;I,!&~|/O!|x8!#50&!zm$SD!+00-\!s;'!+001!sS$!sE+!x<+!+[K0!sa&!+[K0!s;&!+[K3!sv$a!sv,!x<$!+[K0u!#50,!+[K0!sc$f!|~'N!s2&!#50,!+[K0!t:/SDo!tz-!+[K3!}y+!s2%!#5C'!$RX-p!sL-!s2$!#5C+!#48$!sX$r!wI?!#5C0wO!#5C-!{0%!#5C;!sS$!#4C$!#FZ$!#5C5!~]$!#5C-u!#5C/!sE$!#5C/w!#5C/v!t{'!#4g0vO1QD!+ZG8!un%!|6$!&'w+!#4N'wO!#Cv2!{&%x!{&-x!{&-x!tH3xO!#61&!sq$a!u{%SDy!t[8w!t[,!#h5$2fyO!#5f9x!{60{!sH48!sH,!z`$!+&r-O!sB%SD!&4B-Q!s;'!%dn-S!sS&!sE+!t@'E!#h<-U!sa&E!zQ/W!s;'2!sv1!sS$!sE+!tn'E!#gO$!#5f9z!#4z%E!&Xi%E!&Xi7E!&Xi?!sj+!&Xi%E!&Xi7E!&Xi3!xZ+!s2%!#5=&E!&Xi3!sO,~!sO0!&Xi3!v6&:!y{&!sR'SE;O2SE<QD!,e&=!tC1Z!yf&E!,FI-\!s;'>!w?1!sS$!sE+!x7+!#f?-!zA&SE!,U]-!zs'EA!sv1_!{:0!x7+!,Un-d!}V&!t8%!+~{-!s\$!{~&!#5a'w!#5a-E!+%G&Dy!tg-E!uw1k!sf'l!s2&!#5N&E!#Fu-p!sL-!s2$!#5N+!}%%!sX$G!w6?!#5N0yO!#5N,E!#GM$!#5N;!sS$O3O2SE!#Gb$!#5N5!~E$!#5N,EJ!#5N/!sE$!#5N/y!#5N-E!&SJ%QD!';z+!#4:4y!#4:'!z0$a!zF%!#477!s@%1O3!#CC%!#5L$z!wI%L!#5O%z!#5O%SE!%c;&{!#4[:z!z00!%c;6z!yZ0!%c;0!tF&!%c;0!s;&!%c;3z!#4[$!t@1!%c;0!sa&!%c;0!s;&!%c;3!sv$W!tn2!%c;?|!#3o&!%c;%E!%c;7E!%c;?!sj+!%c;%E!%c;7E!%c;3z!{N+!s2$!#42'!%c;3!sO,~!sO0!%c;3!sO+!s2%!sO+\Q11QELQEMO2SE!%b{M!{u$SE!%b{0!s;&!%b{3!zr$\!|~+!x<%!%b{0!sa&!%b{0!s;&!%b{3!sv$a!sv,!x<$!%b{0y!#4`,!&V_-!s\$Q1f!sc%!s9$f!sS'!#4`%!%cA0!t:/SEf!tz-!%cA3y!wT+!s2$!#4s'!%cA0!sL,!s2$!#4s+!#3h$!sX$i!wI?!#4s0{O!#4s-!#F{$!#4s;!sS$!#3s$!#G8$!#4s5!~]$!#4s-l!#4s/!sE$!#4s/{!#4s/!'y,%!#4e2zO1QE!%c>8!un%!|6$n!ub+!#4N'{!#4N'oQ2a!t}5~!t}/SEp!|i%SEq!sN2}!sN1rQ1>!sQ'!$Qq&!sI$!#5O6|!zw0!$Qq6|!zI0!$Qq0!sB$SE!$Qq0!s;&!$Qq3|O1!sE+!t@+!$Qq0!sa&!$Qq0!s;&!$Qq3!sv$W!tn2!$Qq?~!#4c&!$Qq%E!$Qq7E}!sj'!#5O6!sj+!'v`%E!'v`6SF!$\N3|!|&+!s2$!#4U&F1!sO1~!sO-~!sO0!#4V021!sO,!s2%!sO+!$rs&!#;Z$!sL,!s2$!#J$&F4O2!s$;!t`1Z!|i%SF!%c/-\!s;'!%c/1!sS$!sE+!xT'F!#et-_!sa'!#et-a!s;'!#et1!sS$!sE+!xT'F!%bl-d!}\&!t8%!+x5-!s\$Q1f!sc%!s9$f!sS'!#5g$F!%bz'h!sB&!tY-!tz/!+I301k!sy'l!s2&!#5g&F!#F'-p!sL-!s2$!#5g+!#4\$!sX$@!wI?!#5g0}O!#5g,F!%bjA!sS$O3O2SF!%bj,ErO2SF!%bQ0!~{$!#5N/}!#5N-F!%bQ&!#5N1|O1QF!,FF8!uU%1O3SF!$D,+EqQEp!#4J+FFg00f8SFG!u8:p+01!,G7$3SF!#FA$2!s:&!v=7!~=$!z2-I!sH48!sH,!y\$!$,s-O!sB%SF!$O<-Q!s;'!'t31!sS$!sE+!t@+!$,s-U!sa'!+F5-W!s;'!+F51!sS$!sE+!tn+!$O3'!#4z5p+01!,fc&F!$O6%F!$O67FR!sm'!#4}5!sm0S!sm&S!sm8!+FR1{!t{%!#5$%~!#4-,!+FR1~!sO-~!sO0V!sO021!sO,!s2%!sO+!&Nx&!#5$$!sL,!s2$!#5$'!,uN=!t`1Z!|&%SF!#eD-\!s;'!#eD1!sS$!sE+!xZ+!#eD-_!sa'!#eD-a!s;'!#eD1!sS$!sE+!xZ+!&Nh-d!}6&!t8%_!u3-!s\$Q1f!sc%!s9$f!sS'!#5$%!#ER'h!sB&!tY-a!tz-!#e,1k!sy'l!s2&!#5$'!%^b-p!sL-!s2$!#5$+!#3u$!sX$d!wI?!#5$/!~A+!#5''!,D5,FHO2SF!,Ct:!~h+!#CV,F!,Cw/!sH+!#51-!s;&!#54,!,C}&!#541~O1QFa!#547!ua%!|A$!#FL'!u#$G!t50!,^p&SFj!s>3!ue+!#F%$2!sU+!#5,5!vB/!y$%l!sK48!sK0!yg$!$,H-O!sE+SF!/ki-Q!s>-!+m31!sY'!sK/!tO+!$,T-U!sj-!#fI-W!s>-r!t&1!sY'!sK/!u-+!#5B$!#5K<!,jg&F!&KM%F!&KM7F!&KM>!sm0!&KP%F!&KP7F!&KP2!t~+!#5N$!u?+!#4W%x!sU1~!sU1~!sU3!&K\2!sU0!s5+!sU+!%]:&25Q26!sR1!s5'!#5c'!&Gg,O!}@:!#5c&!#:2%!+iJ0!s;&!+iJ3~!#5c$!#;?0!+iJ0!sa%G!#eV-a!s;'1!sv1!sS$!sE+!xr'G!#eg-df~!#5c+G!&nP0!sc$f!#8_&N!s2&!#5c+G!+iJ0!t:/SG5!tz-!+iJ3!#:Q+!s2$!#5c&G!#FG-p!sL-!s2$!#5c+!s?$!sX%8!wI?!#5c3!,]F&!~|$G!#G3$<!#AV=!,WQ$3O2SG!#G:$!#6#8A!#6#1G;Q1<QFjQFkO2SG<!td'!#5Y/!yi'G!+gx8!uZ%1O3SG!%<8'SG>QFjf3!0-g$!tT3B!tT/SG?f3!0@I$>Q10!#5[%DO!#5[<!,HW/G!,@;5!sK0!y_$!,@>/!sE+SG!,@A/!s>-!$NE1!sY'!sK/!tO+!+iE-U!sj-!+iH-W!s>-!+iK1!sY'!sK/!u-+!$-|$!#5[<!,Pt&G!/>T%G!/>T7GI!sm'!#5[9!sm+!,:&%G!,:&6SG!/>I0!#5L$!uK&L!#5^+!,P{&SGMO2SG!$-k1~!s[-O!#5d+!s[,PO2SG!%~L0!#5X$!s[&R!#5j+!s[,SO2SG!%9f&!#5m'!sX&U!#5p+!,RA&SGVO2SGWO2SGXO2SGYO2SGZO2SG[O2SG\O2SG]O2SG^O2SG_O2SG`O2SGaO2SGbO2SGcO2SG!'7>1Zp!{D%O2SG!$f--\!s>-f!xm1!sY'!sK/!yq+!#~v-_!sj-!#_T-a!s>-i!t&1!sY'!sK/!yq+!$fT-d!sE&!tG+!&gs-!sb'Q1f!t9-l!sB$f!s_-OO2SGmO2SG!#~Y/!tR6SGo!uF1!#~b2!sA-q!#6{$!sl+nO2SGrO2SG!{y/p!sX-t!#7/$!sX+!#72%!sH+O2SGuO2SGvO2SGwO2SGxO2SGyO2SGzO2SG{O2SG!yn$}O2SG~O2SH0O2SH!#4B7:p!#4^$!#7V+H!#7~$!#7V>!,@c$3SH3O2SH!#:=$!#7Y8D!#6'/H5O2SH6!#F]2!sK$=O3SH7!s>3!tc+8O2SH9O2SH:O2SH;O2SH<!#895CO1QG!$#j7!va,!tY$=O2SH>O2SH?O2SH@p+01@Q10QGdQH?!s/$@QGcf}!s1$AQGbf{!s1$BQGafq!s1$CQG`fo!s1$DQG_fm!s1$EQG^fk!s1$FQG]fi!s1$GQG\fg!s1$IQG[fI!s1$KQGZfG!s1$NQGY!s/$LQGMfCfBO4!s5$QQGX!s/$OQGPf?f>!s>&TQGW!s/$RQGSf;f:!s>&UQGVf7f6O4SHAO4!s$;SHBQ10QH1QH>!s^$eQH0fe!s1$fQG~fc!s1$gQG}fa!s1$hQG|f_!s1$iQG{f]!s1$jQGzf[!s1$kQGyf!u:%nQGx!s/$lQGmfUfT!tk&pQGwfS!s1$sQGv!s/$qQGrfOfN!sI&tQGufKfJ!u,;C!u,$<QH=!s/$2QH;fy!s1$4QH:g00fTSHDQ1>QH3f0O3SHE!sD$6QH9Q10!ze8!,R5/!#9,$QH5!#[+'Q1>f2i213H38pB0121QH5f1!s1%O4SHFQHDQH7QH8f!{~$G!t{%f8!u,'i223H28pB2122i232H5!s2$3i242H3!sp$4QFk!#?[%!#?<;!zf4!x4/!v9BQ!v#/HFg00fnSHH!u-/I!u-3!u#%!ty%!ts%fpO6i252H4!s6$5QFHQFG!#Bd$QG>QFj!u$,BO!#A><!,{j/HJ!sK48!sK0OO3SH!#]k-O!sE+SH!$dR-Q!s>-!%-/1!sY'!sK/!tO+!#]w-U!sj-!#{i-W!s>-!,MD1!sY'!sK/!u-+!#>N$!#A><!-+U&H!-T[%H!-T[7HS!sm'!#A>9!sm+!+Ml%H!+Ml7H!#]o1{!uK-V!#A>+!-+S&SHWO2SH!+M42!s[-Y!#A>+!s[,ZO2SH!#{'2!s[-\!#A>+!s[,]O2SH!#zO&!#A>'!sX&_!#A>+!-,n&SH`O2SHaO2SHbO2SHcO2SHdO2SHeO2SHfO2SHgO2SHhO2SHiO2SHjO2SHkO2SHlO2SHmO2SH!-tb1Zp!#UJ'H!$\e-\!s>-p!xm1!sY'!sK/!yq+!#VN-_!sj-!%iN-a!s>-s!t&1!sY'!sK/!yq+!#uA-d!sE&!tG+!,@|-!sb'!#@b%!t9&v!sB$f!s_-OO2SHwO2SH!y|+h!sH,!tw1y!uF1!&Xc0!#@B$!sA&{!#A>+!-6n&SH!xb$!$:y-p!sX-~!#A>+!-6z-!sH+O2SI0O2SI1O2SI!s5$3O2SI4O2SI5O2SI6O2SI7O2SI8O2SI9O2SI:O2SI!#pk'!#A>3!#E:&WNO3SI!#pd$!#A>>!#?5$3SI=O2SI!#pl$FQ1>QG?O2SI?!#@w2B!#@w&I@!s>3!tD+AO2SIBO2SICO2SIDO2SIE!#@w5AO1QHy!#@w:!vB%1O3SIFO2SIGO2SIHO2SII!#@`$HnQIH!s/$JQHm!#@i$HKQHl!#9#%LQHk!#@i$HMQHj!#@i$HNQHi!#@i$HOQHh!#@i$HPQHg!#@i$HQQHf!#?'$HSQHe!#@i$HUQHdf!#9s$XQHc!s/$VQHWfAf@!#>4$H[QHb!s/$YQHZf=f<!s>&^QHa!s/$\QH]f9f8!s>&_QH`f5f4O4SI!#>i9O!sC$KQ10QI;QI!tY%oQI:!#@i$HpQI9!#@i$HqQI8!#@i$HrQI7!#@i$HsQI6!#@i$HtQI5!#@i$HuQI4fW!s1$xQI3!s/$vQHwfSfR!tk&zQI2fQ!s1$}QI1!s/${QH|fMfL!sI&~QI0fIfH!u,;L!u,$EQIF!s/$<QIDfw!s1$>QICQHHQ1>QI=f!xQ$M!s?$?QIBQ!#@o9C!#@o-SIN!#tl%IOQG?!#t{+IPQ1>f4f0O1QIN!s/&1>f1!#@F&63H39!s3$6pB0123!#@8-f5!s/$!#AP$212!s+%6SIQ!sR%O4SIRQHDQI@QIAf0O3SIS!uf%f6!up'!#A@'Q!#?+/!zu1!xC/!vHC!v;/IRQHH!tM/T!tM9fpO!uV%5fs!s0&!#Cs$2foO5i273H37!s7$7i283H3!s^%8f1O5i293H3!s[%9!s[&2O5i2:3H35!s7$:i2;3H32!s3$;f1O!s=%8!sT/<3H3!#BP$<i2=3H30!s3$=!sT+;!sT/>3H3!tp%>i2?3H!tH&?!sT+=!sT&0!s6&?i2@3H!x4&@!s=+2i2A3H!uc&A!t&%B3H2!uc%Bi2C3H2!uc%C!t&+@!sT/D3H2!s=%Di2E3H!#De%E!sT+C!sT&!tA'Ei2F3H1!u#%F!sk%G3H2!v<%Gi2H3H2!us%H!sk+A!sT&!sk'Hi2I3H1!v`%I!s=+Fi2J3H1!u4%J!s=+Ii2K3H1!us%K!s=+Ji2L3H1!s3%L!s=+Ki2M3H1!ul%M!s=+Li2N3H1!uU%N!s=+Mi2O3H1!u4%O!s=+Ni2P3H1!vw%P!s=+Oi2Q3H1!uU%Q!s=+Pi2R2H!v1%R!s<+Qi2S2H!uZ%S!s<+Ri2T2H!uY%T!s<+Si2U2H!uX%U!s<+T!s+$3!s6+U!s+$5!s6+!#IY&!s6'5i2V2H!uB%V!s<+4i2W2H!uA%W!s<+Vi2X1H!s1$X!s;+Wi2Y2H!uU%Y!s<+XQ2^Q2!0c`+\Q2`Q!0wA/!0cG$!0c'$!0`}$!0`n$!0`N$!0`?$!0`0$!0_h$!0Zs$!0Z5$!0Yj$!0YG$31Q3!#i/5O!#i70!0`?$!0`0$!0_h$!0_Y$!0_J$!0_&$!0^n$!0^E$!0]{$2xQ2y!s|?d!s+$e!s+$fQ2!'G]&3!%Gp,3VQ3!#~U$!0Ke'34Q3U!sO%!0J\'\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!vP$!0C5$!0Bk$3fQ3!+3S>!0IM$!0I%$3ZQ3!+Gr&!0>Z$Q2aQ4=Q4!#@c$!013'!00l'4!#k4&4!%9G6!/u8-!s]$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$G!s+$I!s+$J!s+$K!s+$LQ4M!u>7!tu+pQ4!+;'&!/oB%!/n{$!/n_%NQ4!,:I'Q!/lk'!#D+0!/Lx'W!00F%!/l:$4sQ4!%FC%Q4x!t=%5JQ5!#Q@$!/UW'!/U8$!/Tt$!/RM'5!&<8,!sB'M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$U!s+$!y+$!/JB$!/Iw$5ZQ5!0mv9!td$dQ5!#uR$!/<_'!/<@$!/;|%!|%$!/91+!zw0!/;8%!/6W$!/67$!/6$$!/5q$!/5Q$!/5=$!/4l$!/4J$69Q6:!t\96_Q6!&fS&!-|>%!-{w$!-{[%!{7$!-xk$6!{7$6=Q6Y!sn26_Q6c!st$dQ7!#v1$!-d7'!-cp$!-cT$!-a,$!-`a$7!tn$77!sz$dQ7!&3N3!-_u%!-_f$!-_F$!-_7$!-_$$!-^`$!-Z4$!-YN$!-Y'$!-X`$7DQ7E!sx3O!uj&7LQ7!#jp$!-Lj'!-LK$!-L/$!-IQ$!-I,$7g!s+$h!s+$!-L8&7`!s~6!-KF%i!s+$j!s+$k!s+$l!s+$m!s+$!{S$!-D^$7qQ7r!tl78DQ8!$94%!,z[$1Q!-5@$!-4|$!-2:$!-1n$8F!s+$!}E$!-5,$!-4v'8?!tr5O2Q!-2xB!,hu$!09a=F!#Eu-O2!$=-/!sB$!$=-/F!$-x,!uV+hQ8!#m'$!,x?'!,wx$!,w\$!,tO$!,t'$8!vT$8!vT$!,we$!,wV$!,w6'8!$1q7O2Q!,w~4!t9$Qf!,iS-!sI$!#\7%!,fk&1Q!,s}$!,s]$!,o1$!,nK$!,n$$!,m]$8xQ8!#9H5!uU$~Q9!#u^$!,bi'!,bJ$!,b-$!,^j$!,^F$9!yI$9M!s+$!x?$!,b$$!,a`$!,aQ'9!&Xb7!t>$!,`q%N!s+$O!s+$P!s+$Q!s+$R!s+$T!s+$UQ9!%B11Q2aQ9xQ9!$KI$!,L~'!,L_$!,LC$!,Hs$!,HO$9y!s+$z!s+$r!s+$!v<$!,Ku$!,Kf$!,KW'9!+xg=Q!,IG<L!yt>L!yt4L!yt0Q2aQ:JQ:!&43&!,8Z%!,8;$!,7w$!,4+$!,3`$:!vA$:!vA$!,8$$!,7q$!,7Q$!,7B$!,73$!,6k%0Q:E!uK=O2Q!,831!,$0%!s8+W!s8-!zV+!sM$!sB+!#<v,!,/y$!,/;$!,-p$!,-M$:ZQ:!#9S3!uq$^Q:!$oJ&!+|[%!+|<$!+{x$!+wv$!+wR$:}!s+$!yR$!+|%$!+{r$!+{R$!+{C$!+{4$!+zl%!+yw&:!%{P=!tV$!+z7$!+vZ$!+v:$!+u~$!+uU$!+u3$;6Q;!'S$/Q2aQ;ZQ;!#bc$!+h8'!+gq$!+gU$!+cG$!+b{$;Z!s+$!sT$!+g^$!+gO$!+g/$!+fx$!+fi$!+fI%V!s+$!+eE&;!#@0;!t^+!+ca1R!z74R!z7-!u4$wQ;!wB'!+Tk%!+TL$!+T0$!+OW$!+O3$<!sD$<!v4%!w<$!+T&$!+Sb$!+SS$!+SD$!+R|%!w~$!+Qu$!+QU';q!u:CO2Q!+TG1S!z;7!t{$WfS!z;2!+LA$!+K[$!+K8$!+Jm$<:Q<!,>81Q2aQ<<Q<!$E\$!+A}'!+A^$!+AB$!+<Z$!+<6$<]!s+$!y=$!+AK$!+A<$!+@t$!+@e$!+@V$!+@6%!x'$!+?2$!+>j$!+>['<!x7DO2!+<B'!+;z$!+;f$!+;=$!+:s$<dQ<!,Wh,Q2aQ=0Q=!vG%!+-z'!+-[$!+-?$!+%H$!+$|$=:!s+$;!sD$!wo$!+-9$!+,q$!+,b$!+,S$!+,3$!++;$!+++$!+'d$!+'U$!+'F'<!/Z[IQ!+-Q4!ty$W!'o@/!t%$!'Z^$@!s+$A!s+$B!s+$CQ=!,H#/!uq$bQ=!%m#&!'u2%!'tk$!'tO$!'o8$!'nl$=f!s+$g!s+$!we$!'tI$!'t%$!'sr$!'sc$!'sC%!xg$!'r?$!'qw$!'qh$!'qY$!'q9'=!0sDK!sZ&!uy&d!'nu&!#=m%!'nv$!'nT$=kQ=!%L0'Q2aQ>6Q>!$;_$!'cI'!'c&$!'bf$!'];$!'\o$>!vQ$>!vQ$!'bo$!'b`$!'b@$!'b1$!'az$!'aZ$!'`b$!'`S$!'`3$!'_|$!'_m$!'_M$!'_9'=}O2!s$K!t-'E!s+$G!s+$H!s+$I!s+$JQ>!+I-,!u\$dQ>!#BF&!'Wc%!'WD$!'W$$!'M-$!'Lb$>m!s+$n!s+$!}L$!'Vz$!'VZ$!'VK$!'V<$!'Ut$!'R#$!'Qp$!'QP$!'QA$!'Q2$!'Pj$!'PV$!'PK$!'P%$!'O^$>i!s+$!yI$!'U:$!'To$!'TL$!'T%$>]Q>!,8hA!s$AQ>!$n#0\O1Q!'MO$O2Q>p!#=-+h!s=&!sK&O2Q1_!s/'!sf+=Q1k!'VS,!s2$!$B@%!sI-p!sI-!s2$!$B=+!s?$!tl-2aQ>vQ?!$b/$!'I6'!'Ho$!'HS$!'BW$!'B3$?C!s+$D!s+$!t@$!'HM$!'H,$!'Gv$!'Gg$!'GG$!'FO$!'F@$!'Ex$!'Ei$!'EZ$!'E:$!'D~$!'DU'>!/4[O!'HQ%!'@8$!'?m$!'?J$?JQ?!zD+Q2aQ?hQ?!zB'!'8A%!'7z$!'7^$!'1S$!'1/$?!zB$?!zB$!'7g$!'7X$!'78$!'7%$!'6r$!'6R%!z0$!'5N$!'5-$!'4w$!'4h$!'4H$!'44$!'3c$!'3T+!/P>QQ!'4K+rQ!',C&Q!y42!'1u+!s2$!y4'?!{+$Q2aQ@1Q@!$I+$!',@'!'+y$!'+]$!&z]$!&z9$@!~B$@F!sD$w!s+$x!s+$y!s+$z!s+${!s+$|!sP$!xd$!'#J$!'#&$!&~s$!&~d$!&~D$!&~0$!&}_$!&}=$!&}2$@!yx%~!s2$!td$!'&L$!'&%$!'%^$@5Q@!00KU!s$,Q!''q4!&o=+!s2$!$PA%!sL1~!sL-~!sL;21!sL,!s2%!sL/!$_i&!sI,!s2$!$Q+%!tl&2aQ@cQ@!#Uh&!&wT%!&w5$!&vq$!&p@$!&ot$@!{6$@!zx$!&vz$!&vk$!&vK$!&v<$!&v,$!&ue%!{+$!&ta$!&tA$!&t2$!&s{$!&s[$!&sG$!&rp$!&ra$@!zx$@HQ@!1-4=!s$9Q!&sy'd!#~g'Q2aQA:QA!#a8$!&l5'!&kn$!&kR$!&a^$!&a:$A!y8$A!y8%r!s+$s!s+$t!s+$!zv$!&jf$!&jF$!&fQ$!&fB$!&ez$!&ek$!&e\$!&e<$!&e$$!&dW$!&d5$!&cj$A!z^%!{B$!&id$!&iA$!&hv$!&hS$A0QAB!upE!s$=Q!&eO4!&j=+!s2$!#7v6!sI%ACO!y<&AHQA!#g&&!&]y%!&]Z$!&]>$!&V9$!&Um$A!x:$A!x:$!&]G$!&]8$!&\p$!&\a$!&\R$!&\2%!yT$!&['$!&Zc$!&ZT$!&ZE$!&Y}$!&Yi$!&Y@$!&Y1$!&Xf$A!yT$AEQANO2!s$S!&]H&!{H$AiQA!#gz'B8QB!$U#$!&Op'!&OQ$!&O5$!&GM$!&G%$B!x2$B!yt$!&O>$!&O/$!&Ng$!&NX$!&NI$!&N%$!&LN$!&L?$!&Kw$!&Kh$!&KY$!&K9$!&J}$!&JT$!&JE$!&Iz$!tb%!&N,'AsO2!s$UQ!&Jn1!&T_+!s2$!#=P+!&F:&!v0%>QB!$v-$!&C+'!&Be$!&BI$!&9{$!&9W$B!wf$B!wf$!&BR$!&BC$!&A{$!&Al$!&A]$!&A=$!&>|$!&>m$!&>M$!&>>$!&>/$!&=g$!&=S$!&=&$!&<s$!&<P$B!y4$!&AA$!&@['BFO2!s$WQ!&H;'!&9p&!up$qQB!'@v&!&88%!&7q$!&7U$!&,U$!&,1$C!x+$C!x+%!{f$!&7O$!&7/$!&6x$!&6i$!&6I$!&2i$!&2Z$!&2:$!&2'$!&1t$!&1T$!&1@$!&0o$!&0M$!&0&$C!tX%m!s+$o!s+$p!s+$q!s+$r!s+$sQC6!unE!s$=Q!&6/4o!#9h,o!#9h8!sI,!s2$!#9h'Q2aQCSQC!+D1&!&+:%!&'s$!&'W$!%z`$!%z<$C!xb$C!xb$!&'`$!&'Q$!&'1$!&&z$!&&k$!&&K$!&#g$!&#X$!&#8$!&#%$!%~r$!%~R$!%~>$!%}m$!%}^$!%}5$C!z0$!&&O$!&%i$!&%F'C<O2!s$YQ!%~P'p!#6c%!ux$xQC!$gs$!%yM'!%y-$!%xj$!%ng$!%nC$C!~H$C!xd%!|j$!%xd$!%xD$!%x5$!%w~$!%w^$!%t%$!%sr$!%sR$!%sC$!%s4$!%rl$!%rX$!%r/$!%qe$!%qB$C!z+$!%wb$!%v|$!%vY$!%vN$!%v'$ClQD0!unE!s$=Q!%rA'r!#3p-r!#3p$Q2aQDCQD!#kn$!%mG'!%m$$!%ld$!%cJ$!%b~$DS!s+$!yd$!%lm$!%l^$!%l>$!%l/$!%kx$!%kX$!%hK$!%h<$!%gt$!%ge$!%gV$!%g6$!%fz$!%fQ$!%fB$!%ew$D!yN$!%k\$!%jv$!%jS$!%j&+5O2!s$[Q!%k/'u!#3~,DeQD!$\w$!%bg'!%bH$!%b+$!%X/$!%Wc$Du!s+$!x<$!%b5$!%a~$!%a^$!%aO$!%a@$!%`x$!%]C$!%]4$!%\l$!%\]$!%\N$!%\-$!%[r$!%[I$!%[#$!%Z\$D!y\$!%`|$!%`>$!%_s$!%_P$!%_E$DfQDw!unE!s$=Q!%`51w!#3X,w!#3X'Q2aQE:QE!$@y$!%WE'!%V~$!%Vb$!%L}$!%LY$E!xV$E!xV%!|h$!%V\$!%V<$!%V,$!%Uv$!%UV$!%Q~$!%Qo$!%QO$!%Q@$!%Q1$!%Pi$!%PU$!%P+$!%Ou$!%OR$E!y|$!%UZ$!%Tt$!%TQ$!%T-$E!zT%x!%M9,!s$WQ!%Td'y!yN-ELQ!%Lr2!%LS$!%L7$!%B:$!%An$E!xX$E!xX$!%L@$!%L1$!%Ki$!%KZ$!%KK$!%K'$!%GN$!%G?$!%Fw$!%Fh$!%FY$!%F9$!%E}$!%ET$!%E2$!%Dg$E!y~$!%K/$!%JI$!%I~$!%I[$!%I8%]Q!%Ar+!s$W!us$o!u|$qQ!%AG2!%A$$!%@d$!%6O$!%6'$F!x2$F!x2%!|R$!%@^$!%@>$!%@/$!%?x$!%?X$!%;c$!%;T$!%;4$!%:}$!%:n$!%:N$!%::$!%9i$!%9G$!%8|$F!yX%!z<$!%>v$!%>S$!%>0$!%=e$F4QFE!ubE!s$=QEqQFFQ!%6k$!%6L5!%6,$!%5i$!%'K$!%'@$F!wu$F!wu$!%5r$!%5c$!%5C$!%54$!%4}$!%4]$!%0b$!%0S$!%03$!%/|$!%/m$!%/M$!%/9$!%-h$!%-F$!%,{$F!y=$!%4^$!%3u$!%3R$!%3/$!%2d$FXQFi!ueE!s$=!uv$!$ZT&!u|+!$&{%!%&y$!%&Z$!$wd$!$w=$G!x%$G!x%%n!s+$o!s+$p!s+$q!s+$r!s+$!yw$!$|{$!$|l$!$|L$!$|=$!$|-$!${f$!${R$!${%$!$z_$!$z<$G!yO%!zQ%!z3$!%#}$!%#T$!%#'$F{QG=!ubE!s$=SIU!$x7+!$wp>!$wN$!$w/$!$j>$!$il$H!u$$H!vB%!|A$!$v{$!$vU$!$vC$!$v1$!$uc$!$pf$!$pT$!$p-$!$ot$!$ob$!$o<$!$n}$!$nE$!$mr$!$mC$G!}7$!$ud$!$t{$!$tL$!$su$!$sF$GWQH=O2SIVO2SIWO2SIXO2SIYO2SIZO2SI[O2SI\O2SI]O2SI^O2SI_O2SI`O2SIaO2SIbO2SIcO2SIdO2SIeO2SIfO2SIgO2SIhO2SIiO2SIjO2SIkO2SIlO2SImO2SInO2SIoO2SIpO2SIqO2SIr!|o$Q10QG@QIq!$je%AQIp!$Hv$H2QIo!$Po%4QIn!$c-+ImQHF!s2$9QIlQH!$jG$BQIk!$kG'Ij!$k1%DQIi!$i5%EQIh!$hw%FQIg!$hl%GQIf!$Nv$GeQIefu!s1$fQId!$l1%gQIc!$ks%hQIb!$iw%iQIa!$ia'I`!$iV%kQI_fU!s1$nQI^!s/$lQGm!$OH+GpQI]fK!s1$sQI\!s/$qQGr!$RS+GvQI!tj%tQGu!$lI,IQIZ!$jD%KQIYfO!s1$NQI!$lw$LQGMfEfD!$m7'I!uM%OQGP!$SA+GTQIV!s/$RQGS!$SA+!y:$QHAfrO4!s$OSIs!s71pB212:!s+$KpB012R!$i7E!x|nIQ!t`Ef]!$N~%O!$hv/!~V$Q!$hv2!$hT$!$h5$!$[D$!$Zr$I?!s+$!~>$!$h;$!$h%$!$g[$!$gI$!$g7$!$fi$!$al$!$aZ$!$a4$!$`z$!$`h$!$`B$!$`'$!$_K$!$^x$!$^I$I!tX%S!s+$U!s+$X!s+$[!s+$^!s+$aQ!$Zt$tO2SIuO2SIvO2SIwO2SIxO2SIyO2SIzO2SI{O2SI|O2SI}O2SI~O2SJ0O2SJ1O2SJ2O2SJ3O2SJ4O2SJ5O2SJ6O2SJ7O2SJ8O2SJ9O2SJ:O2SJ;O2SJ<O2SJ=O2SJ>O2SJ?O2SJ@O2SJA!$TO%JQJ@!$\2%KQJ?!|u%I<QJ>!}_%I>QJ=!$TD+J<!s/$OQ!$Vz@:!$Vs,KQG?Q!$VS%KO4SJB!si$BQJ;QI!|D$HLQJ:!$]T'J9!$]>%NQJ8!$[B%OQJ!$[+&PQJ6!$Zy%QQJ5!~4%HoQJ4fs!s1$pQJ3!zO&qQJ2!$^$%rQJ1!$\+%sQJ0!$[n+~!$[c%uQI}!}{%HxQI|!s/$vQHw!$u2$!s5$zQI{!$xW$H}QIz!s/${QH|!~i,I1QI!vk%~QI0!$^V,SQIx!$\Q%UQIwf!vn$HXQIv!s/$VQHW!$y:+H[QI!wN$!$_D$!$xz'H^QIt!s/$\QH]!$y'$!s5$aQIFQIJfp!|n1!s$CSJC!s71!~u+Q!|z0!yC^!x[0TQ!t?9!~T,fc!$Z^/:f[!$Q:%!$S7$Cf2!s6&!$Ss$>!$V`':!sF&6!s6&!$S}$?f5!s6&<!s+$D!sF+!$Z,&!sF'>!sf&4!s6&!$Yw$Bf3!s6&?!sf&!tN'2!sV2B!s+$A!s6+!$Y[$E!sf+D!s+$G!sf+!$YM&!s6'E!s+$H!s6+G!s+$F!s6+!$Y8$I!s6+!$Th$J!s6+F!s+$L!s6+I!s+$M!t^+J!s+$N!s6+!#6n$O!s6+L!s+$P!s6+M!s+$Q!s6+N!s+$R!s6+O!s+$S!s6+P!s+$X!s6+!~M%U!v~+R!s+$3!sF+S!s+$5!s6+T!sf2!$X9$4!v^+!$X9$V!uV+!s+%X!s6+!y`%W!x~+V!sF&!$X$'!s+$!$Wz,O4Q1!''3%g00gHg00hcSJDf2f1f0O3SJEO1SJF!#9a$!$Q4/6g00j?SJGQ!sJ%HO!$D|1!$Sc/Q!sF,O!sF6:QJ!/8G&W!1[JB!sQ&!$Hh=!sH$!$As01!$:e-!sF$SJI!$:i-JI!$:e+1!#jm'O!u-$SJJ!s<0Q!s<&K!s<&!$4%&JJQJK!$Gy7!sW&L!sm0W!s<&M!sm3LQJM!vJ1!sW%Zg00kZ!w6&NO1SJO!sw0\Q!s<%P!sw3OQJP!tf7_!sW&Q!sm0a!s<&R!sm3QQJR!x27d!sW$!t,/!sr$JRQ1f!sr&SO2!s9$S!#wl%!t?,hQJS!s~$SJTQ!tX+!#u4+!sg&U!#[w$JU!#u4-!#o]+!sL&!%{\%JV!yD&J!+9I%!sQ$!%$Z8QJGQJDf4f3f2O3O1SJ!,M=&J!%{f%J!-|4;!%$e8Q!sh,!/|k%JY!sh;!sb+{!x{&Z!sX&Z!$#-8!sL&!/Mb%J[!$#-8!sL&\!sL&\!sL425Q26!sL&!,|<%J]!&H$6J[QJT!$wV4JQO!'&=,!s$YQ2^O2eQ1Fg00m5!yT$!y3$!}>$!t7+EO!&V-&2O1!2kc$nP!%Kj$1g010!$qu$!s2$!2E5$g013?f1f!#iO/ei2Z1rpB012Zi2[1c!s1$[i2\1s!s1$\o").
Qed.
  Lemma LRNGq_mk : forall s c r, SRNGq s -> CINV c -> RINV r -> WINV s -> CROSS c r -> LRNGq NI NO WN TOT0 (mkW s c r).
  Proof. intros s c r A B C D E. apply LRNGq_iff. tauto. Qed.
  Lemma LRNGq_S : forall s c r, LRNGq NI NO WN TOT0 (mkW s c r) -> SRNGq s.
  Proof. ltac2:(KReplay.run1z (kr_t_InflateInv ()) [] "##1\p%1p'2g0000S10g001WS11g0036S12g00m5S13p,2NIp,2NOp,2WNp,4TOT0g00hcS14f2f1f0O3O5S15Q10Q11Q!sb$50S16Q15Q16g005KS17f3O1!s5%nPS18f2!s5&105S19f1!s5'1ZS1:f3O1g013?S1;f2f1O2!s$'pB1!u$$<Q16Q17!sm&Q18!sh&Q19f0!s0&:!sD%;!ts$!sh+Q!uL;Q14f3!t<$!uG$=!t9%Q1=!t9&4!t9+3!t9+!tM':!sD%;f3f!t7+O2S1>!sk%g014e!vL'f1n20010!s#$12!s-%0i201rpB0120i211c!s1$1i221s!s1$2!v~+Q1<pB1120!s+$1!s+$2f0f!u4'4Q1>g00e[S1?Q17f5!u-+!u8'9!u8+:!sD%;f4f3!v?,!sZ&!sa/!s0'9!sk+:f6!sa%5f4!sa,?Q18!s?%!sS$!s]':f7!sS%6f5!t4,!s:$!sU/!s0':f8!sU%7f6!t$-9!sX%!sG$9!sG%8f7!st'!s8$!sI/:!sI%9f8!sh+:f;!s;%:f9!s\%!s6$!s=+;f:O2f7i232H4!w>$3i242H2!s2$4f0O5i252H3!s6$5i262H1!s2$6f0O5!sL%i271H!s1$7!s;+6i282H0!s2$8!s<%2127!s+$8!sR%!xk%!xf%!xa%o").
Qed.
  Lemma LRNGq_C : forall s c r, LRNGq NI NO WN TOT0 (mkW s c r) -> CINV c.
  Proof. ltac2:(KReplay.run1z (kr_t_InflateInv ()) [] "##1\p%1p'2g0000S10g001WS11g0036S12g00m5S13p,2NIp,2NOp,2WNp,4TOT0g00hcS14f2f1f0O3O5S15Q10Q11Q!sb$50S16Q15Q16g005KS17f3O1!s5%nPS18f2!s5&105S19f1!s5'1ZS1:f3O1g013?S1;f2f1O2!s$'pB1!u$$<Q16Q17!sm&Q18!sh&Q19f0!s0&:!sD%;!ts$!sh+Q!uL;Q14f3!t<$!uG$=!t9%Q1=!t9&4!t9+3!t9+!tM':!sD%;f3f!t7+O2S1>!sk%g014e!vL'f1n20010!s#$12!s-%0i201rpB0120i211c!s1$1i221s!s1$2!v~+Q1<pB1120!s+$1!s+$2f0f!u4'4Q1>g00e[S1?Q17f5!u-+!u8'9!u8+:!sD%;f4f3!v?,!sP&!sa/!s0'9!sk+:f6!sa%5f4!sa,?Q18!s?%!sS$!s]':f7!sS%6f5!t4,!sN$!sU/!s0':f8!sU%7f6!t$-9!sl%!sG$9!sG%8f7!st'!sY$!sI/:!sI%9f8!sh+:f;!s;%:f9!s\%!sK$!s=+;f:O2f5i232H4!w>$3i242H2!s2$4f0O5i252H3!s6$5i262H1!s2$6f0O5!sL%i271H!s1$7!s;+6i282H0!s2$8!s<%2127!s+$8!sR%!xk%!xf%!xa%o").
Qed.
  Lemma LRNGq_R : forall s c r, LRNGq NI NO WN TOT0 (mkW s c r) -> RINV r.
  Proof. ltac2:(KReplay.run1z (kr_t_InflateInv ()) [] "##1\p%1p'2g0000S10g001WS11g0036S12g00m5S13p,2NIp,2NOp,2WNp,4TOT0g00hcS14f2f1f0O3O5S15Q10Q11Q!sb$50S16Q15Q16g005KS17f3O1!s5%nPS18f2!s5&105S19f1!s5'1ZS1:f3O1g013?S1;f2f1O2!s$'pB1!u$$<Q16Q17!sm&Q18!sh&Q19f0!s0&:!sD%;!ts$!sh+Q!uL;Q14f3!t<$!uG$=!t9%Q1=!t9&4!t9+3!t9+!tM':!sD%;f3f!t7+O2S1>!sk%g014e!vL'f1n20010!s#$12!s-%0i201rpB0120i211c!s1$1i221s!s1$2!v~+Q1<pB1120!s+$1!s+$2f0f!u4'4Q1>g00e[S1?Q17f5!u-+!u8'9!u8+:!sD%;f4f3!v?,!sF&!sa/!s0'9!sk+:f6!sa%5f4!sa,?Q18!s?%!sS$!s]':f7!sS%6f5!t4,!sD$!sU/!s0':f8!sU%7f6!t$-9!sl%!sG$9!sG%8f7!st'!sB$!sI/:!sI%9f8!sh+:f;!s;%:f9!s\%!sn$!s=+;f:O2f3i232H4!w>$3i242H2!s2$4f0O5i252H3!s6$5i262H1!s2$6f0O5!sL%i271H!s1$7!s;+6i282H0!s2$8!s<%2127!s+$8!sR%!xk%!xf%!xa%o").
Qed.

End LRNGstruct.




Definition term_ok (ty : codetype) (maxb : Z) (e : Z) : bool :=
  let op := code_op e in let b := code_bits e in let v := code_val e in
  (1 <=? b) && (b <=? maxb) &&
  match ty with
  | LENS => ((op =? 0) && (v <? 256))
            || ((16 <=? op) && (op <=? 21) && (3 <=? v) && (v + Z.shiftl 1 (op - 16) - 1 <=? 258))
            || (negb (Z.land op 64 =? 0) && (Z.land op 16 =? 0))
  | DISTS => ((16 <=? op) && (op <=? 29) && (1 <=? v) && (v + Z.shiftl 1 (op - 16) - 1 <=? 32768))
             || (negb (Z.land op 64 =? 0) && (Z.land op 16 =? 0) && (Z.land op 32 =? 0))
  | CODES => (op =? 0) || (op =? 64)
  end.

Definition is_linkop (op : Z) : bool := (1 <=? op) && (op <=? 15).

Definition root_ok (ty : codetype) (rd : Z -> Z) (root ext : Z) (e : Z) : bool :=
  let op := code_op e in
  if is_linkop op then
    (code_bits e =? root) && (op <=? 15 - root) && (Z.shiftl 1 root <=? code_val e) && (code_val e + Z.shiftl 1 op <=? ext)
    && forallb (fun j => let e' := rd (code_val e + j) in negb (is_linkop (code_op e')) && term_ok ty (15 - root) e')
               (zupto (Z.shiftl 1 op))
  else term_ok ty root e.

Definition tab_ok (ty : codetype) (rd : Z -> Z) (root ext : Z) : bool :=
  (1 <=? root) && (root <=? 15) && (Z.shiftl 1 root <=? ext) &&
  forallb (fun i => root_ok ty rd root ext (rd i)) (zupto (Z.shiftl 1 root)).

Lemma lenfix_ok : tab_ok LENS (arr_get lenfix_a) 9 512 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_ok : tab_ok DISTS (arr_get distfix_a) 5 32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition cat (codes : arr) (p : codeptr) (i : Z) : Z :=
  match p with
  | CDyn ofs => arr_get codes (ofs + i)
  | CLenfix => arr_get lenfix_a i
  | CDistfix => arr_get distfix_a i
  end.
Lemma code_at_cat : forall s p i, code_at s p i = cat (is_codes s) p i.
Proof. intros s [o| |] i; reflexivity. Qed.

Definition cext (p : codeptr) : Z :=
  match p with CDyn ofs => 1444 - ofs | CLenfix => 512 | CDistfix => 32 end.

Definition tables_okf (lc dc : codeptr) (lb db nx : Z) (codes : arr) : bool :=
  match lc, dc with
  | CLenfix, CDistfix => (lb =? 9) && (db =? 5)
  | CDyn o1, CDyn o2 =>
      (o1 =? 0) && (0 <=? o2) && (o2 <=? nx) && (nx <=? 1444)
      && tab_ok LENS (cat codes lc) lb o2 && tab_ok DISTS (cat codes dc) db (nx - o2)
  | _, _ => false
  end.
Definition tables_ok (s : inflate_state) : bool :=
  tables_okf (is_lencode s) (is_distcode s) (is_lenbits s) (is_distbits s) (is_next s) (is_codes s).

Definition ctab_okf (lc : codeptr) (lb nx : Z) (codes : arr) : bool :=
  match lc with
  | CDyn 0 => tab_ok CODES (cat codes (CDyn 0)) lb nx && (nx <=? 1444)
  | _ => false
  end.
Definition ctab_ok (s : inflate_state) : bool := ctab_okf (is_lencode s) (is_lenbits s) (is_next s) (is_codes s).

Definition rep_ok (rd : Z -> Z) (root : Z) : Prop :=
  (forall x x', 0 <= x < 2 ^ root -> 0 <= x' < 2 ^ root ->
     is_linkop (code_op (rd x)) = false ->
     x mod 2 ^ code_bits (rd x) = x' mod 2 ^ code_bits (rd x) -> rd x' = rd x)
  /\ (forall x, 0 <= x < 2 ^ root -> is_linkop (code_op (rd x)) = true ->
      forall i i', 0 <= i < 2 ^ code_op (rd x) -> 0 <= i' < 2 ^ code_op (rd x) ->
        i mod 2 ^ code_bits (rd (code_val (rd x) + i)) = i' mod 2 ^ code_bits (rd (code_val (rd x) + i)) ->
        rd (code_val (rd x) + i') = rd (code_val (rd x) + i)).

Definition rep_rootb (rd : Z -> Z) (root : Z) : bool :=
  forallb (fun x => let e := rd x in let m := Z.shiftl 1 (code_bits e) in
     is_linkop (code_op e) ||
     forallb (fun x' => negb (x mod m =? x' mod m) || (rd x' =? e)) (zupto (Z.shiftl 1 root)))
    (zupto (Z.shiftl 1 root)).
Definition no_linkb (rd : Z -> Z) (root : Z) : bool :=
  forallb (fun x => negb (is_linkop (code_op (rd x)))) (zupto (Z.shiftl 1 root)).

Lemma rep_ok_of_b : forall rd root, 0 <= root -> rep_rootb rd root = true -> no_linkb rd root = true -> rep_ok rd root.
Proof.
  intros rd root Hr R NL. unfold rep_rootb in R. unfold no_linkb in NL. rewrite Z.shiftl_1_l in R, NL. split.
  - intros x x' Hx Hx' L E.
    pose proof (forallb_zupto _ _ R x Hx) as Rx. cbv beta zeta in Rx. rewrite L in Rx. cbn [orb] in Rx.
    pose proof (forallb_zupto _ _ Rx x' Hx') as Rxx. cbv beta in Rxx.
    rewrite Z.shiftl_1_l in Rxx. rewrite E, Z.eqb_refl in Rxx. cbn [negb orb] in Rxx. apply Z.eqb_eq. exact Rxx.
  - intros x Hx L. pose proof (forallb_zupto _ _ NL x Hx) as N. cbv beta in N. rewrite L in N. discriminate N.
Qed.

Lemma lenfix_rep : rep_ok (arr_get lenfix_a) 9.
Proof. ltac2:(KReplay.run1z (kr_t_InflateInv ()) [] "##+/p%1p'2g016Og00[]g007@S10g0180O2S11g00>ng00b:g00?LS12Q12g00@1O!s$&S13g019Pg01:0S14O1g01:\Q!s0&;<Q10!s0%Z!s0'<8g01<\S15!s8'=Gg01=fS16Q16g01>FS17g01>fQ!t\$?QS18!s1$0>3S19O2g01@4Q!s;$Q13O2O4g01@[O7g01A;Q!t%&Q17!sQ$A]f0f2g01BOg01BiS1:g01CIS1;O2S1<g006fS1=Q!s>%if0f2O2Q1;O3dg01DU!t5$9f1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00GkQ19!tu$f0i237__arith!sF$3Q1<Q!tH'E4Q11!sO$!tJ%!sB/FS!sB1O5o").
Qed.
Lemma distfix_rep : rep_ok (arr_get distfix_a) 5.
Proof. apply rep_ok_of_b; [lia | vm_compute; reflexivity | vm_compute; reflexivity]. Qed.

Definition tables_rep (s : inflate_state) : Prop :=
  rep_ok (cat (is_codes s) (is_lencode s)) (is_lenbits s) /\ rep_ok (cat (is_codes s) (is_distcode s)) (is_distbits s).
Definition ctab_rep (s : inflate_state) : Prop := rep_ok (cat (is_codes s) (is_lencode s)) (is_lenbits s).


Definition lcons (s : inflate_state) (h : Z) : Z :=
  let e := code_at s (is_lencode s) (Z.land h (Z.ones (is_lenbits s))) in
  if is_linkop (code_op e)
  then code_bits e + code_bits (code_at s (is_lencode s) (code_val e + Z.land (Z.shiftr h (code_bits e)) (zmask (code_op e))))
  else code_bits e.
Definition dcons (s : inflate_state) (h : Z) : Z :=
  let e := code_at s (is_distcode s) (Z.land h (Z.ones (is_distbits s))) in
  if is_linkop (code_op e)
  then code_bits e + code_bits (code_at s (is_distcode s) (code_val e + Z.land (Z.shiftr h (code_bits e)) (zmask (code_op e))))
  else code_bits e.
Definition clx (v : Z) : Z := if v <? 16 then 0 else if v =? 16 then 2 else if v =? 17 then 3 else 7.
Definition ccons (s : inflate_state) (h : Z) : Z :=
  let e := code_at s (is_lencode s) (Z.land h (Z.ones (is_lenbits s))) in
  code_bits e + clx (code_val e).

Definition PEND (m : Z) (s : inflate_state) (h bits : Z) : Prop :=
  if m =? HEAD then is_wrap s <> 0
  else if (m =? FLAGS) || (m =? TIME) || (m =? OS) || (m =? DICTID) || (m =? STORED)
          || (m =? CHECK) || (m =? LENGTH) || (m =? DONE) || (m =? BAD) || (m =? MEM) || (m =? SYNC) then True
  else if m =? EXLEN then Z.land (is_flags s) 1024 <> 0
  else if m =? HCRC then Z.land (is_flags s) 512 <> 0
  else if m =? TABLE then bits < 14
  else if m =? CODELENS then bits < ccons s h /\ is_have s < is_nlen s + is_ndist s
  else if m =? LEN then bits < lcons s h
  else if m =? DIST then bits < dcons s h
  else if (m =? LENEXT) || (m =? DISTEXT) then bits < is_extra s
  else False.


Definition codes_live (m : Z) : bool :=
  (m =? LEN_) || (m =? LEN) || (m =? LENEXT) || (m =? DIST) || (m =? DISTEXT) || (m =? MATCH) || (m =? LIT).

Definition sinv (s : inflate_state) : Prop :=
  let m := is_mode s in
  0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ (arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444)
  /\ (codes_live m = true -> tables_ok s = true)
  /\ (m = LENLENS -> 257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 4 <= is_ncode s <= 19 /\ 0 <= is_have s <= 19
                   /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) (arr_get order_a i) <= 7))
  /\ (m = CODELENS -> 257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s <= is_nlen s + is_ndist s
                    /\ ctab_ok s = true
                    /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15))
  /\ (m = LENEXT -> 3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + Z.shiftl 1 (is_extra s) - 1 <= 258)
  /\ (m = DIST -> 3 <= is_length s <= 258)
  /\ (m = DISTEXT -> 3 <= is_length s <= 258 /\ 1 <= is_offset s /\ 0 <= is_extra s <= 15
                   /\ is_offset s + Z.shiftl 1 (is_extra s) - 1 <= 32768)
  /\ (m = MATCH -> 1 <= is_length s <= 258 /\ 1 <= is_offset s <= 32768)
  /\ (m = COPY_ \/ m = COPY -> 0 <= is_length s <= 65535)
  /\ (codes_live m = true -> tables_rep s)
  /\ (m = CODELENS -> ctab_rep s).


(* what the loop's leave / return states keep of the window-bits clause: WCL, and no
   output before a header (cinv's DICT clause), so the leave allocates no window at wbits 0 *)
Definition WCLX (w : iw) : Prop :=
  WCL (w_s w) /\ (is_mode (w_s w) <= DICT -> ir_out (w_r w) = ir_left (w_r w)).

Definition xinv (w : iw) : Prop :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  (ir_ret r = Z_OK \/ is_mode s = BAD)
  /\ ic_next_out c <= ir_put r
  /\ (ir_out r - ir_left r = ir_put r \/ (ir_out r = ir_left r /\ CHECK <= is_mode s)).

Definition DEBT (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  forall h', 0 <= h' -> h' mod 2 ^ ir_bits r = ir_hold r -> lcons s h' + 8 * ir_next r + 7 >= ir_bits r.

Definition binv (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  ir_bits r < 8 \/ PEND (is_mode s) s (ir_hold r) (ir_bits r).
Definition binv_saved (s : inflate_state) : Prop :=
  is_bits s < 8 \/ PEND (is_mode s) s (is_hold s) (is_bits s).

(* vacuous. iadler32_upd is byte-exact for every check value,
   so no walk needs a canonical check any more; cks stays in every invariant's text (no tuple changes) and holds trivially.
   (It was `v = 0 \/ v = 1 \/ exists a bs, v = adler32_model a bs`, false after FDICT -> inflateSync -> inflateValidate(1).) *)
Definition ck_adl (v : Z) : Prop := True.
Definition cks (s : inflate_state) : Prop :=
  TYPE <= is_mode s <= CHECK -> Z.land (is_wrap s) 4 <> 0 -> is_flags s = 0 -> ck_adl (is_check s).

Definition cinv (w : iw) : Prop :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  cks s
  /\ (is_mode s <= DICT -> ir_out r = ir_left r)
  /\ (MEM <= is_mode s -> ic_next_out c = ir_put r /\ is_hold s = ir_hold r /\ is_bits s = ir_bits r /\ ir_out r = ir_left r)
  /\ (ir_left r <> ir_out r -> Z.land (is_wrap s) 4 <> 0 -> is_flags s = 0 -> ck_adl (is_check s))
  /\ ir_have r <= ic_avail_in c /\ ir_left r <= ic_avail_out c.

Definition mrank (m : Z) : Z :=
  if m =? EXLEN then 7 else if m =? EXTRA then 6 else if m =? NAME then 5
  else if (m =? COMMENT) || (m =? COPY_) then 4
  else if (m =? HCRC) || (m =? HEAD) || (m =? DICT) || (m =? COPY) || (m =? LENLENS) then 3
  else if (m =? TYPE) || (m =? TYPEDO) || (m =? CODELENS) || (m =? DISTEXT) then 2
  else if (m =? CHECK) || (m =? LENGTH) || (m =? FLAGS) || (m =? STORED) || (m =? LEN_) || (m =? LENEXT) || (m =? MATCH) then 1
  else 0.
Definition PHI (w : iw) : Z :=
  let r := w_r w in 8 * (8 * ir_have r + ir_bits r + ir_left r) + mrank (is_mode (w_s w)).

Section PINV.
  Variables (NI NO WN TOT0 : Z).
  Definition pinv (w : iw) : Prop :=
    (0 <= NI < 2 ^ 32 /\ 0 <= NO < 2 ^ 32) /\ LRNGq NI NO WN TOT0 w /\ sinv (w_s w) /\ xinv w /\ binv w /\ cinv w /\ WCL (w_s w).
  Definition pinv0 (w : iw) : Prop :=
    (0 <= NI < 2 ^ 32 /\ 0 <= NO < 2 ^ 32) /\ LRNGq NI NO WN TOT0 w /\ sinv (w_s w) /\ xinv w /\ cinv w /\ WCL (w_s w).
End PINV.


Lemma shiftl_1 : forall n, 0 <= n -> Z.shiftl 1 n = 2 ^ n.
Proof. intros n Hn. rewrite Z.shiftl_1_l. reflexivity. Qed.

Lemma tab_ok_root : forall ty rd root ext, tab_ok ty rd root ext = true ->
  1 <= root <= 15 /\ 2 ^ root <= ext /\
  forall i, 0 <= i < 2 ^ root -> root_ok ty rd root ext (rd i) = true.
Proof.
  intros ty rd root ext H. unfold tab_ok in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. rewrite shiftl_1 in H3 by lia.
  split; [lia|]. split; [exact H3|]. intros i Hi. apply (forallb_zupto _ _ H4). rewrite shiftl_1 by lia. exact Hi.
Qed.

Lemma root_ok_cases : forall ty rd root ext e, 0 <= root -> root_ok ty rd root ext e = true ->
  (is_linkop (code_op e) = false /\ term_ok ty root e = true)
  \/ (is_linkop (code_op e) = true /\ code_bits e = root /\ code_op e <= 15 - root /\ 2 ^ root <= code_val e
      /\ code_val e + 2 ^ code_op e <= ext
      /\ forall j, 0 <= j < 2 ^ code_op e ->
           is_linkop (code_op (rd (code_val e + j))) = false /\ term_ok ty (15 - root) (rd (code_val e + j)) = true).
Proof.
  intros ty rd root ext e Hr H. unfold root_ok in H.
  destruct (is_linkop (code_op e)) eqn:L.
  - right. unfold is_linkop in L. apply andb_prop in L as [L1 L2]. apply Z.leb_le in L1. apply Z.leb_le in L2.
    apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H1 H5].
    apply Z.eqb_eq in H1. apply Z.leb_le in H5. apply Z.leb_le in H2. apply Z.leb_le in H3. rewrite !shiftl_1 in H2, H3 by lia.
    split; [reflexivity|]. split; [exact H1|]. split; [exact H5|]. split; [exact H2|]. split; [exact H3|].
    intros j Hj. pose proof (forallb_zupto _ _ H4 j ltac:(rewrite shiftl_1 by lia; exact Hj)) as Hx. cbv beta in Hx.
    apply andb_prop in Hx as [X1 X2]. split; [| exact X2]. destruct (is_linkop _); [discriminate X1 | reflexivity].
  - left. split; [reflexivity | exact H].
Qed.

Lemma term_ok_bits : forall ty maxb e, term_ok ty maxb e = true -> 1 <= code_bits e <= maxb.
Proof.
  intros ty maxb e H. unfold term_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.
