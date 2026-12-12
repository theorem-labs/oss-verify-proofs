(*         (Part D unit E, cell E17,           ): the DEQ congruence of deflateReset / deflateResetKeep / deflatePrime
   (ledger DEQ_deflateSmall's reset pair, DEQ_deflatePrime). The cores take the single-state facts they need as premises
   on the first state; the rows at the end take them in ZdLiftU r2's form (the twin's shape from srep_def0:
   dsizesU / tree_lens / dsk_inv of ds2) and move them to ds1 through DREL ([shape_twin]).
   r3 (ZdDeqU r3's DEQs): no lookahead premise on deflateResetKeep; the new conjuncts dcells / strstart <= high_water are
   kept (reset zeroes head, the rest leaves the cells alone). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqSend
  DeflateDeqFbo DeflateDeqLz2 DeflateDeqTrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqResetU () := KReplay.lz_vm "#$H1I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/f:!t/&Deq4DRELC56Stdlib6ZArith6BinInt1Z2leC!uGs7L_CODES!t#g6ZIface7arr_lenI47Corelib7Numbers7BinNums1Z!vXi!u@0?ds_dyn_ltree_fc!vIuD!vIm!u08d!u0{8BL!u1z=ds_bl_!u/'!x`+4Init5Logic8eq_ind_rI!sD19Datatypes4bool!y$i7!tk&Ad!ts-CheckI!tj73and00!sA82eq00C!u%;3snd!uF=prod00K!sFA1!}%n>Z_STREAM_ERROR!t$g5Trees7tr_init!yOt>set_last_flush!{Yuset_strm!t$t:!t$%atus!#7P;3ltb!#4-tds_wrap!#4-tset_pending_ou!x[u;!t/-!y`ucset_data_typ!#;ht8!t-$ms!u0{total!w=x=!t--in!zNxstrmK!#=~>!#5<n8MSG_NULL!szn9Z_UNKNOWN!#41x!}g$!#3,;op!sC>eqb!vy@2!sD=8positive!sKI3!#5{tGZIP_STATE!t&uINIT!t&{!|A$adler!t&g9!t&&Lz:crc32!#<:k!t#,<!t{$!t%&!yF@3!|En4Z_OK!#AT<fstK!#BN;1K!#BN:1!#Do75proj!#3Ng4Prog3blk!#CA;6option00!#PHs5cstrm!#P@s6dcoreq!#FA8or!#M~u9MIN_MATCH!t%t?ds_match_lengt!#DDt>ds_prev!t-~!u7&star!#=hu!u6'!t3$!xIuds_window!t%t7!u0&!t#xhead!yBy!#G;%buf!{Sx!#WV+dl!t/|d!t/{!#US-!t,v;!t,%count!yM{!#Mct8ds_dep!#3ch!#87,5!sH$!t}t<ds_hash_size!y8xhigh_wat!#B0h!}Y<out!#Gq<ad!~~u:!tK,!uOxlit_buf!w^x;ds_sym_next!#BR73not!|%xlevel!#_W9x!#@<h>!tB&InvHash6hc_inv!vbytr!#>#x9ds_w!}Jl!#3M,:prev!sM%!xg87f_equal!uHx!#^t%!t%sC!#=@0!#4yx9ds_gz!#?Pw9ds_method!#7#w!#e<}!ze%bits!t%zmask!#6\w!#Fe$!yAy8ds_ins_!w6u!#=D'!w9x!t++!w<x=!#?P'hift!xCxblock!#N9yB!#OA'availabl!#Bkxlooka!#3mwC!u8$x_chain!#R`zA!t3&lazy!#Q\y!#<g%ategy!zdxgood!u2z=ds_nice!t,z:!#C^%en!#Fnxopt_len!v5xstatic!t,x:!}r'e!#:Fxinse!#D3ybi!#V{w;!t%%valid!}Wyelf_bl!#9=x!#=S%!t,w;!#_H&!t'{head!t'xB!#G+1blk!#IX76eq_sym!sB<i!#3Bh?!tj&DeqTrees>init!#=8%re!#J~t<set!{9}:!t+&!}BZ2DU2Zd:ZdDeqBaseUA!t|/_relh!s}h?!tu,!s{\!u~3>!x7,CoreC!$1/0!t5{=!$16&!t/{?!$1=+!u:~!#~?$!xOm:pend0!u#{E!$;<3!}ak!$<F&@!t0&ResetKeep".
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** ** deflateResetKeep *)

Lemma resetkeep_rel : forall s1 s2, DREL s1 s2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc s1) -> D_CODES <= arr_len (ds_dyn_dtree_fc s1) -> BL_CODES <= arr_len (ds_bl_tree_fc s1) ->
  snd (deflateResetKeep s1) = snd (deflateResetKeep s2) /\ DREL (fst (deflateResetKeep s1)) (fst (deflateResetKeep s2)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqResetU ()) [] "#22/p%1p%2p%3p%4p%5p'2g0000S10Q10g001QS11f1f0O2g002eS12g003AS13g004ZS14g005mS15g006KS16f2O1O2O2Q!sQ$7lS17Q14Q!sG$9ES18f3!sG/:fS19!sG+<@S1:f4!sG%g00=_g00>=S1;g00>]S1<f5O1Q!s5$@;S1=g00@VS1>!se%A0S1?Q10Q15!sJ%AMS1@!s7%O2S1AQ1<f6O1g00AmS1B!s@%f6g00BMS1CO4S1DQ!s>'g00CgS1Eg00E9S1Fg00FYS1Gg00H3S1HQ1;!vD%IOS1Ig00IlS1Jg00KES1Kg00LfS1LQ1G!t/$NCS1Mg00OcS1Ng00Q=S1Og00R]S1Pg00T<S1Q!tk&UUS1RO2Q1R!u|$V3S1S!s0$WGS1T!v[%!sF'S1UO1S1V!sS'X\S1WQ1Ug00Z6S1XQ1VO1O2Q1Un010!s#$2!xR%Y!u7$5g00ZSS1ZQ1JQ1Y!tN$[0g00[NS1[g00\3S1\O1O1S1]!t0$\XS1^g00^4S1_!s{1O2S1`g00_PS1aQ1QQ1`!wu$!wW$!t0%!s7$!so%`lS1bg00bES1c!so3!sH$c`Q1[Q!tM'dO2!tm$d>S1eO4S1f!s[01S1gO3Q!xp-Q1Af0!x>+f5Q!xQ%h!s9+Q1EQ1FQ1GQ!x='Q1I!tu$KQ!x%%5Q1MQ1NQ1OQ1PQ1Q!z>%!wC'Q1SO2Q!wY5iO1S1j!s8&WQ1iQ1XQ1j!wO%i!wO3k!v@1k!v@&Q1^Q!w#7lQ!vz&l!vz3l!s`+bQ!vp7Q!va%Q!v\%m!v\3nO3O3Q11g00eNS1o!vB'!vt$!s4+nO3O2O2i201bpB0120Q!}M+!s%$=Q!}F$!wO>7!wO$!wLN7!wL37!wLGpO1S1q!wL,p!wL$q!wL%p!wL3r!vj1r!wLBs!wL's!wL3s!wLN!wI3t!{#8DQ!{Q5u!ws&!w`-t!wn0u!wn%f0g00ekS1v!w]4D!t;0hO3S1w!sz3D!sz0hO3!}N$fFS1x!s8$wO2f4O4g00f`!t/$@!s%~!s%K5!#8>%y!s-&z!s-&{!s-&|!s-&}!s-&~!s-%20!s-&1!s-&2!s-&3!s-&4!s-&!t-&26!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&Og00g;S2PO2S2Qg00hHS2RQ2PO1O2S2SQ!s3-T!s3/U!s3/Vg00hjS2WO2S2Xg00jCS2Y!~x$2Yf6O1O3S2ZQ1=g00kY!#>=$l3S2[g00mNS2\!sJ$2Q12Q!s:$noS2]!s:%S2^O2!z~%g010OS2_f6O1Q2_f7O1O3pB1000Q1=Q2^!sM+1oS2`!sM%`!sM3!#4S+!#?`$13NS2af5!tO%4Q15Q2a!tJ%O3!sT54iS2b!sT1b!sT=6BS2c!sT1c!sT=7[S2d!sT1d!sT:Q16!sO016!s}=9;S2e!s}1e!s}<8!s}18!s}=:\S2f!s}1f!s}<:!s}1:!s}=<=S2g!s}1g!sT==\S2h!sT1h!sT=?9S2i!sT1i!sT,!sQ0@RS2j!sQ1j!sQ'O2!s$9!{G$1AlS2kQ1Rg01CAS2l!zF%c!s,'5O1O4!zn$!sK&D_S2m!sD%a!s,'!sK-g01F>S2nf6O1g01G^S2oQ!s5+H;S2p!tf%!yC&Q!yY&!se,IWS2q!sA%oQ!s0%g01K7S2r!s`?Q1RQ13!yp&!z-'!sB/7!y5&!yK'!sB/9!xR&!xh'4g01LT!}W+LmS2s!sF%RO3!t^$NGQ15p-0!}`'!s2/=g01Naf0Q2og01P;S2tf8!#>F%S2ug01QXS2v!s:$2c!s,%b!s,%lf8O1O6g01S3f0Q2uQ!sN'!sG&bf7O1O5O2i213InspB0121O2!tJ%!xU7f4O3Q2Zg01TMS2wQ2X!y5$XQ1@Q2VQ2WQ15f0!s4$!#5|'Q15f1!s9$T!s95S!s95Q!s95OQ2P!s4,N!zk$!s4'M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s404!s403!s402!s401!s400!s4/1~!s40}!s40|!s40{!s40z!s40y!s40!tv+f1i221pi231zn2001122000120123123!s:32!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v0i241o!s?64!s:_i251c!s?65i261epB0126Q1B!#8[&B!#8V/B!#8Q/B!#8L/B!#8G/B!#8B&B!#8=&B!#88&B!#83&B!#8-&B!#8%&B!#7|&B!#7w&B!#7r&B!#7m&B!#7h&B!#7c&B!#7^&B!#7Y&B!#7T&B!#7O&B!#7J&B!#7E&B!#7@&B!#7;&B!#76&B!#71&B!#7+&B!#7#&B!#6z&B!#6u&B!#6p&B!#6k&B!#6f&B!#6a&B!#6\&B!#6W&B!#6R&B!#6M&B!#6H&B!#6C&B!#6>&B!#69&!#:/%g01TjS2x!#AD%VES2yf6O1O4!#B;%O4Q!#B8%4Q1J!s/%g01WjS2z!s4+YES2{!s4+Z`S2|!sb'v!s=+\?S2}!s4+]ZS2~!s4+_5S30!s4+`US31!sg'l!s=+aoS32!s4+cMS33!s4+dkS34!s4+fJS35!sg'\!s=+gjS36!s='t!s=+iNS37!s=']!s=+jlS38!s4+lQS39!sK's!s=+n4S3:!s4+oQS3;!s4'210S3<!sY'q!s/'r!sF+2OS3=!s4+3kS3>!s4+5GS3?!s4+6fS3@!s4+8BS3A!s4+9]S3B!s4+;8S3C!t9'm!s=+<US3D!s4+>2S3E!s4+?QS3F!s4+@nS3G!s4+BKS3H!su&!#es$!#]L$!~1~!~1~!~1~!~1~!~1SQ2xf7O1Q2yf7!xv%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&!#e~$O4S3If0O6!#Sb%!#6l$!wm&O3Q!#MR~!#MR~!#MR~!#MR~!#MR~!#MR~!#MR~5f1f0!#L<2!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH>!s:64!s:r5!#M9%3IQ1!#B1~!#B1~!#B1~!#B1~!#B1T8!#B1$8!#>M$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Jf1!#B1+yf7!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3JQ1!#Ag~!#Ag~!#Ag~!#Ag~!#AgT9!#=#$9!#>'$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Kf2!#Ag+nf8O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3KQ1!#AE~!#AE~!#AE~!#AE~!#AET:!#AE$:!#=a$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Lf3!#AE+pf9O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3LQ1!#@{~!#@{~!#@{~!#@{~!#@{T;!#@{$;!#=?$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Mf4!#@{'!#EA$!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3MQ1!#@Y~!#@Y~!#@Y~!#@Y~!#@YT<!#@Y$<!#<u$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Nf5!#ZV+zf;O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73NQ1!#@7~!#@7~!#@7~!#@7~!#@7T=!#@7$=!#<S$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Of6!#@7+{f<O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3OQ1!#?m~!#?m~!#?m~!#?m~!#?mT>!#?m$>!#<1$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Pf7!#?m+|f=O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3!#>Y$!#?K~!#?K~!#?K~!#?K~!#?KQ?!#?K$?!#;g$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Qf8!#?K+vf>O1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3QQ1!#?%~!#?%~!#?%~!#?%~!#?%T@!#?%$@!#;E$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Rf9!#?%+}f?O1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3RQ1!#>_~!#>_~!#>_~!#>_~!#>_TA!#>_$A!#:{$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Sf:!#>_+~f@O1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3SQ1!#>=~!#>=~!#>=~!#>=~!#>=TB!#>=$B!#:Y$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Tf;!#>='!#At$!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3TQ1!#=s~!#=s~!#=s~!#=s~!#=sTC!#=s$C!#:7$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Uf<!#=s+1fBO1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3UQ1!#=Q~!#=Q~!#=Q~!#=Q~!#=QTD!#=Q$D!#9m$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Vf=!#k]+lfCO1!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3VQ1!#=/~!#=/~!#=/~!#=/~!#=/TE!#=/$E!#9K$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Wf>!#SZ+2fDO1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3!#<\$!#<e~!#<e~!#<e~!#<e~!#<eQF!#<e$F!#9%$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Xf?!#<e+3fEO1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3XQ1!#<C~!#<C~!#<C~!#<C~!#<CTG!#<C$G!#8_$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3Yf@!#<C+4fFO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3YQ1!#;y~!#;y~!#;y~!#;y~!#;yTH!#;y$H!#8=$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3ZfA!#;y+5fGO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3ZQ1!#;W~!#;W~!#;W~!#;W~!#;WTI!#;W$I!#7s$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3[fB!$9_+\fHO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53[Q1!#;5~!#;5~!#;5~!#;5~!#;5TJ!#;5$J!#7Q$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3\fC!#Of+6fIO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E1!#8g~!#8g~!s:~!s:}!#:k~!#:k3\Q1!#:k~!#:k~!#:k~!#:k~!#:kTK!#:k$K!#7/$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3]fD!#Nz+tfJO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3]Q1!#:I~!#:I~!#:I~!#:I~!#:ITL!#:I$L!#6e$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3^fE!#N6+7fKO1!ub'!#:I~!#:I~!#:I~!#:Iqf!#5w0!#:;~!#:;~!#:;~!#:;h!#:#~!#:#3^Q1!#:#~!#:#~!#:#~!#:#~!#:#TM!#:#$M!#6C$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3_fF!#MJ+]fLO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]3_Q1!#9]~!#9]~!#9]~!#9]~!#9]TN!#9]$N!#5y$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3`fG!#L^+8fMO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3`Q1!#9;~!#9;~!#9;~!#9;~!#9;TO!#9;$O!#5W$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3afH!#9;+9fNO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q3aQ1!#8q~!#8q~!#8q~!#8q~!#8qTP!#8q$P!#55$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3bfI!#]e+sfOO1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s:$!#8O~!#8O3bQ1!#8O~!#8O~!#8O~!#8O~!#8OTQ!#8O$Q!#4k$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3cfJ!#JB+:fPO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3cQ1!#8,~!#8,~!#8,~!#8,~!#8,TR!#8,$R!#4I$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3dfK!#8,+;fQO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c3dQ1!#7c~!#7c~!#7c~!#7c~!#7cTS!#7c$S!#4#$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3efL!#7c+<fRO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A3eQ1!#7A~!#7A~!#7A~!#7A~!#7ATT!#7A$T!#3]$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3ffM!#jV+qfSO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w3fQ1!#6w~!#6w~!#6w~!#6w~!#6wTU!#6w$U!#3;$n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3gfN!#6w+rfTO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U3g!~]$!#6U~!#6U~!#6U~!#6U~!#6UQV!#6U$V!~q%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3hfO!#Vi+=fUO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#633h!~;$!#63~!#63~!#63~!#63~!#63QW!#63$W!~O%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3ifP!#63+>fVO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i3i!}q$!#5i~!#5i~!#5i~!#5i~!#5iQX!#5i$X!~,%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3jfQ!#5i+?fWO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G3j!}O$!#5G~!#5G~!#5G~!#5G~!#5GQY!#5G$Y!}c%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3kfR!#5G+@fXO1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}3k!},$!#4}~!#4}~!#4}~!#4}~!#4}QZ!#4}$Z!}A%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3lfS!#4}+AfYO1!t<'!#4}~!#4}e!#4os!#4[~!#4[3l!|c$!#4[~!#4[~!#4[~!#4[~!#4[Q[!#4[$[!|w%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3mfT!#4[+BfZO1!t3'!#4[~!#4[W!#4M_!#49~!#493m!|A$!#49~!#49~!#49~!#49~!#49Q\!#49$\!|U%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3nfU!#49+Cf[O1!t&'!#49~!#49I!#4'K!#3o~!#3o3n!{w$!#3o~!#3o~!#3o~!#3o~!#3oQ]!#3o$]!|3%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3ofV!$@N+mf\O1!sy'!#3o&2P!#3o/2P!#3o32P!#3o3!s9+S!s95Q!s95!}'$2P!#3a9!#3M~!#3M3o!{U$!#3M~!#3M~!#3M~!#3M~!#3MQ^!#3M$^!{i%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3pfW!#3M$2P!#48%!sp'!#3M'!~R'!#3R-!s:%!#3W4!s>&!#3\3!s>0S!s>:Q!s>5!#3]7!#3I{p!{Q$!#3I~!#3I~!#3I~!#3I~!#3IQ_!#3I$_!{e%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3qfX!#3I%!{j&!#40$!sl'!#3N~!#3N3!#36s!~z+q!{&$!~z~!~z~!~z~!~z~!~zV`!~z%`!{>%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3rfY!~z2Ff_!s,%`!~z{!~b`!~N+r!zV$!~N~!~N~!~N~!~N~!~NVa!~N%a!zj%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3sfZ!~N2!~{$!sZ'!~N`!~6L!}z+s!z&$!}z~!}z~!}z~!}z~!}zVb!}z%b!z>%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%S3tf[!}z2!~F$!sQ'!}z+W!}u1Wf0!}X8!}D+t!yL$!}D~!}D~!}D~!}D~!}DVc!}D%c!y`%n!s/'p!s/&1J!s8'z!s/'{!s/'|!s/'v!s/'}!s/'~!s/&30!s/'1!sA'l!s8'2!s/'3!s/'4!s/'5!sS'\!s8'6!s8't!s8'7!s8']!s8'8!s/'9!sA's!s8':!s/';!s/'<!sJ'q!s/'r!sA'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!sn'm!s8'D!s/'E!s/'F!s/'G!s/'H!s/&1Q!s/%f\!}A&W!}W&!s@'3!s<,c!s<%d!s<+!}m,d!s,%e!sA4Gfe!s,%f!sA4Fff!s,%g!sA4Efg!s,%h!sA+PQ3DfhO1Q3Dfi!s<'!#nQ$iO1Q2mfj!s<-3CfjO1Q3Cfk!s</BfkO1Q3Bfl!s</AflO1Q3Afm!s</@fmO1Q3@fn!s</?fnO1Q3?fo!s</>foO1Q3>fp!s</=fpO1Q3=fq!t~/rfqO1Q2rfr!s</qfrO1Q2qfs!sh/<fsO1Q3<ft!s</;ftO1Q3;fu!s</:fuO1Q3:fv!s~/sfvO1Q2sfw!sR/9fwO1Q39fx!s</8fxO1Q38fy!sh/]fyO1Q2]fz!sR/7fzO1Q37f{!sR/tf{O1Q2tf|!sR/6f|O1Q36f}!sR/\f}O1Q2\f~!sR/5f~O1Q35p+01@!s?/4!s8&!s0&A!sB/3!s8&!s0&B!sB/2!s8&!s0&C!tQ/l!s8&!s0&D!s^/1!s8&!s0&E!sB/0!s8&!s0&F!sz/~!s8&!s0&G!sB/}!s8&!s0&H!sB/v!s8&!s0&I!sB/|!s8&!s0&J!sB/{!s8&!s0&K!sB/z!s8&!s0&L!sB-1J!s8&!s0&M!s^/p!s8&!s0&N!sB/n!s8&!s0&O!sB/y!s8&!s0&P!sB/x!s8&!s0&QO1O3g02CoS3u!#3f$!s=&!s0&RO1f\O4Q!#4+&!s:&!sN,!se$DKS3v!sG,SO1!s3$!1Aq4!1AYAp+01TO!1%z%3wQ1W!1Ak'!sA$!1An1!sU/!1Aq>3xQ1X!t,,O1O2Q3x!1Ah13y!1A-/3yO!1A-$S3z!1Ak8!1Ah%!sO%!s`$3z!1F%G3{O3!v2QS!u[+!v/1S!v//f0!v#E|!v#,S!v#'|!v#3}!v#1}!v#+~!v#A}!v#,~!v#H40!1C|3!v:%!s4'!sG$2O2pB0125Q3u!|B,R!|B+SO1f5!za%!sD+S!sD+!%sy$3v!sB,!yH$5!z\ZU!wP:U!zY6U!zY9S41!w[042!w[,UO1O1S43O2S44Q42!wa245!wa045!wa'46!wa@4!1L>&5Q46!waI7!zbL!z6+!}c3!u^38Q1Xf0!z3$48!uP39!uP19!uP+:!uPA9!uP,:!uPI;!z34!uc%!s4+;!z3-3Q3w!t-$;!yGPf0!v,3V!y76V!y7;<O2S4=!vZ/>!y:,V!y:%?O2S4@Q4>!vh3A!vh1A!vh+B!vhAA!vh,B!vhIC!y:I!v'5UQ!uY%D!uY/EQ!uJ%FQ4E!uJ3G!uJ1G!uJ+H!uJAG!uJ,H!uJII!y45C!y40I!1Q?&!#4=/TO1!}y,f7O4S4J!#4@/U!sG+TO1O3S4KQ!1Qz+eQ1eO3S4L!tG$!v^-4@!uo,4?!uj&M!uj7S4NO2S4OQ1aQ4<!uk'M!uk9S4PO2S4Q!uq$S4RO1S4S!tG1FQ!sw%TQ!sR%U!sR&VO1S4WO2S4XQ!1S;%eO2S4Yg02DgS4ZQ1Rg02FJS4[g02GhS4\Q4R!xR&]!s-&^Q4[Q4\Q4!1`w$S4_!s-$g02IDS4`Q1RQ4]Q!s<$g02J[S4a!s:$R!sX%g02L0S4b!s:$QQ!tk$g02MWS4c!s:$OQ!u/$g02O8S4d!s:$@!uK%g02P[!s7$>Q!z2$g02R<!s7$=Q4DQ!sh$!|v$!zh'!w{%5O4S4eO5!s$,p!#<p$2Q13!1Iz&6Q4^O1O2O2ep+01R!sD$7!1K?'!sD1Q!sD$9!1J^'!sD,O7Q4XeO4!#3z>4S!zp&f!}<84W!sE&g!{75f!{70g!{7%ei273H44pB2127!#5DJ44!}P14!}P+h!}PA4!}P,h!}PIi!#3tDWQ48Q!#<+$j!tf1j!tf+k!tfAj!tf,k!tfIl!w#5i!w#0l!w#&Q4JQ4K!#?r/VO!#?rO!#6A,W!#9F5W!#9F:mO!#<w,!v7/!s\+!v9$n!v9=4m!v4'n!v4Io!wtE!#;d/!tr:f0!tj&p!tjGp!tjIq!wx5o!wx0q!#>@/1vQ!#7@5>!vf3V!vf+r!#7G8sO2S4t!#7G0r!#7G:uO2S4v!#6s%wO1S4x!tN1EQ!sw%yQ!sR%z!sR&{O1S4|O2S4}Q4YQ4ZQ1R!#6l&w!#6l%~!s-%50!s?'{!s7&!yV&!#7$%~Q!s7$Q!#6{%w!sN%Q!#6v%vQ!tB$!#6/$Q4tQ!tY$Q!#6l%!#6[$sQ!#61-!#6/750!#6/>!sD0!#6/3!sD+O7Q4}!#6/Bx!xm%52!#6/8|!sE&3!y44!sX%!s4+3!~-'!#>/+0O6!#66Q!}=0Q42!yS'54!#4N@2!#4N'54!{TH55!}@D48!t[18!t[+!#JuA8!t[,!#JuH57!v{55!v{07!v{&n0112001020101!v{$0!#OW,!w7-!#WN'!s:+pB0000!s+~!s+~!s+uf0O1i281H!v;$8f0O1!s0~!s0~!s0~!s0~!s0ki291C!s1$9!#3k6!#D40m!1vM4!#C{/!sG$2O2S58eQ58!||/0!||,<f4O1g02SLQ1Rf5f4f3O4O6!tM5g02U5S59f5!#bJ$!tV'59f4O1!~Q5!sO+o!sO3!#E_$:2L3pB012:i2;2L!#<w$;i2<2L1!s2$<i2=2DR!s2$=i2>2s!sJ%>i2?2s!sJ%?o").
Qed.

(** the fields deflateResetKeep leaves alone *)
Definition sfk (s : deflate_state) :=
  (ds_level s, ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s, ds_high_water s,
   ds_window s, ds_block_start s).

Lemma resetkeep_sfk : forall s, sfk (fst (deflateResetKeep s)) = sfk s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (ds_wrap _ <? 0); reflexivity.
Qed.

Lemma resetkeep_prev : forall s, ds_prev (fst (deflateResetKeep s)) = ds_prev s.
Proof. intros s. pose proof (resetkeep_sfk s) as E. unfold sfk in E. congruence. Qed.

Lemma resetkeep_out : forall s, deflateStateCheck s = false ->
  ds_matches (fst (deflateResetKeep s)) = 0 /\ ds_pending_out (fst (deflateResetKeep s)) = 0
  /\ ds_pending (fst (deflateResetKeep s)) = 0 /\ snd (deflateResetKeep s) = Z_OK
  /\ ds_last_flush (fst (deflateResetKeep s)) = -2.
Proof.
  intros s Ck. unfold deflateResetKeep. rewrite Ck. cbv zeta. destruct (ds_wrap _ <? 0); repeat split; reflexivity.
Qed.

(** ** lm_init (deflateReset's second half) *)

(** SPEED (                    ,     , for       's w2 base; statements unchanged): the level of the cleared state, with
    clear_hash FOLDED. The 11-15 proof below unfolded clear_hash / set_head / set_slid in the goal (to reach ds_level), so the
    goal held record literals while DR2 / Z2 state clear_hash folded: `apply set_strstart_clear_relh ..` 38.5 s, `apply Z2`
    61.0 s and the Qed 124.0 s u went into unifying / re-checking the two forms. Now the goal keeps clear_hash folded and the two
    head facts reduce only the setters' ds_head projections. *)
Lemma lvl_clear22 : forall s w, ds_level (clear_hash (set_window_size s w)) = ds_level s.
Proof. intros s w. reflexivity. Qed.

(** ... and lm_init's setter chains keep the head, stated over a VARIABLE state, so that the kernel's conversion never
    compares the chain with clear_hash's body (which is what kept the Qed at 106 s u after the first fix) *)
Lemma head_set4_22 : forall t a b c d,
  ds_head (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match t a) b) c) d) = ds_head t.
Proof. intros. reflexivity. Qed.
Lemma head_set12_22 : forall t a b c d e f g h i j k l,
  ds_head (set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match t a) b) c) d) e) f) g) h) i) j) k) l)
  = ds_head t.
Proof. intros. reflexivity. Qed.

Lemma lm_init_rel : forall s1 s2, DREL s1 s2 -> arr_len (ds_head s1) = ds_hash_size s1 ->
  DREL (lm_init s1) (lm_init s2) /\ (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head (lm_init s1)) h = 0).
Proof.
  intros s1 s2 DR Lh. destruct (core_eqs _ _ _ DR) as (Lv & _ & Hs & Ws & _).
  assert (DR1 : DREL (set_window_size s1 (2 * ds_w_size s1)) (set_window_size s2 (2 * ds_w_size s1)))
    by (apply set_window_size_relh; exact DR).
  destruct (clear_hash_relh 0 _ _ DR1 Lh) as (DR2 & Z2).
  unfold lm_init. cbv zeta. rewrite Ws.
  rewrite (lvl_clear22 s1), (lvl_clear22 s2), Lv.   (* zlib 1.4: clear_hash ends set_slid .. 0; the level is kept *)
  destruct (configuration_table (ds_level s1)) as [[[g l] n] c]. cbv beta iota.
  split.
  - apply set_ins_h_relh, set_matchav_relh.
    apply set_match_length_small_relh; [| unfold MIN_MATCH; lia].
    apply set_prev_length_small_relh; [| unfold MIN_MATCH; lia].
    apply set_insert_relh, set_lookahead_relh, set_block_start_relh.
    apply set_strstart_clear_relh; [| intros h Hh; rewrite head_set4_22; exact (Z2 h Hh)].
    apply set_max_chain_length_relh, set_nice_match_relh, set_good_match_relh, set_max_lazy_match_relh.
    exact DR2.
  - intros h Hh. rewrite head_set12_22. exact (Z2 h Hh).
Qed.

Lemma lm_init_fields : forall s,
  ds_strstart (lm_init s) = 0 /\ ds_lookahead (lm_init s) = 0 /\ ds_high_water (lm_init s) = ds_high_water s
  /\ ds_level (lm_init s) = ds_level s /\ ds_matches (lm_init s) = ds_matches s /\ ds_hash_size (lm_init s) = ds_hash_size s
  /\ ds_w_size (lm_init s) = ds_w_size s /\ ds_pending_out (lm_init s) = ds_pending_out s /\ ds_strm (lm_init s) = ds_strm s
  /\ ds_block_start (lm_init s) = 0 /\ ds_window (lm_init s) = ds_window s /\ ds_prev (lm_init s) = ds_prev s.
Proof.
  intros s. unfold lm_init. cbv zeta.
  match goal with |- context [configuration_table ?x] => destruct (configuration_table x) as [[[g l] n] c] end.
  repeat split; reflexivity.
Qed.

(** ** zlib 1.4 (                 , the HZ restatement): the pair ZdHzNewU.HZ14 through a keep-reset and lm_init *)
Lemma resetkeep_insert : forall s, ds_insert (fst (deflateResetKeep s)) = ds_insert s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (ds_wrap _ <? 0); reflexivity.
Qed.

(** a keep-reset (the 1.3.1 model): the hash, strstart, lookahead and insert stay; matches is zeroed, which at level 0
    the call's guard already had *)
Lemma resetkeep_hz14 : forall x1 x2, HZ14 x1 x2 -> deflateStateCheck x1 = false ->
  (ds_level x1 = 0 -> ds_matches x1 = 0) ->
  HZ14 (fst (deflateResetKeep x1)) (fst (deflateResetKeep x2)).
Proof.
  intros x1 x2 H Ck MZ.
  destruct (resetkeep_out x1 Ck) as (M0 & _).
  pose proof (resetkeep_sfk x1) as SK. unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
  apply (HZ14_keep x1 x2); [exact H | | | | exact (resetkeep_prev x2)].
  - unfold hz14g. rewrite SKl, SKs, SKw, SKh, SKp, SKhs, SKla, (resetkeep_insert x1). reflexivity.
  - intros L. rewrite M0. symmetry. exact (MZ L).
  - intros _. exact M0.
Qed.

(** lm_init after a keep-reset (matches = 0): the head is cleared, nothing is buffered *)
Lemma reset_hz14 : forall k1 k2, ds_matches k1 = 0 ->
  (forall h, 0 <= h < ds_hash_size k1 -> arr_get (ds_head (lm_init k1)) h = 0) ->
  HZ14 (lm_init k1) (lm_init k2).
Proof.
  intros k1 k2 M0 ZL.
  destruct (lm_init_fields k1) as (_ & F2 & _ & _ & F5 & F6 & _).
  apply HZ14_empty0; [rewrite F5; exact M0 | | exact F2].
  intros h Hh. apply ZL. rewrite <- F6. exact Hh.
Qed.

(** r16 (GZE, DEQs' 8th conjunct): a passed reset leaves status INIT or GZIP, outside the header continuation states;
    lm_init keeps status *)
Lemma resetkeep_status : forall s, deflateStateCheck s = false ->
  ds_status (fst (deflateResetKeep s)) = GZIP_STATE \/ ds_status (fst (deflateResetKeep s)) = INIT_STATE.
Proof.
  intros s Ck. unfold deflateResetKeep. rewrite Ck. cbv zeta.
  destruct (ds_wrap _ <? 0);
    match goal with |- context [if ?b then GZIP_STATE else INIT_STATE] => destruct b end; [left | right | left | right]; reflexivity.
Qed.
Lemma lm_init_status : forall s, ds_status (lm_init s) = ds_status s.
Proof.
  intros s. unfold lm_init. cbv zeta.
  match goal with |- context [configuration_table ?x] => destruct (configuration_table x) as [[[g l] n] c] end.
  reflexivity.
Qed.
Lemma gze_reset_vac : forall t1 t2, ds_status t1 = GZIP_STATE \/ ds_status t1 = INIT_STATE -> deq_gze t1 t2.
Proof.
  intros t1 t2 ST. apply deq_gze_vac; destruct ST as [E|E]; rewrite E;
    unfold GZIP_STATE, INIT_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE; lia.
Qed.

(** deflateReset_m: equal codes, twins again. The single-state facts: head's length (clear_hash), the tree lengths
    (init_block), 0 <= high_water (strstart <= high_water after strstart = 0). *)
Theorem deq_reset_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  0 <= ds_high_water ds1 ->
  snd (deflateReset_m ds1 zc) = snd (deflateReset_m ds2 zc)
  /\ DEQs (fst (deflateReset_m ds1 zc)) (fst (deflateReset_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ Lh L1 L2 L3 HW0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _).
  unfold deflateReset_m, deflateReset.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (R & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - (* the state check fails: nothing changes but the stream *)
    assert (E1 : deflateResetKeep x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn [fst snd Z.eqb]. unfold Z_STREAM_ERROR, Z_OK. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (M0 & PO0 & _ & RO & _). pose proof (resetkeep_status x1 Ck) as ST.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in R, DK, M0, PO0, RO, SK, ST. subst r1 r2.
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    destruct (lm_init_rel k1 k2 DK ltac:(rewrite SKh, SKhs; exact Lh)) as (DL & ZL).
    rewrite Z.eqb_refl. cbv beta iota. cbn [fst snd].
    split; [rewrite (strm_eq _ _ _ DL); reflexivity|].
    destruct (lm_init_fields k1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _ & F10 & F11 & F12).
    split; [exact DL|]. split; [| split; [| split; [| split; [| split]]]].
    + exact (reset_hz14 k1 k2 M0 ZL).
    + intros _. rewrite F8. exact PO0.
    + rewrite F10, F1. lia.
    + rewrite F2. lia.
    + split; [| split].
      * destruct DC as (DW & _ & _). rewrite F11, F7, SKwn, SKw. exact DW.
      * destruct DC as (_ & DP & _). rewrite F12, F7, SKp, SKw. exact DP.
      * intros i Hi. rewrite F6 in Hi. rewrite (ZL i Hi). lia.
    + split; [rewrite F1, F3, SKhw; lia|]. apply gze_reset_vac. rewrite lm_init_status. exact ST.
Qed.

(** deflateResetKeep_m: as Reset, with no lm_init. One premise, from the call's guard (patch 17's check): a pending
    slide or clear (matches 1 / 2 at level 0) would be lost (               section 3, reproduced by                  ).
    ZdDeqU r3 dropped the lookahead facts, so a keep-reset with lookahead <> 0 needs no premise. *)
Theorem deq_resetkeep_core : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) -> BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  (ds_level ds1 = 0 -> ds_matches ds1 = 0) ->
  snd (deflateResetKeep_m ds1 zc) = snd (deflateResetKeep_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep_m ds1 zc)) (fst (deflateResetKeep_m ds2 zc)).
Proof.
  intros ds1 ds2 zc DQ L1 L2 L3 MZ.
  pose proof DQ as (DR & HZ0 & PZ & BS & LA & DC & SH & _).
  unfold deflateResetKeep_m.
  set (x1 := set_strm ds1 (cstrm_of_call zc)). set (x2 := set_strm ds2 (cstrm_of_call zc)).
  assert (DX : DREL x1 x2) by (apply set_strm_relh; exact DR).
  destruct (resetkeep_rel x1 x2 DX L1 L2 L3) as (R & DK).
  pose proof (resetkeep_sfk x1) as SK.
  assert (Ck2 : deflateStateCheck x2 = deflateStateCheck x1) by exact (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck x1) eqn:Ck.
  - assert (E1 : deflateResetKeep x1 = (x1, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck; reflexivity).
    assert (E2 : deflateResetKeep x2 = (x2, Z_STREAM_ERROR)) by (unfold deflateResetKeep; rewrite Ck2; reflexivity).
    rewrite E1, E2. cbn -[zret_of_cs].
    split; [try rewrite (strm_eq _ _ _ DX); reflexivity|].
    apply (DEQs_by ds1 ds2 x1 x2 DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity.
  - destruct (resetkeep_out x1 Ck) as (M0 & PO0 & _ & RO & _). pose proof (resetkeep_status x1 Ck) as ST.
    pose proof (resetkeep_prev x2) as PV2.
    (* zlib 1.4 (the HZ restatement): the pair through the keep-reset, on the pair with the call's stream *)
    assert (HZX : HZ14 x1 x2) by (apply (HZ14_by ds1 ds2); [exact HZ0 | reflexivity | reflexivity]).
    pose proof (resetkeep_hz14 x1 x2 HZX Ck MZ) as HZK.
    destruct (deflateResetKeep x1) as [k1 r1] eqn:E1, (deflateResetKeep x2) as [k2 r2] eqn:E2.
    cbn [fst snd] in R, DK, M0, PO0, RO, SK, PV2, ST, HZK. subst r1 r2.
    unfold sfk in SK. injection SK as SKl SKs SKw SKh SKp SKhs SKla SKhw SKwn SKbs.
    cbn [fst snd].
    split; [rewrite (strm_eq _ _ _ DK); reflexivity|].
    split; [exact DK|]. split; [| split; [| split; [| split; [| split]]]].
    + exact HZK.
    + intros _. exact PO0.
    + rewrite SKbs, SKs. exact BS.
    + rewrite SKla. exact LA.
    + unfold dcells in *. rewrite SKwn, SKw, SKp, SKh, SKhs. exact DC.
    + split; [rewrite SKs, SKhw; exact SH|]. apply gze_reset_vac. exact ST.
Qed.

(** ** deflatePrime *)

Lemma bi_flush_facts : forall s,
  ds_pending s <= ds_pending (bi_flush s) <= ds_pending s + 2 /\ ds_pending_out (bi_flush s) = ds_pending_out s
  /\ arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s) /\ sfs (bi_flush s) = (ds_level s, ds_matches s,
     ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s, ds_pending (bi_flush s),
     ds_pending_out s, ds_high_water s, ds_window s, ds_block_start s, ds_insert s)
  /\ ds_prev (bi_flush s) = ds_prev s.
Proof.
  intros s. unfold bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta; unfold put_byte; pj;
    rewrite ?arr_len_set2; repeat split; lia.
Qed.

(** the fields deflatePrime leaves alone (all of [sfs] but pending, and pending_buf's length) *)
Definition pfields (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_strstart s, ds_w_size s, ds_head s, ds_prev s, ds_hash_size s, ds_lookahead s,
   ds_pending_out s, ds_high_water s, ds_window s, arr_len (ds_pending_buf s), ds_block_start s,
   ds_insert s).   (* zlib 1.4 (the HZ restatement): the pair HZ14 reads insert *)

Lemma prime_step_rel : forall s1 s2 b v, DREL s1 s2 -> PO s1 -> ds_pending s1 + 2 <= arr_len (ds_pending_buf s1) ->
  DREL (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) (tr_flush_bits (set_bi_valid (set_bi_buf s2 b) v))
  /\ PO (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v))
  /\ ds_pending (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) <= ds_pending s1 + 2
  /\ pfields (tr_flush_bits (set_bi_valid (set_bi_buf s1 b) v)) = pfields s1
  /\ ds_prev (tr_flush_bits (set_bi_valid (set_bi_buf s2 b) v)) = ds_prev s2.
Proof.
  intros s1 s2 b v DR [P0 P1] Room. unfold tr_flush_bits.
  destruct (bi_flush_facts (set_bi_valid (set_bi_buf s1 b) v)) as ((A1 & A2) & B1 & B2 & B3 & _).
  destruct (bi_flush_facts (set_bi_valid (set_bi_buf s2 b) v)) as (_ & _ & _ & C3 & C4).
  pj. pj_in A1. pj_in A2. pj_in B1. pj_in B2. pj_in B3. pj_in C4.
  split; [| split; [| split; [| split]]].
  - apply bi_flush_pm.
    + apply set_bi_valid_relh, set_bi_buf_relh. exact DR.
    + unfold PO. pj. split; [exact P0 | exact P1].
    + pj. lia.
  - unfold PO. rewrite B1. split; [exact P0 | lia].
  - exact A2.
  - unfold sfs in B3. injection B3; intros. unfold pfields. rewrite B1, B2. congruence.
  - exact C4.
Qed.

Lemma prime_loop_rel : forall f s1 s2 bits value, DREL s1 s2 -> PO s1 ->
  ds_pending s1 + 2 * Z.of_nat f <= arr_len (ds_pending_buf s1) ->
  DREL (deflatePrime_loop f s1 bits value) (deflatePrime_loop f s2 bits value)
  /\ PO (deflatePrime_loop f s1 bits value)
  /\ pfields (deflatePrime_loop f s1 bits value) = pfields s1
  /\ ds_prev (deflatePrime_loop f s2 bits value) = ds_prev s2.
Proof.
  induction f as [| f IH]; intros s1 s2 bits value DR PO1 Room.
  - cbn [deflatePrime_loop]. split; [exact DR|]. split; [exact PO1|]. split; reflexivity.
  - cbn [deflatePrime_loop]. cbv zeta. pj.
    pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
    replace (ds_bi_valid s2) with (ds_bi_valid s1) by congruence.
    replace (ds_bi_buf s2) with (ds_bi_buf s1) by congruence.
    match goal with |- context [tr_flush_bits (set_bi_valid (set_bi_buf s1 ?B) ?V)] =>
      destruct (prime_step_rel s1 s2 B V DR PO1 ltac:(lia)) as (DR' & PO' & Pe & PF & PV);
      set (u1 := tr_flush_bits (set_bi_valid (set_bi_buf s1 B) V)) in *;
      set (u2 := tr_flush_bits (set_bi_valid (set_bi_buf s2 B) V)) in * end.
    assert (Lb : arr_len (ds_pending_buf u1) = arr_len (ds_pending_buf s1)) by (unfold pfields in PF; congruence).
    match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end.
    + split; [exact DR'|]. split; [exact PO'|]. split; [exact PF | exact PV].
    + match goal with |- context [deflatePrime_loop f u1 ?b ?v] =>
        destruct (IH u1 u2 b v DR' PO' ltac:(lia)) as (DR'' & PO'' & PF'' & PV'') end.
      split; [exact DR''|]. split; [exact PO''|]. split; [congruence | congruence].
Qed.

(** r16 (GZE): the prime loop keeps status and gzindex *)
Lemma bi_flush_sgz : forall s, ds_status (bi_flush s) = ds_status s /\ ds_gzindex (bi_flush s) = ds_gzindex s.
Proof.
  intros s. unfold bi_flush, put_short.
  destruct (ds_bi_valid s =? 16); [| destruct (8 <=? ds_bi_valid s)]; cbv zeta; unfold put_byte; pj; split; reflexivity.
Qed.
Lemma prime_loop_sgz : forall f s bits value,
  ds_status (deflatePrime_loop f s bits value) = ds_status s /\ ds_gzindex (deflatePrime_loop f s bits value) = ds_gzindex s.
Proof.
  induction f as [| f IH]; intros s bits value; cbn [deflatePrime_loop]; [split; reflexivity|]. cbv zeta. unfold tr_flush_bits.
  match goal with |- context [bi_flush (set_bi_valid (set_bi_buf s ?B) ?V)] =>
    destruct (bi_flush_sgz (set_bi_valid (set_bi_buf s B) V)) as (E1 & E2);
    set (u := bi_flush (set_bi_valid (set_bi_buf s B) V)) in * end.
  match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end.
  - split; [exact E1 | exact E2].
  - match goal with |- context [deflatePrime_loop f u ?b ?v] => destruct (IH u b v) as (F1 & F2) end.
    split; [rewrite F1; exact E1 | rewrite F2; exact E2].
Qed.

(** DEQs of a new pair whose pending count moved, pending_out staying 0 *)
Lemma DEQs_by_p : forall s1 s2 t1 t2, DEQs s1 s2 -> DREL t1 t2 -> pfields t1 = pfields s1 -> ds_pending_out s1 = 0 ->
  ds_prev t2 = ds_prev s2 -> deq_gze t1 t2 -> DEQs t1 t2.
Proof.
  intros s1 s2 t1 t2 (DR & HZ0 & P0 & BS & LA & DC & SH & _) DR' E PO1 P2 GZ.
  unfold pfields in E. injection E; intros.
  unfold DEQs, HZ14, HZn, PH, FWQ14, dcells in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
  rewrite ?P2.
  split; [exact DR'|]. split; [exact HZ0|].
  split; [intros _; exact PO1 | split; [exact BS | split; [exact LA | split; [exact DC | split; [exact SH | exact GZ]]]]].
Qed.

(** deflatePrime_m under r6f's guard (pending = 0 once the state check passes). The single-state fact: room for the
    loop's at most 2 bytes per trip (20 trips) in pending_buf. *)
Theorem deq_prime_core : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) -> DEQs ds1 ds2 ->
  40 <= arr_len (ds_pending_buf ds1) ->
  snd (deflatePrime_m ds1 bits value) = snd (deflatePrime_m ds2 bits value)
  /\ DEQs (fst (deflatePrime_m ds1 bits value)) (fst (deflatePrime_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G DQ Room.
  pose proof DQ as (DR & _ & PZ & _).
  unfold deflatePrime_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  destruct (deflateStateCheck ds1) eqn:Ck; [split; [reflexivity | exact DQ]|].
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_lit_bufsize ds2) with (ds_lit_bufsize ds1) by congruence.
  replace (ds_pending_out ds2) with (ds_pending_out ds1) by congruence.
  destruct (_ || _); [split; [reflexivity | exact DQ]|].
  cbn [fst snd]. split; [reflexivity|].
  assert (P0 : ds_pending ds1 = 0) by exact (G eq_refl).
  assert (PO1 : PO ds1) by (unfold PO; split; [exact (PZ P0) | lia]).
  destruct (prime_loop_rel 20 ds1 ds2 bits value DR PO1 ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))
    as (DR' & _ & PF & PV).
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0).
  destruct (prime_loop_sgz 20 ds1 bits value) as (S1 & G1). destruct (prime_loop_sgz 20 ds2 bits value) as (_ & G2).
  exact (DEQs_by_p _ _ _ _ DQ DR' PF (PZ P0) PV (deq_gze_keep _ _ _ _ GZ0 S1 G1 G2)).
Qed.

(** ** the rows in ZdLiftU r2's form *)

(** the twin's shape (srep_def0's model facts) gives the first state's: lengths through DREL, scalars through dcoreq *)
Lemma shape_twin : forall ds1 ds2, DREL ds1 ds2 ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) ->
  arr_len (ds_head ds1) = ds_hash_size ds1 /\ arr_len (ds_prev ds1) = ds_w_size ds1 /\ 0 < ds_w_size ds1
  /\ 0 <= ds_hash_size ds1 /\ 0 <= ds_strstart ds1 <= 65536
  /\ L_CODES <= arr_len (ds_dyn_ltree_fc ds1) /\ D_CODES <= arr_len (ds_dyn_dtree_fc ds1)
  /\ BL_CODES <= arr_len (ds_bl_tree_fc ds1) /\ 0 <= ds_high_water ds1 /\ 40 <= arr_len (ds_pending_buf ds1).
Proof.
  intros ds1 ds2 DR SZ TL (S & p & IV).
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & Lbs & Wsz & _ & Pl & Hl & Pbl & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw).
  destruct TL as (T1 & _ & T2 & _ & T3 & _).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  assert (P7 : 2 ^ 7 <= 2 ^ (ds_hash_bits ds2 - 1)) by (apply Z.pow_le_mono_r; lia).
  unfold L_CODES, D_CODES, BL_CODES.
  repeat split; try lia.
Qed.

Theorem deq_reset_ok : forall ds1 ds2 zc,
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateReset_m ds1 zc) = snd (deflateReset_m ds2 zc)
  /\ DEQs (fst (deflateReset_m ds1 zc)) (fst (deflateReset_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (deq_reset_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_prime_ok : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflatePrime_m ds1 bits value) = snd (deflatePrime_m ds2 bits value)
  /\ DEQs (fst (deflatePrime_m ds1 bits value)) (fst (deflatePrime_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (deq_prime_core ds1 ds2 bits value G DQ Rm).
Qed.

(** ZdLiftU's DEQ_RESETKEEP with ZdDeqU r3 (            's              form): the guard premise first *)
Theorem deq_resetkeep_ok : forall ds1 ds2 zc, (ds_level ds1 = 0 -> ds_matches ds1 = 0) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateResetKeep_m ds1 zc) = snd (deflateResetKeep_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep_m ds1 zc)) (fst (deflateResetKeep_m ds2 zc)).
Proof.
  intros ds1 ds2 zc MZ SZ TL IV DQ.
  destruct (shape_twin ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & L1 & L2 & L3 & _ & _).
  exact (deq_resetkeep_core ds1 ds2 zc DQ L1 L2 L3 MZ).
Qed.
