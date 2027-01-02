(* RELOCATED Tgt_checksum_fuzzer_dsl_asan -> Tgt_checksum_fuzzer_dsl_asan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrA.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Export Tgt_checksum_fuzzer_dsl_asan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DAImg () := KReplay.lz_vm "##DjI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!sD19Datatypes6option00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!t/<4bool00C!sF<andbC56Stdlib6ZArith6BinInt1Z3leb!v`>Z02C!wI@;bv_unsigned!t3=add!w&G1K!vdC1C69OSSVerify4zlib:api_driver6images4Asan@Asan_s!v\%_000!s_[!t@\2!s_[3!u|D2I!zJ72eq!xu?negbC!zBW<seg_writableK!zEA2!z#>tb!yaAD!ya-_in_range!u`83and00!t9<2!tu/!{961!s`>t!trA:bv_modulus!sk<9leb_spec!}j=7reflect!#4l-!vn8!ty=9lt!t4&K!x{;1!#4a73notI!v=?!tb>list01I4!tb&9micromega:ZM!s1';!tw%Proof!#4e>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F3!uuF3!wH<8B!sJ&C!z9@CZ!sT$Checker_sound!sXA=!sX0C!z,<4find!u9F7!w:I5!#5,75False00!#7LJ>Riscv!sE+<find!#9>&C:!#9s+6!}B$s!#9z23lib;asan_agrees4D17b3DUA5DAImg5psegs!sne@p_!tg/_!{oG5C9!tET3Lib3Mem7ro_addr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments.
Definition p_init_pc : N := Tgt_checksum_fuzzer_dsl_asan.M.init_pc.
Definition p_phdrs : PhdrInfo := Tgt_checksum_fuzzer_dsl_asan.M.phdrs.

(** Segment windows (Z literals). *)
(* unused in this slice, removed at assembly: p_ro_lo *) Definition p_ro_hi   : Z := AddrA.seg1_lo.
(* unused in this slice, removed at assembly: p_text_lo *) Definition p_text_hi : Z := AddrA.seg2_lo.
(* unused in this slice, removed at assembly: p_rw1_lo *) Definition p_rw1_hi  : Z := AddrA.seg3_lo.
(* unused in this slice, removed at assembly: p_rw2_lo *) Definition p_rw2_hi  : Z := AddrA.img_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size): the
    address space the kernel already used at execve (what brk/mmap placement
    must avoid). *)
(* unused in this slice, removed at assembly: plain_reserved *)
(* unused in this slice, removed at assembly: reservedZ_plain *)

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrA.img_lo, Z_to_bv 64 (addr! (AddrA.seg0_hi - AddrA.seg0_lo))); (Z_to_bv 64 AddrA.seg1_lo, Z_to_bv 64 (addr! (AddrA.seg1_hi - AddrA.seg1_lo)));
   (Z_to_bv 64 AddrA.seg2_lo, Z_to_bv 64 (addr! (AddrA.seg2_hi - AddrA.seg2_lo))); (Z_to_bv 64 AddrA.seg3_lo, Z_to_bv 64 (addr! (AddrA.seg3_hi - AddrA.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(** The top of the reservations ([Run.valid_brk]'s lower bound for the
    initial break). *)
Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrA.img_hi.
Proof. vm_compute. reflexivity. Qed.

(** Permission flags of the four segments, computed once. *)
(* unused in this slice, removed at assembly: p_seg_flags *)

(** [find_segment] on this image, by address window (size-1       ). *)
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrA.img_lo <=? z) && (z + 1 <=? AddrA.seg1_lo) then Some Tgt_checksum_fuzzer_dsl_asan_segment_000
    else if (AddrA.seg1_lo <=? z) && (z + 1 <=? AddrA.seg2_lo) then Some Tgt_checksum_fuzzer_dsl_asan_segment_001
    else if (AddrA.seg2_lo <=? z) && (z + 1 <=? AddrA.seg3_lo) then Some Tgt_checksum_fuzzer_dsl_asan_segment_002
    else if (AddrA.seg3_lo <=? z) && (z + 1 <=? AddrA.img_hi) then Some Tgt_checksum_fuzzer_dsl_asan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(** Read-only addresses (for [mem_inv]/[ro_addr]): the r-- and r-x segments. *)
Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((AddrA.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrA.seg2_lo))%bool.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAImg ()) [] "#4aSp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000Sg0011S10Q!s%1g001VS11O!s$-S12O1S13O1g002;g002YS14g003;S15!s=$4:S16Q14Q!s6'ZS17g0058S18g005US19Q!t=4!s%12!tD/!tN/:g0063S1;Q13f0O2S1<O2S1=Q!t&$6]S1>Q1<Q19Q!u0$2S1?Q!t=E0!uf%7:S1@Q!s%&0!s+$!tE&AO1S1B!tc9!tk,CO2O2g007_S1DQ15g008AO2S1EQ!v1,Q17Q18Q1CQ1<O2!s1$!tqKQ!tl,!to%!te$F!teA!ti%GO2O2Q!td'9:O2S1H!td6G!tdZ!s2+B!t\GI!t\0:3O2S1J!t\6I!t\W0!x,-!vH+!vCF!s$%S1K!tk1lO2S1Lg00;eS1M!tm$n010!s#$20000!s401!s4?!{|-<GS1N!uh+Q16f0g00<ag00=?f0!tX%Og00>AS1Pi201xi213segn1011!tG$21012100!vL':Q!{}%!{]$QO2S1Rg00>aS1SQ1QQ!xr%O3i221opB0122g00?>!|X+Tg00@1S1Ug00@LS1Vg00@hS1W!wL$g00AFS1XQ1<g00AbQ13O1S1YO2O2S1Zg00BKS1[!tU$Q!sU$BnS1\Q1V!s9'Q1R!x;&!tx'!sa$]O2!v#$!sQ+!sA$3!wL%!vB0!y81f1!sr$>!sW&5O2S1^!~X/_Q1CO2S1`O2Q!}9;^!t`&_!v=&Q!{|;!sO-!z|&!zo:!sO-!y`&LQ!yNdOQ1P!xg8f1Q1SQ1^!xL+f1!ve04!we%aQ1[Q!v/+b!w3'!s7%Q1`O2S1c!vm06O2!vj,!s^&d!wn-!sN'7!sN6e!w~@g00CQS1f!zf%g!wa<!t,$9O2S1hO2S1i!tm'h!xR/j!w~Ch!wU&j!w~C!sO-!w~]S1k!x%LQ1f!x&$h!u9$S1l!x,-!v|'8!v|6m!x:$C!u$$S1n!wW'!s7%Q1iO2S1o!vc0:!xs%p!x,-!sA';!sA%q!wx@!tx$fO2S1r!wt4!}<2=O2S1s!wh/t!uU&u!wk>s!wB&t!wkC!sO-!wk_v!wkTs!u<&wO2S1x!wn+!ve'<!ve%y!wa$!uh'z!w3'!s7%Q1uO2S1{!vN0>!xO1!s^$|!|u6?!sN6}!w{?!wp4g!wD<!t/$AO2S1~O2S20!to'~!x5-21!waC~!wa%21!waQS22!s733!wdT~!v0%24O2S25!|T4@!v[526!wq$G!u-$S27!w6'!s7%Q20O2S28!v@0B!xR$29!wd-!sA'C!sA%:!wWPr!wW4!|Z2EO2S2;!wK/<!wK$S2=!wN=2;!wN&<!wNS>!s73?!wNS2;!v{&@O2S2A!wN+!vE'D!vE%BQ1[Q!uB+C!vk&!s7&Q2=O2S2D!v$0F!x/1!s^$E!|46G!sN6F!w[ag!{W<!t@$!t1$!uj$H!u$&2G!tQ/!wIAS2I!w;3J!s73K!wLTG!wL&LO2S2M!{t4H!vC6N!{t$IQ!uA%O!vv'!s7%Q2HO2S2P!uo0J!x:%Q!wL-!sA'!uj$S2R!w?ar!w?4!|,2MO2S2S!|,/T!w6$S2U!w9@V!w$3W!s73X!w9TS!w9&YO2S2Z!w9+!v0'L!v0%[!{_$!tt'\!{_'!s7%Q2UO2S2]!uZ0N!wr1!s^$^!{_6O!sN6_!wFrg!vr>`!s73a!s73b!s71!#7{E!uO$QO2S2c!v|&dO2S2e!{74P!us6fg00D1Q!sa+g!vP$X!s7'Q!sr%h!t7,RO!#8h&i!v~'X!sA&S!sA+j!vqrr!vq>k!s73l!s73m!vqIS2nQ1g!vT%!uI'T!uI+og00DTS2!#DK$fO2S2!#D;&2nQ1rO3ei232l7pB0123f0O1g00DnS2rQ2oO1S2sp-0g00EGS2tg00EeS2ug00FES2v!sS$G1S2wQ!s3'QQ2tf!}e$xg00GoS2yQ2t!sB$HMS2zg00I1S2{!s;'I\S2|g00J;S2}Q2}g00J[S2~g00K;S30Q!sQ&Q2|Q!sG$Q!sB%_S31Q!t`$LJS32Q2t!#Gf$33g00LmS34g00MT!s>$1O2S35O4g00N7S36O7S37Q1MQ2}O1Q2z!t27Q!tI9Q!tD'NWQ2tQ35Q!tJ&!z_'O3S38Q34Q33O4Q!t:%9!t:'g00O:!s}7f3O6S3:O8S3;O8g00O^!sM,~O2S3<g00P@f0f2Q!x0'g00Q2f0f2O2Q1fO3dg00Q^!t\$Wf1O3O4S3=i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x}$7i284__p!s4%8p-0!t'$VQ1Cf0O2S3>!}_%f1!#7M,3?!wO&@f3pB1000S3A!s/%pB1127!s+$8f0!|{'fQ1PO3S3B!z{&VO2S3CfIfMO4i297__arith!tn$9S3D!z}-!#3S$PO2S3E!{0$:1n!tz$:f0O1i2;1bi2<1ri2=1ln10212;12<01021112=1112:!t#$;!s+$<i2>2l6!si$>f0O1Q2rQ2fO1S3FQ2gQ2hQ!#3F'!#34r3E!#34<3G!s73H!s73I!#34I3J!#34&2o!y`+Q3J!~j%!up/sQ!w2+3JQ!w#&?2n0!sK$?f0O1!vqG!wV,n11!wGF@2l5!sZ$@!wG+[O1S3KQ2\Q2]Q!#;g'!#;Hs7Q1Pf!{%$L!wQ>M!s73N!s73O!#;RI!#;2%2f!yq~!yq$!uP$!#8L$3P!uQ>Q!s73R!s73S!y|KT!y|8T!y|AT!y|%!yvV!yB%!}[~!}[&!vh&PO2S3U!vh>V!s73W!s73X!vhKY!vh8Y!vh-@!vh5Y!}f'A2n!#7d$A!vnP?!}fK!~</!#6]FB2l4!sZ$B!~<+NO1S3ZQ2OQ2PQ!#K8'!#J~a3EQ1JQ!#J'33[!s73\!s71!}c=!#Im$2[!#45q!tw&!#H023]!s73^!#3\~!#3\E!tw&!#F623_!s73`!{@Ka!{@8a!#3&@a!#3&~!#3&V!v6%!#=84!#M$1S3c!v6Kd!v68d!~PAd!v6-!~J~!}n&!#<|s!vd&!#<K3e!s73f!{m~!{mM!#;q4g!s73h!x]Ki!x]8i!x]Ai!x]\B!{m~Q!#;?4j!s73k!v6Kl!v68l!v6-B!v65l!#;?&C2n2!sK$C!v<PA!{sP!#G'{D2l3!sZ$D!#;m'BO1S3mQ2CQ2DQ!#dM'!#d-a3LQ1JQ!#c,33n!s73o!s71!},=!#bo$2N!#=frP!#=f8p!s73q!twK!#=fzP!#=f8r!s73s!#4w~!#4wFP!#=f8t!s73u!}gKv!}g8v!#=f@v!#=f~!#=fWP!#=f8w!s73x!v6Ky!v68y!#8/@y!#=f~!#=f~!#=f%P!#=f8z!s73{!{m~!{mM!#=f4|!s73}!x]K~!x]8~!x]A~!#=f~!#=fWP!#=f740!s731!v6J42!v6742!#=f?42!v6-!#=`~!#=`P!#=+$!#QktU!#;'74!$%h1S44!s71!#;'~!#;'8U!#;'745!s736!~<~!~<HU!#;'747!s738!{+K9!{+89!~<@49!~<~!~<YU!#;'74:!s73;!v6K<!v68<!~<A<!~<~!~</D!#;'yU!#;'74=!s73>!{m~!{mM!#;'34?!s73@!x]KA!x]8A!x]AA!x]\D!{m~!#;'5B!s73C!v6KD!v68D!v6-D!v65D!#Qk&E2n!#O]$E!v<PC!{sP!#g0~!#g0MF2l!#TO$Ff!#RA&6O1S4EQ27Q28Q!$<8'!$;~P3EQ1HQ!$:L34F!s71!}9=!$:6$2B!#Sp`!tU&!$7U24G!tUK!#SNh!tU&!$4q24H!tUK!#?#h!tU&!$2T24I!#5n~!#5n4!tU&!$0824J!~<KK!~<8K!#R@?4K!#R@~!#R@E!ul%!#~p34L!ulKM!ul8M!#A%@M!#Qv~!#Qvs!vB&!#}a24N!z_~!z_<!#|e34!$#8IS4P!wq8P!wqAP!#Et~!#EtE!ul&!#{i24Q!ulKR!ul8R!#?s@R!#Ph~!#Ph~!#PhE!vp&!#{324S!#8E~!#8E:!#zi34T!|d~!|d=!#zG24U!yvKV!yv8V!|dAV!|d~!|dN!#y}24W!ulKX!ul8X!|dAX!#O8~!#O8s!vB&!#y[24Y!z_~!z_=!#y924Z!wqK[!wq8[!wqA[!#NL~!#NLE!ul&!#xo24\!ulK]!ul8]!#N&@]!ul-!#M|~!#M|~!#MH$!#x[b!wF&!#x924^!#8sJ!#Kin!#wo34_!#:J~!#:J;!#wM24`!~i~!~i=!#w'24a!{{Kb!{{8b!#:J@b!#:J~!#:JL!#va24!$5IJ4!$5I74d!#5W@d!#:J~!#:Jz!#v?24e!z_~!z_=!#uu24!$6VIS4g!wq8g!wqAg!#:J~!#:JK!#uS4!$7KJ4!$7K74i!#:J@i!#:J~!#:J[!#9t%!#Kig!#u14j!#8E~!#8E:!#tg4k!|d~!|d<!#tE4l!yvKm!yv8m!|dAm!|d~!|dN!#s{3n!ulKo!ul8o!|dAo!|d~!|d/F!#8Em!#sY4p!z_~!z_=!#s73q!wqKr!wq8r!wqAr!wq\F!z_o!#rm3!$<jIS4t!ul8t!ul-F!ul5t!#rm&G2n!$X;$G!urPE!zeP!$F^~!$F^{H2l!$],$H!v]%rQ1yO1S4uQ1zQ1{Q!%5;+!%4tO3LQ1HQ!%3934!%7wJ!%2{%26!#traPQ!#tr7w!tUK!#tri!tU%!#tr3x!tUK!#P/i!tU%!#tr3y!tUK!#>hi!tU%!#tr3z!#7/~!#7/5!tU%!#tr3!$A>IS4|!#4A7|!#tr5!$wV%2uQ2vO1Q!$};%Q2xQ!$}&%!${AV!${6&GO2S4}Q34Q35!${/&4~!$|C'3;O8Q3<Q3=!~Q$4!s+$5!s+$!$v]$!%#W$!$yJ-Gf0O2S50Q!$x}93BQ3CfAfMO!st%9S51!uu,!#wJ~!#wJE!xD$!#wJ352!xDJ53!xD753!#UM6!ul+53!#wJ~!#wJt!vB%!#wJ254!}7~!}7<!#wJ355!wqK6!wq86!wqA6!#Z@~!#Z@F!ul%!#wJ257!ulK8!ul88!#Kg6!ul,8!#wJ~!#wJ~!#wJF!vp%!#wJ259!#:u~!#:u:!#wJ35:!|d~!|d=!#wJ25!$DnJ5!$Dn75<!|dA<!|d~!|dN!#wJ25=!ulK>!ul8>!|dA>!#c~~!#c~t!vB%!#wJ25?!z_~!z_=!#wJ25!$FpJ5!$Fp75A!wqA!$Fp~!$FpF!ul&!#wJ25B!ulKC!ul8C!#UM6!ul,C!#wJ~!#wJ~!#wJt!wF%!#wJ25D!#8sJ!#NAn!#wJ35E!#:J~!#:J;!#wJ25F!~i~!~i=!#wJ25G!{{KH!{{8H!#:J5!#NA~1IO2S5I!#NA05J!#NA^I!#NA$K!#NA@9!#NA-L!uu,!#<z~!#<zK!#yz25M!xDKN!xD8N!#8/7!ul+N!#<z~!#<zz!#yz25O!}7~!}7=!#yz25P!wqKQ!wq8Q!wq6!}7[g00R=S5R!}SV5g00RaQ4}!}J+SO6S5T!}O\Xf0!#Yf$5Ug00SHS5V!%Rw%5W!}`A1!}`,!vC,!#?x~!#?xJ!#|x35!%FNJ5!%FN75Y!#?x5!#6{[!xeX!%ZS$!#7@$KO2!xk&O6S5Z!#79^>f0!%Xk,5[!%g3$!xp,\!xpA5!xp5Y!$#|~!$#|~!$#|F!yt%!$#|25]!#@w~!#@w:!$#|35^!#6f~!#6f:!$#|35_!|zK`!|z8`!#;Y@`!#3h~!#3hL!$#|25!$<1J5!$<175b!#Lb7!ul+b!$#|~!$#|t!vB%!$#|25c!z_~!z_=!$#|25d!wqKe!wq8e!#8[~!#8[L5I!#>@'fO6S5g!#8V]5[!&%5$!#8G+h!#8G@=!#Hs-i!v8,!$&o~!$&oE!x_%!$&o25j!x_Kk!x_8k!$&o6!ul,k!ul-!$&i~!$&i~!$&iP!$&5$!$vJcUQ!$$V65l!#<<J!$$Vi!tU%!$$V25m!tUK!#Y;i!tU%!$$V25n!tUK!#?Bi!tU%!$$V25o!#7a~!#7a5!tU%!$$V25!$:6IS5q!~$8q!#l_@q!#Vc~!#VcF!ul$!#}~4r!ulKs!ul8s!#gl@s!#Vc~!#Vct!vB%!#}~3t!z_~!z_<!#}~4!%QEJ5!%QE75v!wqAv!#F{~!#F{F!ul%!#}~3w!ulKx!ul8x!#l_@x!#Pa~!#Pa~!#PaF!vp%!#}~3y!#8E~!#8E:!#}~4z!|d~!|d=!#}~3!$9uJ5!$9u75|!|dA|!|d~!|dN!#}~3!%U&J5!%U&75~!|dA~!#Pa~!#Pat!vB%!#}~260!z_~!z_=!#}~26!%VeJ6!%Ve762!wq@62!#Mn~!#MnF!ul%!#}~263!ulK4!ul84!#Mn7!ul+4!#Mn~!#Mn~!#Mn,!#M@$!#}~c!wF%!#}~265!#8sJ!#Kin!#}~366!#:J~!#:J;!#}~267!~i~!~i=!#}~26!%ZJJ6!%ZJ769!#d,?69!#:J~!#:JL!#{N26!$=gIS6;!ul8;!#d,?6;!#:J~!#:Jz!#{N26<!z_~!z_=!#{N26!$>=J6!$>=76>!#d,~!#d,L!#{G+6?O6S6@!#d,aG!#d,,!#d&@E!#d&,6A!v5,!#=:~!#=:J!#{@36!$<:J6!$<:76C!#=:6!ul,C!#=:~!#=:[!#<d%!#NYg!#x<36D!#;5~!#;5:!#x<36E!#3T~!#3T:!#x<36!$;dIS6G!yv8G!#8G@G!|d~!|dN!#x<26H!ulKI!ul8I!#Fx7!ul+I!|d~!|d/H!#;5m!#x<36J!z_~!z_=!#x<26K!wqKL!wq8L!#5W@L!wq\H!z_o!#uI26!$?>J6!$?>76!$?>-H!ul5!$?>%i2I2n!&]e$I!urPG!zeP!$Nc~!$Nc~!%n,MJ2l!&bW$J!w3%rQ1mO1S6OQ1nQ1oQ!'4m+q!y4>3E!y4$!'2?K!'2%%y!$zuO!t3%!'-fK!$zSX!t3&!''KJ!#xYX!t3&!'$2J!#SLX!t3&!&}+J!#>sX!t3&b!#6p~!t3'!&w_J6!%fl76!%fl-!$xYc!$wy,!sH:6?!#J6+:O8S6Q!#J;HS6R!td&50Q1VQ3?!$Fc$6S!&rV'6T!#JC4S6U!$xZ,E!#JF+V!uv,!#9#+!$xZ~!$xZ%!w{%!&pNK6W!w{8W!w{-!#{~'!uJ,W!uJ-!$x8~!$x8W!ux&O!|&~!|&'!&mWK6!%cD76X!w,AX!w,\B!yQ^!$LiJ6!$Li76Y!#]f6!uJ,Y!#]f[!$w&~!$w&W!vN&\!#88~!#88%!&jM~!t3,!&iaJ6Z!xh8Z!{4AZ!{4~!{4=!%ZRJ6!%i'76[!{4A[!{4~!{4/D!#5_]f!yQ~!yQ+!%VxJ6\!w,8\!w,A\!#i{~!#i{4!uJ&!&fYJ6!%lh76!%lh7!uJ,!%lh~!%lh~!%lhc!v|&o!#HT~!#HT%!&dm~!t3,s!|o~!|o+!$8vJ6^!zK8^!#7B5!#l3\!$r4+!#H,L_!#H,&KQ!#Go8`!$r0,!#Go,a!u9,!#96~!#96:!&dEJ6!$ZE76b!#5/7!uJ+b!#96~!#96i{!{E~!{E+!$4iJ6c!w,8c!w,6!{E]T!{ET!{B'W!{B8!$og,E!$iu16c!#:y~!#:y:!&clK6!%tx76d!#:y5!w5]Z!w5\\!w5A5!w55d!#<d~!#<d[!$DIW!x9&4!#;%~!#;%%!&d#~!t3,!$/oK!$e=76e!#6i@e!|w~!|w=!%D_J6f!uJ8f!#Dr7!uJ+f!{4~!{4/F!#95\!&ac~!t3,!%A,J6!%~,76g!#4~og!#4~[h!#4~@=!#AN-h!u3,!xs[F!{?^!&ayJ6!&#Q76!&#Q-!#vd+!uJ+!&#Q-!$jA~!$jA~!$jA~!$jA%!wR&!&aC~!t3+G!#Nn~!#Nn%!&`W~!t3,I!#4@~!#4@&!&_kJ6j!|-,!#NOf!sH;f!#o}/!#4EPK!#ow&IO2!#ot&!#4U7!v4&PQ1fO3S6k!#O3$=!#4c+l!~?'j!#ab6!'k]%PO2S6m!sP,!#O]~!#O]9!&b+K6n!#55,!uU,n!#?r7!uJ+n!#O]~!#O]h!&ab~!t3,!&a@J6o!|4gS!|4C!%rP-!|4TU!%rU%1!|3B!{}%1fA!{},p!y/'o!yNAo!#FB~!#FB;!&c?J6!$vB-!uJ,q!#FB7!uJ+q!#NP~!#NP~!#NP;S!#:c~!#:c&T!}U~!}U+!&b1J6r!xh8r!{4Ar!{4~!{4=!&agJ6s!uJ8s!{4As!#NP~!#NPiY!yQ~!yQ+!&`{J6t!w,8t!w,At!#Lb~!#Lb;!&`YJ6u!uJ8u!#Lb7!uJ+u!#Lb~!#Lb~!#Lb,!$i5W!v|&^!#K#~!#K#&_!#7B~!#7B&`!|o~!|o+!%IvJ6v!#Ex7v!#7B@v!#7B~!#7B;!$'3Kw!uJ8w!#3;@w!#7B~!#7Bie!yQ~!yQ+!&]sJ6x!#HDf!$f084~O6!$BjC@!#H]]0!$et+6S!s2+!#HhEAfEO4S6y!t%$9S6z!yV'x!yuAx!#:2~!#:2;!$0GK{!|A/!uJ+{!#:2@{!#:2~!#:2[!$f,W!vN&j!#8O~!#8O&k!}|~!}|+!&_3J6|!#SB~!#SB'!%wQ-!#SBYI!#SBK9!#SB+!$Vy&6|!}UA|!}U~!}U=!&a2J6!%6Q-!uJ,~!}UA~!}U~!}U/H!#:p]p!{r~!{r+!&`FJ70!#5\670!w,@70!w,\H!yQ^!&_|J71!uJ81!uJ-H!uJ51!uJ-!$eb~!$eb~!$eb~!$e-$!&_hQ!x$&!&_F~!t3+!&^|~!t3+!&^Z~!t3+y!#=%~!#=%&z!#45~!#45&!%JUJ7!%Bt-6RQ6UQ!#EF'73!}Y'2!#p26!}x,2!#p#~!#p#:!&ZaK7!%Ba-!uJ,4!#Q,?74!#p#~!#p#h!&Z?~!t3,!&YuJ75!w,85!w,A5!#U4~!#U4:!&YSK76!uJ86!#Cf?76!#m^~!#m^~!#m^:!&Y1~!t3,:!{4~!{4+!$:dJ77!xh87!{4A7!{4~!{4=!%@dJ78!uJ88!{4A8!#]B~!#]Bh!&WY~!t3,!$=0J79!w,89!w,A9!#O{~!#O{:!&VmK7:!uJ8:!#Kt@:!#m^~!#m^~!#m^h!&VK~!t3,E!#7B~!#7B&F!|o~!|o+!&U=J7!%SO-6_Q6`!#Z-'!$_V-7<!zF';!#7\@;!#7\~!#7\;!%:EJ7=!}1/!uJ+=!#3U@=!#7\~!#7\i!%$f~!%$f&!&QqK7>!#mx|37!#mxD!sa;9O6S7?!#cW\3>!%U2,@!#n<NI!%UC,7@!yo'>!z6A>!#:e~!#:e;!%'oJ7!&mB-!uJ,A!#:e@A!#n9~!#n9~!#n9:!&N4~!t3,!%'o~!%'o&!&MHK7B!#6D7B!{4AB!{4~!{4=!$&-J7C!uJ8C!{4AC!#kp~!#kph!&L\~!t3,!&L:J7D!#3;7D!w,AD!#kp~!#kp:!&H}K7E!uJ8E!#kp@E!#kp~!#kp~!#kp[!#kB%!$]bV!&H[~!t3,m!#K%~!#K%&n!#8}~!#8}&o!~R~!~R+!&G'J7F!#K%-!$7=&7F!#Jg@F!#Jg~!#Jg;!&FaJ7G!uJ8G!#;I@G!#Jg~!#Jgit!yQ~!yQ+!%3}J7!'#k-!$GY'7H!w,AH!#?P~!#?P;!&ESJ7I!uJ8I!#;I@I!#G^~!#G^~!#G^;!#xn~!#xn&5!#xn~!#xn&!&DEK7J!xh8J!{4AJ!{4~!{4=!%68J7K!uJ8K!{4AK!#G^~!#G^h!&CY~!t3,!%60J7L!w,8L!w,AL!#G^~!#G^:!&BmK7M!uJ8M!#G^@M!#G^~!#G^~!#G^,!#G0$!#i~W!&BK~!t3,6!#7B~!#7B%!&A_~!t3,!%8LJ7N!#CW7N!#7B@N!#7B~!#7B:!&@sK7O!uJ8O!#3;@O!#7B~!#7Bi<!yQ~!yQ+!#~IKP!#UV7P!w,AP!#7B~!#7B;!#zBKQ!uJ8Q!#7B@Q!#7B~!#7B[!#6l%!#E{V!&<S~!t3,E!{4~!{4+!&;gJ7!+a^-!$Q%'7R!{4AR!{4~!{4=!&;EJ7S!uJ8S!{4AS!{4~!{4/J!#5_]J!yQ~!yQ+!&:YJ7T!#3;7T!w,AT!w,\J!yQ^!#~pKU!uJ8U!uJ-J!uJ5U!uJ%i2K2n!#y?$K!uPPI!yWP!$2,~!$2,~!+5OW!sTJ=!w[%rQ1aO1Q1bQ1cQ!-MR+!-M3>3LQ1EQ!-JbOPQ!-JW+m!&;qPPQ!&;qO!t;%wO2S7V!t>%!&;|Q!t>$!-CdOPQ24O2S7W!{l%!$W<Q!t>%?!t>Q@O2S7X!t>%!#l8Q!t>%K!t>QLO2S7Y!t>%!#MFQ!t>%X!t>QYO2S7!#>pX!t>%!-7oNP!-6f$7[!#8PW!t>%!&<[J7\Q3L!#6+&!+C2'7\Q3P!#6+&!,+&47\Q3U!sE'!&:&~!&:&&!uJ$!&:&K7]!uJ8]!uJ-!+ac47]!uJ-!$bo~!$ZS%K!y\V!&:&K!yQ_!&:&K7^!w,8^!w,A^!w,\B!yQ^!$59K_!uJ8_!uJ-B!uJ5_!uJ-!#<m~!#<mP!#vT%Z!#5uU!&:&K!#5j^!&:&K!{4`!&:&J7`!xh8`!{4A`!{4~!{4=!%5uJ7a!uJ8a!{4Aa!{4~!{4/D!#5_]f!yQ~!yQ+!%0aJ7b!w,8b!w,Ab!w,\D!yQ^!&:&J7c!uJ8c!uJ-D!uJ5c!uJ-!$45~!$45P!&:&~!&:&&!v|%!&:&J!#F9^!&:&K!#7B_s!|o~!|o+!$,'Kd!zK8d!#7B@d!#7B~!#7B;!&86J7e!uJ8e!#3;@e!#7B~!#7Bi{!yQ~!yQ+!$$|Kf!w,8f!w,Af!#7B~!#7B:!&6KK7g!uJ8g!#7B@g!#7B~!#7B[!#6l%!#E{V!&4`K!#5_^!&4`K!{4_!&4`K7h!xh8h!{4Ah!{4~!{4=!$xzKi!uJ8i!{4Ai!{4~!{4/F!#5_\!&4`K!yQ`!$vVKj!w,8j!w,Aj!w,\F!yQ^!&2rJ7k!uJ8k!uJ-F!uJ5k!uJ-!#kO~!#kO~!#kOP!#qz$!$T6R!wR%!&2rJ!#f|^!&2rK!#G^^!&2rK!#8}_I!~R~!~R+!&2rJ7l!|--!#uB+l!#G^6!sE0!#G^~!#G^8!&07K7m!uJ8m!#;I6!sE0!#G^~!#G^f!&07K!yQ`!&07J7n!w,8n!w,An!#?P~!#?P;!&,nJ7o!uJ8o!#;I6!sE0!#G^~!#G^~!#G^9S!#5_~!#5_&T!{4~!{4+!&,nJ7p!xh8p!{4Ap!{4~!{4=!&,nJ7q!uJ8q!{4Aq!#G^~!#G^iY!yQ~!yQ+!&,nJ7r!w,8r!w,Ar!#G^~!#G^;!&,nJ7s!uJ8s!#G^6!sE0!#G^~!#G^~!#G^'!%?6X!v|%^!#E{~!#E{&_!#7B~!#7B&`!|o~!|o+!%&fKt!zK8t!#7B@t!#7B~!#7B;!#vwKu!uJ8u!#3;@u!#7B~!#7Bie!yQ~!yQ+!&,nJ7v!w,8v!w,Av!#7B~!#7B;!#yCKw!uJ8w!#7B@w!#7B~!#7B[!$s3X!vN%j!#5_~!#5_&k!{4~!{4+!&&~J7x!xh8x!{4Ax!{4~!{4=!&$]J7y!uJ8y!{4Ay!{4~!{4/H!#5_]p!yQ~!yQ+!&$]Kz!w,8z!w,Az!w,\H!yQ^!&$]K{!uJ8{!uJ-!$VZ5{!uJ-!&$]~!&$]~!&$]~!&$]X!x$%!$QjJ!$PG^!&$]K!#h>_!&$]J!#IA_y!#:`~!#:`&z!#45~!#45&!%-mK|!}i8|!#h>@|!#h>~!#h>:!&$NL}!uJ8}!#Ke@}!#h>~!#h>h!&$NK!yQ_!&$NL~!w,8~!w,A~!#Ol~!#Ol:!&$NK80!uJ780!#CW?80!#h>~!#h>~!#h>:!&$NK!#5_^!&$NK!{4`!$-RJ81!xh81!{4@81!{4~!{4=!%%'J82!uJ82!{4A2!#Wz~!#Wzh!&$NK!yQ`!$0vJ83!w,83!w,A3!#Ol~!#Ol:!&$NK84!uJ84!#Ke?84!#h>~!#h>~!#h>h!&$NK!#E{^!&$NK!#7B_F!|o~!|o+!&$NJ85!zK85!#7B@5!#7B~!#7B;!%$BJ86!uJ86!#3;@6!#7B~!#7Bi!$np~!$np&!&$4K87!w,87!w,A7!#7B~!#7B;!$npJ88!uJ88!#7B@8!#h>~!#h>~!#h>:!%}'K!#5__!$np~!$np&!%}'K89!xh89!{4A9!{4~!{4=!#yCJ8:!uJ8:!{4A:!#h>~!#h>h!%}'K!yQ`!%}'J8;!w,8;!w,A;!#h>~!#h>:!%}'K8<!uJ8<!#h>?8<!#h>~!#h>~!#h>[!%}'X!wR%!%}'J!#f[^!%}'K!#G^_n!#8}~!#8}&o!~R~!~R+!%}'J8=!|-8=!#G^@=!#G^~!#G^;!%}'J8>!uJ8>!#;I@>!#G^~!#G^it!yQ~!yQ+!$v~J8?!w,8?!w,A?!#?P~!#?P;!%}'J8@!uJ8@!#;I@@!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}'K8A!xh8A!{4AA!{4~!{4=!${,J8B!uJ8B!{4AB!#G^~!#G^h!%}'K!yQ_!%}'K8C!w,8C!w,AC!#G^~!#G^:!%}'K8D!uJ8D!#G^@D!#G^~!#G^~!#G^,!%}'X!v|%5!#E{~!#E{%!%}'K!#7B^!%}'K!|o`!%$oJ8E!zK8E!#7B@E!#7B~!#7B:!%}'K8F!uJ8F!#3;@F!#7B~!#7Bi<!yQ~!yQ+!#z~KG!w,8G!w,AG!#7B~!#7B;!#vwKH!uJ8H!#7B@H!#7B~!#7B[!%}'X!vN%D!#5_~!#5_&E!{4~!{4+!%}'J8I!xh8I!{4AI!{4~!{4=!%}'J8J!uJ8J!{4AJ!{4~!{4/J!#5_]J!yQ~!yQ+!%}'J8K!w,8K!w,AK!w,\J!yQ^!#{gKL!uJ8L!uJ-!%}'48L!uJ-!%|}~!%|}~!%|}~!%|}P!%|O$!,8$RUQ!%{5N!%{&Y!t3$!%{&K!$QVY!t3%!%zwJ!#iyY!t3%!%zlJ!#J|Y!t3%X!#<C~!t3'b!#5p~!t3'!%zKJ8M!#3L-!+uX&8M!#3L,!+~n48M!#3L,!$QV~!$QV&!uJ$!%zKK8N!uJ8N!uJ-B!uJ5N!uJ-!$QV~!$QVX!ux%O!yQ~!yQ'!%zKK8O!w,8O!w,AO!w,\D!yQ^!$2YKP!uJ8P!#Ss7!sE/!#SsY!$QV~!$QVX!vN%\!#5_~!#5_%!%zK~!t3,!%zKJ8Q!xh8Q!{4AQ!{4~!{4=!%&RJ8R!uJ8R!{4AR!{4~!{4/F!#5_]f!yQ~!yQ+!%$-J8S!w,8S!w,AS!#`0~!#`05!uJ%!%zKJ8T!uJ8T!#Ss7!sE/!#`0~!#`0'!$QV~!$QVX!v|%o!#E{~!#E{%!%zK~!t3,s!|o~!|o+!$&KKU!zK/!+va&8U!#7B7!sE/!#7B~!#7B9!%zKJ8V!uJ8V!#3;7!sE/!#7B~!#7Bg{!yQ~!yQ+!#~DKW!w,,!'Rd[!'Qe,!'RKQ!/0&E:O2!/0#/!'S`,!'RzS!-%6%C!-%6-1VQ1:f1!s9-!'S1?!+zm$MfQ!'S1'8X!z<'W!z[7!sE0!#:p~!#:p8!%}yK8Y!}#-!u',Y!#:p6!sE0!#:p~!#:pY!$4LX!vN%4!#95~!#95%!%}y~!t3,!#|0KZ!#6i7Z!#6i@Z!{4~!{4=!$vMK[!uJ8[!#B~7!sE/!{4~!{4,H!#95\!%}y~!t3,!$t%K\!#3;7\!#3;@\!w,\H!yQ^!%}yJ8]!uJ8!&Z&-H!uJ5!&Z&-!$U+~!$U+~!$U+~!$U+&!wR%!%}y~!t3+G!#K4~!#K4%!%}y~!t3,I!~R~!~R+!%}yJ8!&_'-!#v8+^!#K47!sE/!#K4~!#K48!%}yK8_!uJ8_!#;I7!sE/!#K4~!#K4f!%}y~!t3,!%}yJ8`!w,8`!w,A`!#?P~!#?P;!%}yJ8a!uJ8a!#?P7!sE/!#G^~!#G^~!#G^9S!#5_~!#5_&T!{4~!{4+!%}yJ8b!xh8b!{4Ab!{4~!{4=!%}yJ8c!uJ8c!{4Ac!#G^~!#G^iY!yQ~!yQ+!%}yJ8d!w,8d!w,Ad!#G^~!#G^;!%}yJ8e!uJ8e!#G^6!sE0!#G^~!#G^~!#G^'!$U+X!v|%^!#E{~!#E{&_!#7B~!#7B&`!|o~!|o+!%'\Kf!zK8f!#7B@f!#7B~!#7B;!#zMKg!uJ8g!#3;@g!#7B~!#7Bie!yQ~!yQ+!%}yJ8h!w,8h!w,Ah!#7B~!#7B;!#|qKi!uJ8i!#7B@i!#7B~!#7B[!$U+X!vN%j!#5_~!#5_&k!{4~!{4+!%}yJ8j!xh8j!{4Aj!{4~!{4=!%}yJ8k!uJ8k!{4Ak!{4~!{4/J!#5_]p!yQ~!yQ+!%}yJ8!&Z&78l!w,Al!w,\J!yQ^!%}yJ8!&Z&78!&Z&-!$U+5!&Z&-!$U+~!$U+~!$U+~!$TV$!%}yR!x$%!%}y~!t3+!%}y~!t3+!%}y~!t3+y!#:`~!#:`&z!#45~!#45&!%/cK!&`f78!&`f@8n!#h>~!#h>:!%}yK8!&`f78!&`f@8o!#h>~!#h>h!%}y~!t3,!%}yJ8!&_'78p!w,Ap!#Ol~!#Ol:!%}yL!&_'78q!#CW@q!#h>~!#h>~!#h>:!%}y~!t3,:!{4~!{4+!$-RK!&`f78!&`f@8r!{4~!{4=!%%yK!&`f78!&`f@8s!#Wz~!#Wzh!%}y~!t3,!$0vK!&]H78t!w,At!#Ol~!#Ol:!%}yL!&]H78u!#Ke@u!#h>~!#h>~!#h>h!%}y~!t3,E!#7B~!#7B&F!|o~!|o+!%}yK!&`f78!&`f@8v!#7B~!#7B;!%%8K!&`f78!&`f@8w!#7B~!#7Bi!$rF~!$rF&!%}yL!&_'78x!w,Ax!#7B~!#7B;!$rFK!&_'78y!#7B@y!#h>~!#h>~!#h>:!%}y~!t3,!$rF~!$rF&!%}yL!&`f78!&`f@8z!{4~!{4=!#yCK!&`f78!&`f@8{!#h>~!#h>h!%}y~!t3,!%}yK!&Z&78|!w,A|!#h>~!#h>:!%}yL!&Z&78}!#h>@}!#h>~!#h>~!#h>[!#gh%!$OsV!%}y~!t3,m!#G^~!#G^&n!#8}~!#8}&o!~R~!~R+!%}yK!&_'78~!#G^@~!#G^~!#G^;!%}yJ9!&_'790!#;I?90!#G^~!#G^it!yQ~!yQ+!$zTJ9!&]H791!w,A1!#?P~!#?P;!%}yJ9!&]H792!#;I?92!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}yK9!&_'793!{4A3!{4~!{4=!$~[J9!&_'794!{4A4!#G^~!#G^h!%}y~!t3,!$|hJ9!&[e795!w,A5!#G^~!#G^:!%}yK9!&[e796!#G^?96!#G^~!#G^~!#G^,!#G0$!#f[W!%}y~!t3,6!#7B~!#7B%!%}y~!t3,!%$oJ9!&_'797!#7B@7!#7B~!#7B:!%}yK9!&_'798!#3;@8!#7B~!#7Bi<!yQ~!yQ+!#z~J9!&]H799!w,A9!#7B~!#7B;!#vwJ9!&]H79:!#7B@:!#7B~!#7B[!#6l%!#E{V!%}y~!t3,E!{4~!{4+!%}yJ9!&_'79;!{4A;!{4~!{4=!%}yJ9!&_'79<!{4A<!{4~!{4/=!#5_]J!yQ~!yQ+!%}yJ9!&Z&79=!w,A=!w,\=!yQ^!#{gJ9!&Z&79!&Z&-=!uJ5!&Z&%i2L2n!%J=$L!uPPK!yWP!$-b~!$-b~!'OxW!sTJ!08;MM1R!s1$Mg00Seg00TiS9?!4ZX-3g00V1!s8$TQ1Z!%Q{Zg00WD!%Q[[W!%Q[1S9@Q3:O!4#A+9@!%Q_P!-b4$Wf0O2f1O2!s4&1O2!%QK71XQ1]Q1YO2Q1]f1O3!t#$9i2N1H!s1$NO2O6!{g%g00WhQ9?f0O2Q17Q1=Q1S!v]$!4P#%ei2O1a!t]$Oo").
Qed.

(* ================================================================= *)
(** ** Image-range lemmas (names kept for relocation-compatibility) *)
(* ================================================================= *)

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrA.img_lo \/ AddrA.img_hi <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments, Tgt_checksum_fuzzer_dsl_asan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_000)) with AddrA.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_000)) with (addr! (AddrA.seg0_hi - AddrA.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_001)) with AddrA.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_001)) with (addr! (AddrA.seg1_hi - AddrA.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_002)) with AddrA.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_002)) with (addr! (AddrA.seg2_hi - AddrA.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_asan_segment_003)) with AddrA.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_asan_segment_003)) with (addr! (AddrA.seg3_hi - AddrA.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrA.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.img_lo + (addr! (AddrA.seg0_hi - AddrA.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg1_lo + (addr! (AddrA.seg1_hi - AddrA.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg2_lo + (addr! (AddrA.seg2_hi - AddrA.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrA.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrA.seg3_lo + (addr! (AddrA.seg3_hi - AddrA.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrA.img_lo \/ AddrA.img_hi <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

(** Shared data addresses / entries used by several walk families (names as
    in cjson's RMallocRep; the malloc layer (Plain/PMallocRep) re-uses
    these, it must not re-define them). *)
Definition RPAGE_SIZE : Z := (addr! (AddrA.d___libc + 0x30)).    (* __libc.page_size *)
Definition PREAD_STAGE : Z := AddrA.d_read_stage.   (* [comment removed for export] *)
Definition RAUXV_CELL : Z := (addr! (AddrA.d___libc + 0x8)).    (* __libc.auxv *)
Definition rmmap_entry : Z := AddrA.f_mmap.
Definition rmunmap_entry : Z := AddrA.f_munmap.
Definition rmprotect_entry : Z := AddrA.f_mprotect.

(** DSL-tier objects with NO flush counterpart (located from the code; = the P objects + 0x2340, law dpu: .data/.bss section-rigid;                 sec 1). *)
Definition PAEF_BLOCK : Z := AddrA.d_tramp_armed.    (* +0           (byte), +4            (u32), +8       (u32), +16             (u64);                       / _extend         / _deny         / _count         *)
Definition PAEF_EXT : Z := AddrA.d_tramp_ext.                         
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrA.d_dsl_alloc_armed.  (* dsl.c statics block, 88 bytes (su m0002: +0 dsl_alloc_armed byte (target_alloc_init        ), +4 fa_ready byte, +8 sc_in, +16 sc_out, +24 sc_dict, +32 sc_win, +40 ihdr[48]) *)
Definition paef_arm_entry : Z := AddrA.f_tramp_alloc_arm.
Definition paef_extend_entry : Z := AddrA.f_tramp_alloc_extend.      (* calls memcpy         *)
Definition paef_deny_entry : Z := AddrA.f_tramp_alloc_deny.
Definition paef_count_entry : Z := AddrA.f_tramp_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrA.f_tramp_alloc_raw_malloc.  (* = `j malloc` (thunk         -> __libc_malloc_impl        ) *)
Definition paef_malloc_entry : Z := AddrA.f_tramp_malloc.      (*            (zcalloc         calls it) *)
Definition ptarget_alloc_init_entry : Z := AddrA.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrA.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrA.f_target_run.          (* the DSL VM; dsl_step out of line at         (su) *)

(** The UT-level names of the asan image (fit/F1u2 PlainU0/UImg.v re-exported these from PlainU0/PImg; here they are aliases in the same file so that
    Spec-level files mentioning both images can say [DU.DUImg.usegs] while every relocated DU/*.v file says [psegs]; [usegs] unfolds to [psegs]). *)
Definition usegs : list Segment := psegs.
Definition u_init_pc : N := p_init_pc.
Definition u_phdrs : PhdrInfo := p_phdrs.
Definition UREAD_STAGE : Z := PREAD_STAGE.
Lemma segments_reserved_asan :
  segments_reserved usegs =
  [(Z_to_bv 64 AddrA.img_lo, Z_to_bv 64 (addr! (AddrA.seg0_hi - AddrA.seg0_lo))); (Z_to_bv 64 AddrA.seg1_lo, Z_to_bv 64 (addr! (AddrA.seg1_hi - AddrA.seg1_lo))); (Z_to_bv 64 AddrA.seg2_lo, Z_to_bv 64 (addr! (AddrA.seg2_hi - AddrA.seg2_lo))); (Z_to_bv 64 AddrA.seg3_lo, Z_to_bv 64 (addr! (AddrA.seg3_hi - AddrA.seg3_lo)))].
Proof. exact segments_reserved_plain. Qed.
Lemma reserved_top_asan : reserved_top (segments_reserved usegs) = AddrA.img_hi.
Proof. exact reserved_top_plain. Qed.
