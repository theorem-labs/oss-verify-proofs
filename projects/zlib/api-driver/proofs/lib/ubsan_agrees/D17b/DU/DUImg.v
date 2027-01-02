(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Export Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DUImg () := KReplay.lz_vm "##DsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!sD19Datatypes6option00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!t/<4bool00C!sF<andbC56Stdlib6ZArith6BinInt1Z3leb!v`>Z02C!wI@;bv_unsigned!t3=add!w&G1K!vdC1C69OSSVerify4zlib:api_driver6images5UbsanA!s+$_s!v^%_000!sa]!tD^2!sa]3!v+D2I!zR72eq!x}?negbC!zJW<seg_writableK!zMA2!z/>tb!yiAD!yi-_in_range!u`83and00!t9<2!tu/!{A61!s`>t!trA:bv_modulus!sk<9leb_spec!}r=7reflect!#4t-!vn8!ty=9lt!t4&K!x{;1!#4i73notI!v=?!tb>list01I4!tb&9micromega:ZM!s1';!tw%Proof!#4m>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F3!uuF3!wH<8B!sJ&C!z9@CZ!sT$Checker_sound!sXA=!sX0C!z,<4find!u9F7!w:I5!#5,75False00!#7LJ>Riscv!sE+<find!#9>&C:!#9u+6!}B$s!#9|23lib<ubsan_agrees4D17b2DU5DUImg5psegs!sne@p_!tg/_!{oG5C9!tEU3Lib3Mem7ro_addr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments.
Definition p_init_pc : N := Tgt_checksum_fuzzer_dsl_ubsan.M.init_pc.
Definition p_phdrs : PhdrInfo := Tgt_checksum_fuzzer_dsl_ubsan.M.phdrs.

(** Segment windows (Z literals). *)
(* unused in this slice, removed at assembly: p_ro_lo *) Definition p_ro_hi   : Z := AddrU.seg1_lo.
(* unused in this slice, removed at assembly: p_text_lo *) Definition p_text_hi : Z := AddrU.seg2_lo.
(* unused in this slice, removed at assembly: p_rw1_lo *) Definition p_rw1_hi  : Z := AddrU.seg3_lo.
(* unused in this slice, removed at assembly: p_rw2_lo *) Definition p_rw2_hi  : Z := AddrU.img_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size): the
    address space the kernel already used at execve (what brk/mmap placement
    must avoid). *)
(* unused in this slice, removed at assembly: plain_reserved *)
(* unused in this slice, removed at assembly: reservedZ_plain *)

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrU.img_lo, Z_to_bv 64 (addr! (AddrU.seg0_hi - AddrU.seg0_lo))); (Z_to_bv 64 AddrU.seg1_lo, Z_to_bv 64 (addr! (AddrU.seg1_hi - AddrU.seg1_lo)));
   (Z_to_bv 64 AddrU.seg2_lo, Z_to_bv 64 (addr! (AddrU.seg2_hi - AddrU.seg2_lo))); (Z_to_bv 64 AddrU.seg3_lo, Z_to_bv 64 (addr! (AddrU.seg3_hi - AddrU.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(** The top of the reservations ([Run.valid_brk]'s lower bound for the
    initial break). *)
Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrU.img_hi.
Proof. vm_compute. reflexivity. Qed.

(** Permission flags of the four segments, computed once. *)
(* unused in this slice, removed at assembly: p_seg_flags *)

(** [find_segment] on this image, by address window (size-1       ). *)
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrU.img_lo <=? z) && (z + 1 <=? AddrU.seg1_lo) then Some Tgt_checksum_fuzzer_dsl_ubsan_segment_000
    else if (AddrU.seg1_lo <=? z) && (z + 1 <=? AddrU.seg2_lo) then Some Tgt_checksum_fuzzer_dsl_ubsan_segment_001
    else if (AddrU.seg2_lo <=? z) && (z + 1 <=? AddrU.seg3_lo) then Some Tgt_checksum_fuzzer_dsl_ubsan_segment_002
    else if (AddrU.seg3_lo <=? z) && (z + 1 <=? AddrU.img_hi) then Some Tgt_checksum_fuzzer_dsl_ubsan_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(** Read-only addresses (for [mem_inv]/[ro_addr]): the r-- and r-x segments. *)
Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((AddrU.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrU.seg2_lo))%bool.
Proof.
  ltac2:(KReplay.run1z (kr_t_DUImg ()) [] "#4a4p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000Sg0011S10Q!s%1g001VS11O!s$-S12O1S13O1g002;g002YS14g003;S15!s=$4:S16Q14Q!s6'ZS17g0058S18g005US19Q!t=4!s%12!tD/!tN/:g0063S1;Q13f0O2S1<O2S1=Q!t&$6]S1>Q1<Q19Q!u0$2S1?Q!t=E0!uf%7:S1@Q!s%&0Q1!tR8!t`3AO2O2g007_S1BQ15g008AO2S1CQ!u~,Q17Q18Q1AQ1<O2!s1$!tfK!s%'@!s+'!tJ-D!tiAEO2O2Q!td'9!vH$F!td6E!tdW@Q!tMCG!tM0:7O2S1H!tM6G!v3]!tY+@!wtHO!tf$I!tf0;2O2S1Jg00;mS1K!th$n010!s#$20000!s401!s4?!{]-<OS1L!uc+Q16f0g00<ig00=Gf0!tX%Mg00>IS1Ni201xi213segn1011!tG$21012100!vG':Q!{^%!{>$OO2S1Pg00>iS1QQ1OQ!x^%O3i221opB0122g00?F!|9+Rg00@9S1Sg00@TS1Tg00A0S1U!wG$g00ANS1VQ1<g00AjQ13O1S1WO!v?$Xg00BSS1Y!tU$O!sU$C6S1ZQ1T!s9'Q1P!x6&!tx'!sa$[O2!v#$!sQ+!sA$3!wL%!vB0!y31f1!sr$>!sW&5O2S1\!~9/]Q1!|x$^O2Q!|};\!t`&]!v=&Q!{h;!sO-!zw&!zj:!sO-!y`&JQ!yNdMQ1N!xg8f1Q1QQ1\!xL+f1!ve04!we%_Q1YQ!v/+`!w3'!s7%Q1^O2S1a!vm06O2!vj,!s^&b!wn-!sN'7!sN6c!w~@g00CYS1d!zf%e!wa<!t,$9O2S1fO2S1g!tm'f!xR/h!w~Cf!wU&h!w~C!sO-!w~]S1i!x%LQ1d!x&$f!u9$S1j!x,-!v|'8!v|6k!x:$A!u$$S1l!wW'!s7%Q1gO2S1m!vc0:!xs%n!x,-!sA';!sA%o!wx@!tx$dO2S1p!wt4!}<2=O2S1q!wh/r!uU&s!wk>q!wB&r!wkC!sO-!wk_t!wkTq!u<&uO2S1v!wn+!ve'<!ve%w!wa$!uh'x!w3'!s7%Q1sO2S1y!vN0>!xO1!s^$z!|u6?!sN6{!w{?!wp4e!wD<!t/$!yq$|O2S1}!to'|!x5/~!waC|!wa&~!waQS2!s741!wdT|!v0%22O2S23!|T4@!v[524!wq$E!u-$S25!w6'!s7%Q1}O2S26!v@0B!xR$27!wd-!sA'C!sA%8!wWPp!wW4!|Z2!tv$9!wK-2:!wK$S2;!wN=29!wN%2:!wNS<!s73=!wNS29!v{&>O2S2?!wN+!vE'D!vE%@Q1YQ!uB+A!vk&!s7&Q2;O2S2B!v$0F!x/1!s^$C!|46G!sN6D!w[ae!{W<!t@$IO2S2!uj$F!u$&2E!tQ/!wIAS2G!w;3H!s73I!wLTE!wL&JO2S2K!{t4H!vC6L!{t$GQ!uA%M!vv'!s7%Q2FO2S2N!uo0J!x:%O!wL-!sA'K!sA%P!w?ap!w?4!|,2MO2S2Q!|,/R!w6$S2S!w9@T!w$3U!s73V!w9TQ!w9&WO2S2X!w9+!v0'L!v0%Y!{_$!tt'Z!{_'!s7%Q2SO2S2[!uZ0N!wr1!s^$\!{_6O!sN6]!wFre!vr>^!s73_!s73`!s71!#7{E!uO$QO2S2a!v|&bO2S2c!{74P!us6dg00D9Q!sa+e!vP$V!s7'Q!sr%f!t7,RO!#8h&g!v~'V!sA&S!sA+h!vqrp!vq>i!s73j!s73k!vqIS2lQ1e!vT%!uI'T!uI+mg00D\S2!#DK$dO2S2!#D;&2lQ1pO3ei232l7pB0123f0O1g00E6S2pQ2mO1S2qp-0g00EOS2rg00EmS2sg00FMS2t!sS$G9S2uQ!s3'YQ2rf!}e$vg00H7S2wQ2r!sB$HUS2xg00I9S2y!s;'IdS2zg00JCS2{Q2{g00JcS2|g00KCS2}Q!sQ&Q2zQ!sG$Q!sB%gS2~Q!t`$LRS30Q2r!#Gf$31g00M5S32g00M\!s>$1O2S33O4g00N?S34O7S35Q1KQ2{O1Q2x!t27Q!tI9Q!tD'N_Q2rQ33Q!tJ&!z_'O3S36Q32Q31O4Q!t:%7!t:'g00OB!s}7f3O6S38O8S39O8g00Of!sM,|O2S3:g00PHf0f2Q!x0'g00Q:f0f2O2Q1dO3dg00Qf!t\$Uf1O3O4S3;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x}$7i284__p!s4%8p-!ua%TQ1Af0O2S3<!}_%f1!#7M,3=!wO&>f3pB1000S3?!s/%pB1127!s+$8f0!|{'dQ1NO3S3@!z{&VO2S3AfIfMO4i297__arith!tn$9S3B!z}-!#3S$NO2S3C!{0$:1n!tz$:f0O1i2;1bi2<1ri2=1ln10212;12<01021112=1112:!t#$;!s+$<i2>2l6!si$>f0O1Q2pQ2dO1S3DQ2eQ2fQ!#3F'!#34r3C!#34<3E!s73F!s73G!#34I3H!#34&2m!y`+Q3H!~j%!up/qQ!w2+3HQ!w#&?2n0!sK$?f0O1!vqG!wV,n11!wGF@2l5!sZ$@!wG+YO1S3IQ2ZQ2[Q!#;g'!#;Hs7Q1Nf!{%$J!wQ>K!s73L!s73M!#;RI!#;2%2d!yq~!yq$!uP$!#8L$3N!uQ>O!s73P!s73Q!y|KR!y|8R!y|AR!y|%!yvV!yB%!}[~!}[&!vh&NO2S3S!vh>T!s73U!s73V!vhKW!vh8W!vh-@!vh5W!}f'A2n!#7d$A!vnP?!}fK!~</!#6]FB2l4!sZ$B!~<+LO1S3XQ2MQ2NQ!#K8'!#J~a3CQ1HQ!#J'33Y!s73Z!s71!}c=!#Im$2Y!#45q!tw&!#H023[!s73\!#3\~!#3\E!tw&!#F623]!s73^!{@K_!{@8_!#3&@_!#3&~!#3&V!v6%!#=84!#M$1S3a!v6Kb!v68b!~PAb!v6-!~J~!}n&!#<|s!vd&!#<K3c!s73d!{m~!{mM!#;q4e!s73f!x]Kg!x]8g!x]Ag!x]\B!{m~Q!#;?4h!s73i!v6Kj!v68j!v6-B!v65j!#;?&C2n2!sK$C!v<PA!{sP!#G'W!#;mFD2l3!sZ$D!#;m'@O1S3kQ2AQ2BQ!#dM'!#d-a3JQ1HQ!#c,33l!s73m!s71!},=!#bo$2L!#=frN!#=f8n!s73o!twK!#=fzN!#=f8p!s73q!#4w~!#4wFN!#=f8r!s73s!}gKt!}g8t!#=f@t!#=f~!#=fWN!#=f8u!s73v!v6Kw!v68w!#8/@w!#=f~!#=f~!#=f%N!#=f8x!s73y!{m~!{mM!#=f4z!s73{!x]K|!x]8|!x]A|!#=f~!#=fWN!#=f8}!s73~!v6J40!v6740!#=f?40!v6-!#=`~!#=`P!#=+$!#QktS!#;'74!$-_242!s71!#;'~!#;'8S!#;'743!s734!~<~!~<HS!#;'745!s736!{+K7!{+87!~<@47!~<~!~<YS!#;'748!s739!v6K:!v68:!~<A:!~<~!~</D!#;'yS!#;'74;!s73<!{m~!{mM!#;'34=!s73>!x]K?!x]8?!x]A?!x]\D!{m~!#;'44@!s73A!v6KB!v68B!v6-D!v65B!#Qk&E2n!#O]$E!v<PC!{sP!#D|W!#RAtF2l!#TO$Ff!#RA&4O1S4CQ25Q26Q!$<8'!$;~P3CQ1FQ!$:L34D!s71!}9=!$:6$2@!#Sp`!tU&!$7U24E!tUK!#SNh!tU&!$4q24F!tUK!#?#h!tU&!$2T24G!#5n~!#5n4!tU&!$0824H!~<KI!~<8I!#R@?4I!#R@~!#R@E!ul%!#~p34J!ulKK!ul8K!#A%@K!#Qv~!#Qvs!vB&!#}a24L!z_~!z_<!#|e34!$#8IS4N!wq8N!wqAN!#Et~!#EtE!ul&!#{i24O!ulKP!ul8P!#?s@P!#Ph~!#Ph~!#PhE!vp&!#{324Q!#8E~!#8E:!#zi34R!|d~!|d=!#zG24S!yvKT!yv8T!|dAT!|d~!|dN!#y}24U!ulKV!ul8V!|dAV!#O8~!#O8s!vB&!#y[24W!z_~!z_=!#y924X!wqKY!wq8Y!wqAY!#NL~!#NLE!ul&!#xo24Z!ulK[!ul8[!#N&@[!ul-!#M|~!#M|~!#MH$!#x[b!wF&!#x924\!#8sJ!#Kin!#wo34]!#:J~!#:J;!#wM24^!~i~!~i=!#w'24_!{{K`!{{8`!#:J@`!#:J~!#:JL!#va24!$5IJ4!$5I74b!#5W@b!#:J~!#:Jz!#v?24c!z_~!z_=!#uu24!$6VIS4e!wq8e!wqAe!#:J~!#:JL!#uS24!$7KJ4!$7K74g!#:J@g!#:J~!#:J[!#9t%!#Kig!#u14h!#8E~!#8E:!#tg4i!|d~!|d<!#tE4j!yvKk!yv8k!|dAk!|d~!|dM!#s{4l!ulKm!ul8m!|dAm!|d~!|d/F!#8Em!#sY4n!z_~!z_=!#s73o!wqKp!wq8p!wqAp!wq\F!z_o!#rm3!$<jIS4r!ul8r!ul-F!ul5r!#rm&G2n!$X;$G!urPE!zeP!#A0W!#LEw!#sCMH2l!$],$H!v]%pQ1wO1S4sQ1xQ1yQ!%5;+!%4tO3JQ1FQ!%3934!%7wJ!%2{%24!#traNQ!#tr7u!tUK!#tri!tU%!#tr3v!tUK!#P/i!tU%!#tr3w!tUK!#>hi!tU%!#tr3x!#7/~!#7/5!tU%!#tr3!$A>IS4z!#4A7z!#tr5!$wV%2sQ2tO1Q!$};%Q2vQ!$}&%!${AV!${6&EO2S4{Q32Q33!${/&4|!$|C'39O8Q3:Q3!~Q%4!s+$5!s+$!$v]$!%#W$!$yJ-Ef0O2S4}Q!$x}93@Q3AfAfMO!st%9S4~!uu,!#wJ~!#wJE!xD$!#wJ350!xDJ51!xD751!#UM6!ul+51!#wJ~!#wJt!vB%!#wJ252!}7~!}7<!#wJ353!wqK4!wq84!wqA4!#Z@~!#Z@F!ul%!#wJ255!ulK6!ul86!#Kg6!ul,6!#wJ~!#wJ~!#wJF!vp%!#wJ257!#:u~!#:u:!#wJ358!|d~!|d=!#wJ25!$DnJ5!$Dn75:!|dA:!|d~!|dN!#wJ25;!ulK<!ul8<!|dA<!#c~~!#c~t!vB%!#wJ25=!z_~!z_=!#wJ25!$FpJ5!$Fp75?!wqA!$Fp~!$FpF!ul&!#wJ25@!ulKA!ul8A!#UM6!ul,A!#wJ~!#wJ~!#wJt!wF%!#wJ25B!#8sJ!#NAn!#wJ35C!#:J~!#:J;!#wJ25D!~i~!~i=!#wJ25E!{{KF!{{8F!#:J5!#NA~1GO2S5G!#NA05H!#NA^Gf0O2S5I!#NA@9!#NA,5J!uu,!#<z~!#<zK!#yz25K!xDKL!xD8L!#8/6!ul,L!#<z~!#<zz!#yz25M!}7~!}7=!#yz25N!wqKO!wq8O!wq6!}7[g00RES5P!}SV3g00RiQ4{!}J+QO6S5R!}O\Vf0!#Yf$5Sg00SPS5T!%Rw%5U!}`A1!}`,!vC,!#?x~!#?xK!#|x25!%FNJ5!%FN75W!#?x5!#6{[!xeX!%ZS$!wx%IO2!xk&O6S5X!#79^>f0!%Xk,5Y!%g3$!xp,Z!xpA5!xp5W!$#|~!$#|~!$#|F!yt$!$#|35[!#@w~!#@w:!$#|35\!#6f~!#6f:!$#|35]!|zK^!|z8^!#;Y@^!#3h~!#3hK!$#|35!$<1J5!$<175`!#Lb6!ul,`!$#|~!$#|t!vB%!$#|25a!z_~!z_=!$#|25b!wqKc!wq8c!#8[~!#8[L5G!#>@'dO6S5e!#8V]5Y!&%5$!#8G+f!#8G@=!#Hs-g!v8,!$&o~!$&oE!x_%!$&o25h!x_Ki!x_8i!$&o6!ul,i!ul-!$&i~!$&i~!$&iP!$&5$!$vJcSQ!$$V65j!#<<J!$$Vi!tU%!$$V25k!tUK!#Y;i!tU%!$$V25l!tUK!#?Bi!tU%!$$V25m!#7a~!#7a5!tU%!$$V25!$:6IS5o!~$8o!#l_@o!#Vc~!#VcF!ul$!#}~4p!ulKq!ul8q!#gl@q!#Vc~!#Vct!vB%!#}~3r!z_~!z_<!#}~4!%QEJ5!%QE75t!wqAt!#F{~!#F{F!ul%!#}~3u!ulKv!ul8v!#l_@v!#Pa~!#Pa~!#PaF!vp%!#}~3w!#8E~!#8E:!#}~4x!|d~!|d=!#}~3!$9uJ5!$9u75z!|dAz!|d~!|dN!#}~3!%U&J5!%U&75|!|dA|!#Pa~!#Pat!vB%!#}~3}!z_~!z_=!#}~3!%VeJ6!%Ve760!wq@60!#Mn~!#MnF!ul%!#}~261!ulK2!ul82!#Mn6!ul,2!#Mn~!#Mn~!#Mn,!#M@$!#}~c!wF%!#}~263!#8sJ!#Kin!#}~364!#:J~!#:J;!#}~265!~i~!~i=!#}~26!%ZJJ6!%ZJ767!#d,?67!#:J~!#:JL!#{N26!$=gIS69!ul89!#d,?69!#:J~!#:Jz!#{N26:!z_~!z_=!#{N26!$>=J6!$>=76<!#d,~!#d,L!#{G+6=O6S6>!#d,aE!#d,,!#d&@E!#d&,6?!v5,!#=:~!#=:K!#{@26!$<:J6!$<:76A!#=:6!ul,A!#=:~!#=:[!#<d%!#NYg!#x<36B!#;5~!#;5:!#x<36C!#3T~!#3T:!#x<36!$;dIS6E!yv8E!#8G@E!|d~!|dM!#x<36F!ulKG!ul8G!#mh7!ul+G!|d~!|d/H!#;5m!#x<36H!z_~!z_=!#x<26I!wqKJ!wq8J!#5W@J!wq\H!z_o!#uI26!$?>J6!$?>76!$?>-H!ul5!$?>%i2I2n!&]e$I!urPG!zeP!#CxW!#O5w!$yh{J2l!&bW$J!w3%pQ1kO1S6MQ1lQ1mQ!'4m+o!y4>3C!y4$!'2?K!'2%%w!$zuO!t3%!'-fK!$zSX!t3&!''KJ!#xYX!t3&!'$2J!#SLX!t3&!&}+J!#>sX!t3&`!#6p~!t3'!&w_J6!%fl76!%fl-!$xYc!$wy,!sH:6=!#J6+8O8S6O!#J;HS6P!td&4}Q1TQ3=!$Fc$6Q!&rV'6R!#JC4S6S!$xZ,E!#JF+T!uv,!#9#+!$xZ~!$xZ%!w{%!&pNK6U!w{8U!w{-!#{~'!uJ,U!uJ-!$x8~!$x8W!ux&M!|&~!|&'!&mWK6!%cD76V!w,AV!w,\B!yQ^!$LiJ6!$Li76W!#]f6!uJ,W!#]f[!$w&~!$w&W!vN&Z!#88~!#88%!&jM~!t3,!&iaJ6X!xh8X!{4AX!{4~!{4=!%ZRJ6!%i'76Y!{4AY!{4~!{4/D!#5_]d!yQ~!yQ+!%VxJ6Z!w,8Z!w,AZ!#i{~!#i{4!uJ&!&fYJ6!%lh76!%lh7!uJ,!%lh~!%lh~!%lhc!v|&m!#HT~!#HT%!&dm~!t3,q!|o~!|o+!$8vJ6\!zK8\!#7B5!#l3\!$r4+!#H,L]!t=&5IQ!#Go8^!$r0,!#Go,_!u9,!#96~!#96:!&dEJ6!$ZE76`!#5/7!uJ+`!#96~!#96iy!{E~!{E+!$4iJ6a!w,8a!w,6!{E]R!{ET!{B'U!{B8!$og,E!$iu16a!#:y~!#:y;!$4,K!%tx76b!#:y5!w5]X!w5\Z!w5A5!w55b!#<d~!#<d[!$DIW!x9%!&dk~!t3,4!~b~!~b'!&c;K6!$e=76c!#6i@c!|w~!|w<!&bOK6d!uJ8d!#Dr7!uJ+d!{4~!{4/F!#95\!&ac~!t3,!%A,J6!%~,76e!#4~oe!#4~[f!#4~@=!#AN-f!u3,!xs[F!{?^!&ayJ6!&#Q76!&#Q-!#vd+!uJ+!&#Q-!$jA~!$jA~!$jA~!$jA%!wR&!&aC~!t3+E!#Nn~!#Nn%!&`W~!t3,G!#4@~!#4@&!&_kJ6h!|-,!#NOf!sH;d!#o}/!#4EPI!#ow&GO2!#ot&!#4U7!v4&NQ1dO3S6i!#O3$=!#4c+j!~?'h!#ab6!'k]%NO2S6k!sP,!#O]~!#O]9!&b+K6l!#55,!uU,l!#?r7!uJ+l!#O]~!#O]h!&ab~!t3,!&a@J6m!|4gQ!|4C!%rP-!|4TS!%rU%1!|3B!{}%1fA!{},n!y/'m!yNAm!#FB~!#FB;!&c?J6!$vB-!uJ,o!#FB7!uJ+o!#NP~!#NP~!#NP;Q!#:c~!#:c&R!}U~!}U+!&b1J6p!xh8p!{4Ap!{4~!{4=!&agJ6q!uJ8q!{4Aq!#NP~!#NPiW!yQ~!yQ+!&`{J6r!w,8r!w,Ar!#Lb~!#Lb;!&`YJ6s!uJ8s!#Lb7!uJ+s!#Lb~!#Lb~!#Lb,!$i5W!v|&\!#K#~!#K#&]!#7B~!#7B&^!|o~!|o+!%IvJ6t!#Ex7t!#7B@t!#7B~!#7B;!$'3Ku!uJ8u!#3;@u!#7B~!#7Bic!yQ~!yQ+!&]sJ6v!#HDf!$f084|O6!$BjC>!#H]\4}!$et+6Q!s2+!#HhEAfEO4S6w!t%$9S6x!yV'v!yuAv!#:2~!#:2;!$0GKy!|A/!uJ+y!#:2@y!#:2~!#:2[!$f,W!vN&h!#8O~!#8O&i!}|~!}|+!&_3J6z!#SB~!#SB'!%wQ-!#SBYG!#SBK9!#SB+!$Vy&6z!}UAz!}U~!}U=!&a2J6!%6Q-!uJ,|!}UA|!}U~!}U/H!#:p]n!{r~!{r+!&`FJ6}!#5\7}!w,A}!w,\H!yQ^!&_|J6~!uJ8~!uJ-H!uJ5~!uJ-!$eb~!$eb~!$eb~!$e-$!&_hQ!x$&!&_F~!t3+!&^|~!t3+!&^Z~!t3+w!#=%~!#=%&x!#45~!#45&!%JUJ7!%Bt-6PQ6SQ!#EF'71!t6&70!#p26!}x+70!#p#~!#p#:!&ZaK7!%Ba-!uJ,2!#Q,?72!#p#~!#p#h!&Z?~!t3,!&YuJ73!w,83!w,A3!#U4~!#U4:!&YSK74!uJ84!#Cf?74!#m^~!#m^~!#m^:!&Y1~!t3,8!{4~!{4+!$:dJ75!xh85!{4A5!{4~!{4=!%@dJ76!uJ86!{4A6!#]B~!#]Bh!&WY~!t3,!$=0J77!w,87!w,A7!#O{~!#O{:!&VmK78!uJ88!#Kt?78!#m^~!#m^~!#m^h!&VK~!t3,C!#7B~!#7B&D!|o~!|o+!&U=J7!%SO-6]Q6^!#Z-'!$_V-7:!zF'9!#7\@9!#7\~!#7\;!%:EJ7;!}1/!uJ+;!#3U@;!#7\~!#7\i!%$f~!%$f&!&QqK7<!#mx|35!#mxD!sa;7O6S7=!#cW\3<!%U2,>!#n<NI!%UC,7>!yo'<!z6A<!#:e~!#:e;!%'oJ7!&mB-!uJ,?!#:e@?!#n9~!#n9~!#n9:!&N4~!t3,!%'o~!%'o&!&MHK7@!#6D7@!{4A@!{4~!{4=!$&-J7A!uJ8A!{4AA!#kp~!#kph!&L\~!t3,!&L:J7B!#3;7B!w,AB!#kp~!#kp:!&H}K7C!uJ8C!#kp?7C!#kp~!#kp~!#kp[!#kB%!$]bV!&H[~!t3,k!#K%~!#K%&l!#8}~!#8}&m!~R~!~R+!&G'J7D!#K%-!$7=&7D!#Jg@D!#Jg~!#Jg;!&FaJ7E!uJ8E!#;I@E!#Jg~!#Jgir!yQ~!yQ+!%3}J7!'#k-!$GY'7F!w,AF!#?P~!#?P;!&ESJ7G!uJ8G!#;I@G!#G^~!#G^~!#G^;!#xn~!#xn&5!#xn~!#xn&!&DEK7H!xh8H!{4AH!{4~!{4=!%68J7I!uJ8I!{4AI!#G^~!#G^i}!yQ~!yQ+!%60J7J!w,8J!w,AJ!#G^~!#G^:!&BmK7K!uJ8K!#G^@K!#G^~!#G^~!#G^,!#G0$!#i~W!&BK~!t3,4!#7B~!#7B%!&A_~!t3,!%8LJ7L!#CW7L!#7B@L!#7B~!#7B:!&@sK7M!uJ8M!#3;@M!#7B~!#7Bh!&@Q~!t3,!#~IKN!#UV7N!w,AN!#7B~!#7B;!#zBKO!uJ8O!#7B@O!#7B~!#7B[!#6l%!#E{V!&<S~!t3,C!{4~!{4+!&;gJ7!+a^-!$Q%'7P!{4AP!{4~!{4=!&;EJ7Q!uJ8Q!{4AQ!{4~!{4/J!#5_]H!yQ~!yQ+!&:YJ7R!#3;7R!w,AR!w,\J!yQ^!#~pKS!uJ8S!uJ-J!uJ5S!uJ%i2K2n!#y?$K!uPPI!yWP!#=<W!#FWw!$T%~:!sTP=!w[%pQ1_O1Q1`Q1aQ!-MR+!-M3>3JQ1CQ!-JbONQ!-JW+k!&;qPNQ!&;qO!t;%uO2S7T!t>%!&;|Q!t>$!-CdONQ22O2S7U!{l%!$W<Q!t>%=!t>Q>O2S7V!t>%!#l8Q!t>%I!t>QJO2S7W!t>%!#MFQ!t>%V!t>QWO2S7!#>pX!t>%!-7oNN!-6f$7Y!#8PW!t>%!&<[J7ZQ3J!#6+&!+C2'7ZQ3N!#6+&!,+&47ZQ3S!sE'!&:&~!&:&&!uJ$!&:&K7[!uJ8[!uJ-!+ac47[!uJ-!#5lW!#8JI!$ZS%I!y\V!&:&K!yQ_!&:&K7\!w,8\!w,A\!w,\B!yQ^!$59K]!uJ8]!uJ-B!uJ5]!uJ-!$^+~!&:&~!&:&&!vN%!&:&J!#5j^!&:&K!{4`!&:&J7^!xh8^!{4A^!{4~!{4=!%5uJ7_!uJ8_!{4A_!{4~!{4/D!#5_]d!yQ~!yQ+!%0aJ7`!w,8`!w,A`!w,\D!yQ^!&:&J7a!uJ8a!uJ-D!uJ5a!uJ-!$%e~!#K|~!#ff%k!#FDU!&:&K!#F9^!&:&K!#7B_q!|o~!|o+!$,'Kb!zK8b!#7B@b!#7B~!#7B;!&86J7c!uJ8c!#3;@c!#7B~!#7Biy!yQ~!yQ+!$$|Kd!w,8d!w,Ad!#7B~!#7B;!$#AKe!uJ8e!#7B@e!#7B~!#7B[!#6l%!#E{V!&4`K!#5_^!&4`K!{4_!&4`K7f!xh8f!{4Af!{4~!{4<!&4`K7g!uJ8g!{4Ag!{4~!{4/F!#5_\!&4`K!yQ`!$vVKh!w,8h!w,Ah!w,\F!yQ^!&2rJ7i!uJ8i!uJ-F!uJ5i!uJ-!$vV~!$vV~!&2r~!&2r&!wR%!&2rJ!#f|^!&2rK!#G^^!&2rK!#8}_G!~R~!~R+!&2rJ7j!|--!#uB+j!#G^6!sE0!#G^~!#G^8!&07K7k!uJ8k!#;I6!sE0!#G^~!#G^f!&07K!yQ`!&07J7l!w,8l!w,Al!#?P~!#?P;!&,nJ7m!uJ8m!#;I6!sE0!#G^~!#G^~!#G^9Q!#5_~!#5_&R!{4~!{4+!&,nJ7n!xh8n!{4An!{4~!{4=!&,nJ7o!uJ8o!{4Ao!#G^~!#G^iW!yQ~!yQ+!&,nJ7p!w,8p!w,Ap!#G^~!#G^;!&,nJ7q!uJ8q!#G^6!sE0!#G^~!#G^~!#G^'!%?6X!v|%\!#E{~!#E{&]!#7B~!#7B&^!|o~!|o+!%&fKr!zK8r!#7B@r!#7B~!#7B;!#vwKs!uJ8s!#3;@s!#7B~!#7Bic!yQ~!yQ+!&,nJ7t!w,8t!w,At!#7B~!#7B;!#yCKu!uJ8u!#7B@u!#7B~!#7B[!$s3X!vN%h!#5_~!#5_&i!{4~!{4+!&&~J7v!xh8v!{4Av!{4~!{4=!&$]J7w!uJ8w!{4Aw!{4~!{4/H!#5_]n!yQ~!yQ+!&$]J7x!w,8x!w,Ax!w,\H!yQ^!&$]J7y!uJ8y!uJ-!$VZ5y!uJ-!&$]~!&$]~!&$]~!&$]X!x$%!$QjJ!$PG^!&$]K!#h>_!&$]J!#IA_w!#:`~!#:`&x!#45~!#45&!%-mKz!}i8z!#h>@z!#h>~!#h>:!&$NL{!uJ8{!#Ke@{!#h>~!#h>h!&$NK!yQ_!&$NL|!w,8|!w,A|!#Ol~!#Ol:!&$NL}!uJ8}!#CW@}!#h>~!#h>~!#h>:!&$NK!#5_^!&$NK!{4`!$-RK~!xh8~!{4A~!{4~!{4=!%%'J80!uJ780!{4@80!#Wz~!#Wzh!&$NK!yQ`!$0vJ81!w,81!w,A1!#Ol~!#Ol:!&$NK82!uJ82!#Ke?82!#h>~!#h>~!#h>h!&$NK!#E{^!&$NK!#7B_D!|o~!|o+!&$NJ83!zK83!#7B?83!#7B~!#7B;!%$BJ84!uJ84!#3;@4!#7B~!#7Bi!$np~!$np&!&$4K85!w,85!w,A5!#7B~!#7B;!$npJ86!uJ86!#7B@6!#h>~!#h>~!#h>:!%}'K!#5__!$np~!$np&!%}'K87!xh87!{4A7!{4~!{4=!#yCJ88!uJ88!{4A8!#h>~!#h>h!%}'K!yQ`!%}'J89!w,89!w,A9!#h>~!#h>:!%}'K8:!uJ8:!#h>?8:!#h>~!#h>~!#h>[!%}'X!wR%!%}'J!#f[^!%}'K!#G^_l!#8}~!#8}&m!~R~!~R+!%}'J8;!|-8;!#G^@;!#G^~!#G^;!%}'J8<!uJ8<!#;I@<!#G^~!#G^ir!yQ~!yQ+!$v~J8=!w,8=!w,A=!#?P~!#?P;!%}'J8>!uJ8>!#;I@>!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}'K8?!xh8?!{4A?!{4~!{4=!${,J8@!uJ8@!{4A@!#G^~!#G^i}!yQ~!yQ+!$|hJ8A!w,8A!w,AA!#G^~!#G^:!%}'K8B!uJ8B!#G^@B!#G^~!#G^~!#G^,!%}'X!v|%3!#E{~!#E{%!%}'K!#7B^!%}'K!|o_!%}'K8C!zK8C!#7B@C!#7B~!#7B:!%}'K8D!uJ8D!#3;@D!#7B~!#7Bh!%}'K!yQ`!#z~KE!w,8E!w,AE!#7B~!#7B;!#vwKF!uJ8F!#7B@F!#7B~!#7B[!%}'X!vN%B!#5_~!#5_&C!{4~!{4+!%}'J8G!xh8G!{4AG!{4~!{4=!%}'J8H!uJ8H!{4AH!{4~!{4/J!#5_]H!yQ~!yQ+!%}'J8I!w,8I!w,AI!w,\J!yQ^!#{gKJ!uJ8J!uJ-!%}'48J!uJ-!%|}~!%|}~!%|}~!%|}P!%|O$!,8$RSQ!%{5N!%{&Y!t3$!%{&K!$QVY!t3%!%zwJ!#iyY!t3%!%zlJ!#J|Y!t3%V!#<C~!t3'`!#5p~!t3'!%zKJ8K!#3L-!+uX&8K!#3L,!+~n48K!#3L,!$QV~!$QV&!uJ$!%zKK8L!uJ8L!uJ-B!uJ5L!uJ-!$QV~!$QVX!ux%M!yQ~!yQ'!%zKK8M!w,8M!w,AM!w,\D!yQ^!$2YKN!uJ8N!#Ss7!sE/!#SsY!$QV~!$QVX!vN%Z!#5_~!#5_%!%zK~!t3,!%zKJ8O!xh8O!{4AO!{4~!{4=!%&RJ8P!uJ8P!{4AP!{4~!{4/F!#5_]d!yQ~!yQ+!%$-J8Q!w,8Q!w,AQ!#`0~!#`05!uJ%!%zKJ8R!uJ8R!#Ss7!sE/!#`0~!#`0'!$QV~!$QVX!v|%m!#E{~!#E{%!%zK~!t3,q!|o~!|o+!$&KKS!zK/!+va&8S!#7B7!sE/!#7B~!#7B9!%zKJ8T!uJ8T!#3;7!sE/!#7B~!#7Bgy!yQ~!yQ+!#~DKU!w,,!'Rd[!'Qe,!'RKP!/0&F:O2!/0#/!'S`,!'RzS!-%6%A!-%6-1TQ1:f1!s9-!'S1?!+zm$MfQ!'S1'8V!z<'U!z[7!sE0!#:p~!#:p9!$$7KW!}#-!u',W!#:p6!sE0!#:p~!#:pY!$4LX!vN$!%}y~!t3,4!~b~!~b'!%}yK8X!#6i7X!#6i@X!{4~!{4<!%}yK8Y!uJ8Y!#B~7!sE/!{4~!{4,H!#95\!%}y~!t3,!$t%KZ!#3;7Z!#3;@Z!w,\H!yQ^!%}yJ8[!uJ8!&Z&-H!uJ5!&Z&-!$U+~!$U+~!$U+~!$U+&!wR%!%}y~!t3+E!#K4~!#K4%!%}y~!t3,G!~R~!~R+!%}yJ8!&_'-!#v8+\!#K47!sE/!#K4~!#K48!%}yK8]!uJ8]!#;I7!sE/!#K4~!#K4f!%}y~!t3,!%}yJ8^!w,8^!w,A^!#?P~!#?P;!%}yJ8_!uJ8_!#?P7!sE/!#G^~!#G^~!#G^9Q!#5_~!#5_&R!{4~!{4+!%}yJ8`!xh8`!{4A`!{4~!{4=!%}yJ8a!uJ8a!{4Aa!#G^~!#G^iW!yQ~!yQ+!%}yJ8b!w,8b!w,Ab!#G^~!#G^;!%}yJ8c!uJ8c!#G^6!sE0!#G^~!#G^~!#G^'!$U+X!v|%\!#E{~!#E{&]!#7B~!#7B&^!|o~!|o+!%'\Kd!zK8d!#7B@d!#7B~!#7B;!#zMKe!uJ8e!#3;@e!#7B~!#7Bic!yQ~!yQ+!%}yJ8f!w,8f!w,Af!#7B~!#7B;!#|qKg!uJ8g!#7B@g!#7B~!#7B[!$U+X!vN%h!#5_~!#5_&i!{4~!{4+!%}yJ8h!xh8h!{4Ah!{4~!{4=!%}yJ8i!uJ8i!{4Ai!{4~!{4/J!#5_]n!yQ~!yQ+!%}yJ8!&Z&78j!w,Aj!w,\J!yQ^!%}yJ8!&Z&78!&Z&-!$U+5!&Z&-!$U+~!$U+~!$U+~!$TV$!%}yR!x$%!%}y~!t3+!%}y~!t3+!%}y~!t3+w!#:`~!#:`&x!#45~!#45&!%/cK!&`f78!&`f@8l!#h>~!#h>:!%}yK8!&`f78!&`f@8m!#h>~!#h>h!%}y~!t3,!%}yJ8!&_'78n!w,An!#Ol~!#Ol:!%}yK8!&_'78o!#CW@o!#h>~!#h>~!#h>:!%}y~!t3,8!{4~!{4+!$-RK!&`f78!&`f@8p!{4~!{4=!%%yK!&`f78!&`f@8q!#Wz~!#Wzh!%}y~!t3,!$0vK!&]H78r!w,Ar!#Ol~!#Ol:!%}yL!&]H78s!#Ke@s!#h>~!#h>~!#h>h!%}y~!t3,C!#7B~!#7B&D!|o~!|o+!%}yK!&`f78!&`f@8t!#7B~!#7B;!%%8K!&`f78!&`f@8u!#7B~!#7Bi!$rF~!$rF&!%}yL!&_'78v!w,Av!#7B~!#7B;!$rFK!&_'78w!#7B@w!#h>~!#h>~!#h>:!%}y~!t3,!$rF~!$rF&!%}yL!&`f78!&`f@8x!{4~!{4=!#yCK!&`f78!&`f@8y!#h>~!#h>h!%}y~!t3,!%}yK!&Z&78z!w,Az!#h>~!#h>:!%}yL!&Z&78{!#h>@{!#h>~!#h>~!#h>[!#gh%!$OsV!%}y~!t3,k!#G^~!#G^&l!#8}~!#8}&m!~R~!~R+!%}yK!&_'78|!#G^@|!#G^~!#G^;!%}yK!&_'78}!#;I@}!#G^~!#G^ir!yQ~!yQ+!$zTK!&]H78~!w,A~!#?P~!#?P;!%}yJ9!&]H790!#;I?90!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}yK9!&_'791!{4@91!{4~!{4=!$~[J9!&_'792!{4A2!#G^~!#G^i}!yQ~!yQ+!$|hJ9!&[e793!w,A3!#G^~!#G^:!%}yK9!&[e794!#G^?94!#G^~!#G^~!#G^,!#G0$!#f[W!%}y~!t3,4!#7B~!#7B%!%}y~!t3,!%$oJ9!&_'795!#7B@5!#7B~!#7B:!%}yK9!&_'796!#3;@6!#7B~!#7Bh!%}y~!t3,!#z~J9!&]H797!w,A7!#7B~!#7B;!#vwJ9!&]H798!#7B@8!#7B~!#7B[!#6l%!#E{V!%}y~!t3,C!{4~!{4+!%}yJ9!&_'799!{4A9!{4~!{4=!%}yJ9!&_'79:!{4A:!{4~!{4/=!#5_]H!yQ~!yQ+!%}yJ9!&Z&79;!w,A;!w,\=!yQ^!#{gJ9!&Z&79!&Z&-=!uJ5!&Z&%i2L2n!%J=$L!uPPK!yWP!#=<W!#FWw!$PO~!08;{M1R!s1$Mg00Smg00U1S9=!4Z9-3g00V9!s8$RQ1X!%Q{Zg00WL!%Q[[U!%Q[1S9>Q38O!3~,'Q9>!%Q_P!-b4$Uf0O2f1O2!s4&1O2!%QK71VQ1[Q1WO2Q1[f1O3!t#$9i2N1H!s1$NO2O6!{g%g00X0Q9=f0O2Q17Q1=Q1Q!v]$!4P#%ei2O1a!t]$Oo").
Qed.

(* ================================================================= *)
(** ** Image-range lemmas (names kept for relocation-compatibility) *)
(* ================================================================= *)

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrU.img_lo \/ AddrU.img_hi <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments, Tgt_checksum_fuzzer_dsl_ubsan_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_000)) with AddrU.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_ubsan_segment_000)) with (addr! (AddrU.seg0_hi - AddrU.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_001)) with AddrU.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_ubsan_segment_001)) with (addr! (AddrU.seg1_hi - AddrU.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_002)) with AddrU.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_ubsan_segment_002)) with (addr! (AddrU.seg2_hi - AddrU.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with AddrU.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with (addr! (AddrU.seg3_hi - AddrU.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrU.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrU.img_lo + (addr! (AddrU.seg0_hi - AddrU.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrU.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrU.seg1_lo + (addr! (AddrU.seg1_hi - AddrU.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrU.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrU.seg2_lo + (addr! (AddrU.seg2_hi - AddrU.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrU.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrU.seg3_lo + (addr! (AddrU.seg3_hi - AddrU.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrU.img_lo \/ AddrU.img_hi <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrU.img_lo \/ AddrU.img_hi <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrU.img_lo \/ AddrU.img_hi <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrU.img_lo \/ AddrU.img_hi <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrU.img_lo \/ AddrU.img_hi <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

(** Shared data addresses / entries used by several walk families (names as
    in cjson's RMallocRep; the malloc layer (Plain/PMallocRep) re-uses
    these, it must not re-define them). *)
Definition RPAGE_SIZE : Z := (addr! (AddrU.d___libc + 0x30)).    (* __libc.page_size *)
Definition PREAD_STAGE : Z := AddrU.d_read_stage.   (* [comment removed for export] *)
Definition RAUXV_CELL : Z := (addr! (AddrU.d___libc + 0x8)).    (* __libc.auxv *)
Definition rmmap_entry : Z := AddrU.f_mmap.
Definition rmunmap_entry : Z := AddrU.f_munmap.
Definition rmprotect_entry : Z := AddrU.f_mprotect.

(** DSL-tier objects with NO flush counterpart (located from the code; = the P objects + 0x2340, law dpu: .data/.bss section-rigid;                 sec 1). *)
Definition PAEF_BLOCK : Z := AddrU.d_allocinj_armed.    (* +0           (byte), +4            (u32), +8       (u32), +16             (u64);                       / _extend         / _deny         / _count         *)
Definition PAEF_EXT : Z := AddrU.d_allocinj_ext.                         
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrU.d_dsl_alloc_armed.  (* dsl.c statics block, 88 bytes (su m0002: +0 dsl_alloc_armed byte (target_alloc_init        ), +4 fa_ready byte, +8 sc_in, +16 sc_out, +24 sc_dict, +32 sc_win, +40 ihdr[48]) *)
Definition paef_arm_entry : Z := AddrU.f_allocinj_alloc_arm.
Definition paef_extend_entry : Z := AddrU.f_allocinj_alloc_extend.      (* calls memcpy         *)
Definition paef_deny_entry : Z := AddrU.f_allocinj_alloc_deny.
Definition paef_count_entry : Z := AddrU.f_allocinj_alloc_count.
Definition paef_raw_malloc_entry : Z := AddrU.f_allocinj_alloc_raw_malloc.  (* = `j malloc` (thunk         -> __libc_malloc_impl        ) *)
Definition paef_malloc_entry : Z := AddrU.f_allocinj_malloc.      (*            (zcalloc         calls it) *)
Definition ptarget_alloc_init_entry : Z := AddrU.f_target_alloc_init.
Definition ptarget_alloc_count_entry : Z := AddrU.f_target_alloc_count.
Definition ptarget_run_entry : Z := AddrU.f_target_run.          (* the DSL VM; dsl_step out of line at         (su) *)

(** The UT-level names of the ubsan image (fit/F1u2 PlainU0/UImg.v re-exported these from PlainU0/PImg; here they are aliases in the same file so that
    Spec-level files mentioning both images can say [DU.DUImg.usegs] while every relocated DU/*.v file says [psegs]; [usegs] unfolds to [psegs]). *)
Definition usegs : list Segment := psegs.
Definition u_init_pc : N := p_init_pc.
Definition u_phdrs : PhdrInfo := p_phdrs.
Definition UREAD_STAGE : Z := PREAD_STAGE.
Lemma segments_reserved_ubsan :
  segments_reserved usegs =
  [(Z_to_bv 64 AddrU.img_lo, Z_to_bv 64 (addr! (AddrU.seg0_hi - AddrU.seg0_lo))); (Z_to_bv 64 AddrU.seg1_lo, Z_to_bv 64 (addr! (AddrU.seg1_hi - AddrU.seg1_lo))); (Z_to_bv 64 AddrU.seg2_lo, Z_to_bv 64 (addr! (AddrU.seg2_hi - AddrU.seg2_lo))); (Z_to_bv 64 AddrU.seg3_lo, Z_to_bv 64 (addr! (AddrU.seg3_hi - AddrU.seg3_lo)))].
Proof. exact segments_reserved_plain. Qed.
Lemma reserved_top_ubsan : reserved_top (segments_reserved usegs) = AddrU.img_hi.
Proof. exact reserved_top_plain. Qed.
