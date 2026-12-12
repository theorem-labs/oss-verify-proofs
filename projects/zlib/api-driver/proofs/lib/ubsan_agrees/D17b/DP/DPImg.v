(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Export Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DPImg () := KReplay.lz_vm "##DsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!sD19Datatypes6option00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!t/<4bool00C!sF<andbC56Stdlib6ZArith6BinInt1Z3leb!v`>Z02C!wI@;bv_unsigned!t3=add!w&G1K!vdC1C69OSSVerify4zlib:api_driver6images5PlainA!s+$_s!v^%_000!sa]!tD^2!sa]3!v+D2I!zR72eq!x}?negbC!zJW<seg_writableK!zMA2!z/>tb!yiAD!yi-_in_range!u`83and00!t9<2!tu/!{A61!s`>t!trA:bv_modulus!sk<9leb_spec!}r=7reflect!#4t-!vn8!ty=9lt!t4&K!x{;1!#4i73notI!v=?!tb>list01I4!tb&9micromega:ZM!s1';!tw%Proof!#4m>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F3!uuF3!wH<8B!sJ&C!z9@CZ!sT$Checker_sound!sXA=!sX0C!z,<4find!u9F7!w:I5!#5,75False00!#7LJ>Riscv!sE+<find!#9>&C:!#9u+6!}B$s!#9|23lib<ubsan_agrees4D17b2DP5DPImg5psegs!sne@p_!tg/_!{oG5C9!tEU3Lib3Mem7ro_addr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition psegs : list Segment := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
Definition p_init_pc : N := Src_zlib_checksum_fuzzer_dsl.M.init_pc.
Definition p_phdrs : PhdrInfo := Src_zlib_checksum_fuzzer_dsl.M.phdrs.

(** Segment windows (Z literals). *)
(* unused in this slice, removed at assembly: p_ro_lo *) Definition p_ro_hi   : Z := AddrP.seg1_lo.
(* unused in this slice, removed at assembly: p_text_lo *) Definition p_text_hi : Z := AddrP.seg2_lo.
(* unused in this slice, removed at assembly: p_rw1_lo *) Definition p_rw1_hi  : Z := AddrP.seg3_lo.
(* unused in this slice, removed at assembly: p_rw2_lo *) Definition p_rw2_hi  : Z := AddrP.img_hi.

(** [Run.segments_reserved] of the image, as Z pairs (base, size): the
    address space the kernel already used at execve (what brk/mmap placement
    must avoid). *)
(* unused in this slice, removed at assembly: plain_reserved *)
(* unused in this slice, removed at assembly: reservedZ_plain *)

Lemma segments_reserved_plain :
  segments_reserved psegs =
  [(Z_to_bv 64 AddrP.img_lo, Z_to_bv 64 (addr! (AddrP.seg0_hi - AddrP.seg0_lo))); (Z_to_bv 64 AddrP.seg1_lo, Z_to_bv 64 (addr! (AddrP.seg1_hi - AddrP.seg1_lo)));
   (Z_to_bv 64 AddrP.seg2_lo, Z_to_bv 64 (addr! (AddrP.seg2_hi - AddrP.seg2_lo))); (Z_to_bv 64 AddrP.seg3_lo, Z_to_bv 64 (addr! (AddrP.seg3_hi - AddrP.seg3_lo)))].
Proof. vm_compute. reflexivity. Qed.

(** The top of the reservations ([Run.valid_brk]'s lower bound for the
    initial break). *)
Lemma reserved_top_plain : reserved_top (segments_reserved psegs) = AddrP.img_hi.
Proof. vm_compute. reflexivity. Qed.

(** Permission flags of the four segments, computed once. *)
(* unused in this slice, removed at assembly: p_seg_flags *)

(** [find_segment] on this image, by address window (size-1       ). *)
Lemma p_find_segment_1 : forall z, 0 <= z ->
  find_segment psegs z 1 =
    if (AddrP.img_lo <=? z) && (z + 1 <=? AddrP.seg1_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_000
    else if (AddrP.seg1_lo <=? z) && (z + 1 <=? AddrP.seg2_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_001
    else if (AddrP.seg2_lo <=? z) && (z + 1 <=? AddrP.seg3_lo) then Some Src_zlib_checksum_fuzzer_dsl_segment_002
    else if (AddrP.seg3_lo <=? z) && (z + 1 <=? AddrP.img_hi) then Some Src_zlib_checksum_fuzzer_dsl_segment_003
    else None.
Proof. intros z Hz. reflexivity. Qed.

(** Read-only addresses (for [mem_inv]/[ro_addr]): the r-- and r-x segments. *)
Lemma p_ro_addr : forall a : word,
  ro_addr psegs a = ((AddrP.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrP.seg2_lo))%bool.
Proof.
  ltac2:(KReplay.run1z (kr_t_DPImg ()) [] "#4a2p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000Sg0011S10Q!s%1g001VS11O!s$-S12O1S13O1g002;g002YS14g003;S15!s=$4:S16Q14Q!s6'ZS17g0058S18g005US19Q!t=4!s%12!tD/!tN/:g0063S1;Q13f0O2S1<O2S1=Q!t&$6]S1>Q1<Q19Q!u0$2S1?Q!t=E!s%&g007:S1@Q1@!s7$!tR8!t`3AO2O2g007_S1BQ15g008AO2S1CQ!u~,Q17Q18Q1AQ1<O2!s1$!tfM@!s21!tF&DO1S1E!tlCFO2O2Q!tg'9!vK$G!tg6F!tgZ@Q!tREH!tR0:7O2S1I!tR6H!v;]!tX%D!tXA!t\%J!t\0;2O2S1Kg00;mS1L!t^$n010!s#$20000!s401!s4?!{[-<OS1M!uY+Q16f0g00<ig00=Gf0!tX%Ng00>IS1Oi201xi213segn1011!tG$21012100!v=':Q!{\%!{<$PO2S1Qg00>iS1RQ1PQ!xY%O3i221opB0122g00?F!|7+Sg00@9S1Tg00@TS1Ug00A0S1V!w=$g00ANS1WQ1<g00AjQ13O1S1XO!v?$Yg00BSS1Z!tU$P!sU$C6S1[Q1U!s9'Q1Q!x+&!tx'!sa$\O2!v#$!sQ+!sA$3!wL%!vB0!y%1f1!sr$>!sW&5O2S1]!~7/^Q1!|v$_O2Q!|{;]!t`&^!v=&Q!{c;!sO-!zm&!z`:!sO-!y`&KQ!yNdNQ1O!xg8f1Q1RQ1]!xL+f1!ve04!we%`Q1ZQ!v/+a!w3'!s7%Q1_O2S1b!vm06O2!vj,!s^&c!wn-!sN'7!sN6d!w~@g00CYS1e!zf%f!wa<!t,$9O2S1gO2S1h!tm'g!xR/i!w~Cg!wU&i!w~C!sO-!w~]S1j!x%LQ1e!x&$g!u9$S1k!x,-!v|'8!v|6l!x:$A!u$$S1m!wW'!s7%Q1hO2S1n!vc0:!xs%o!x,-!sA';!sA%p!wx@!tx$eO2S1q!wt4!}<2=O2S1r!wh/s!uU&t!wk>r!wB&s!wkC!sO-!wk_u!wkTr!u<&vO2S1w!wn+!ve'<!ve%x!wa$!uh'y!w3'!s7%Q1tO2S1z!vN0>!xO1!s^${!|u6?!sN6|!w{?!wp4f!wD<!t/$!yq$}O2S1~!to'}!x5-20!waC}!wa%20!waQS2!wd322!wdT}!v0%23O2S24!|T4@!v[525!wq$F!u-$S2!w6+!s7%Q1~O2S2!v@1B!xR$28!wd-!sA'C!sA%9!wWPq!wW4!|Z2EO2S2:!wK/;!wK$S2<!wN=2:!wN&;!wNS=!s73>!wNS2:!v{&?O2S2@!wN+!vE'D!vE%AQ1ZQ!uB+B!vk&!s7&Q2<O2S2C!v$0F!x/1!s^$D!|46G!sN6E!w[af!{W<!t@$IO2S2!uj$G!u$&2F!tQ/!wIAS2H!w;3I!s73J!wLTF!wL&KO2S2L!{t4H!vC6M!{t$HQ!uA%N!vv'!s7%Q2GO2S2O!uo0!uO$S2P!wL-!sA'K!sA%Q!w?aq!w?4!|,2MO2S2R!|,/S!w6$S2T!w9@U!w$3V!s73W!w9TR!w9&XO2S2Y!w9+!v0'L!v0%Z!{_$!tt'[!{_'!s7%Q2TO2S2\!uZ0N!wr1!s^$]!{_6O!sN6^!wFrf!vr>_!s73`!s73a!s71!#7{E!uO$QO2S2b!v|&cO2S2d!{74P!us6eg00D9Q!sa+f!vP$W!s7'Q!sr%g!t7,RO!#8h&h!v~'W!sA&S!sA+i!vqrq!vq>j!s73k!s73l!vqIS2mQ1f!vT%!uI'T!uI+ng00D\S2!#DK$eO2S2!#D;&2mQ1qO3ei232l7pB0123f0O1g00E6S2qQ2nO1S2rp-0g00EOS2sg00EmS2tg00FMS2u!sS$G9S2vQ!s3'YQ2sf!}e$wg00H7S2xQ2s!sB$HUS2yg00I9S2z!s;'IdS2{g00JCS2|Q2|g00JcS2}g00KCS2~Q!sQ&Q2{Q!sG$Q!sB%gS30Q!t`$LRS31Q2s!#Gf$32g00M5S33g00M\!s>$1O2S34O4g00N?S35O7S36Q1LQ2|O1Q2y!t27Q!tI9Q!tD'N_Q2sQ34Q!tJ&!z_'O3S37Q33Q32O4Q!t:%8!t:'g00OB!s}7f3O6S39O8S3:O8g00Of!sM,}O2S3;g00PHf0f2Q!x0'g00Q:f0f2O2Q1eO3dg00Qf!t\$Vf1O3O4S3<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x}$7i284__p!s4%8p-0!t'$UQ1Af0O2S3=!}_%f1!#7M,3>!wO&?f3pB1000S3@!s/%pB1127!s+$8f0!|{'eQ1OO3S3!#H;&VO2S3BfIfMO4i297__arith!tn$9S3C!z}-!#3S$OO2S3D!{0$:1n!tz$:f0O1i2;1bi2<1ri2=1ln10212;12<01021112=1112:!t#$;!s+$<i2>2l6!si$>f0O1Q2qQ2eO1S3EQ2fQ2gQ!#3F'!#34r3D!#34<3F!s73G!s73H!#34I3I!#34&2n!y`+Q3I!~j%!up/rQ!w2+3IQ!w#&?2n0!sK$?f0O1!vqG!wV,n11!wGF@2l5!sZ$@!wG+ZO1S3JQ2[Q2\Q!#;g'!#;Hs7Q1Of!{%$K!wQ>L!s73M!s73N!#;RI!#;2%2e!yq~!yq$!uP$!#8L$3O!uQ>P!s73Q!s73R!y|KS!y|8S!y|AS!y|%!yvV!yB%!}[~!}[&!vh&OO2S3T!vh>U!s73V!s73W!vhKX!vh8X!vh-@!vh5X!}f'A2n!#7d$A!vnP?!}fK!~</!#6]FB2l4!sZ$B!~<+MO1S3YQ2NQ2OQ!#K8'!#J~a3DQ1IQ!#J'33Z!s73[!s71!}c=!#Im$2Z!#45q!tw&!#H023\!s73]!#3\~!#3\E!tw&!#F623^!s73_!{@K`!{@8`!#3&@`!#3&~!#3&V!v6%!#=84!#M$1S3b!v6Kc!v68c!~PAc!v6-!~J~!}n&!#<|s!vd&!#<K3d!s73e!{m~!{mM!#;q4f!s73g!x]Kh!x]8h!x]Ah!x]\B!{m~Q!#;?4i!s73j!v6Kk!v68k!v6-B!v65k!#;?&C2n2!sK$C!v<PA!{sP!#G'W!#;mFD2l3!sZ$D!#;m'AO1S3lQ2BQ2CQ!#dM'!#d-a3KQ1IQ!#c,33m!s73n!s71!},=!#bo$2M!#=frO!#=f8o!s73p!twK!#=fzO!#=f8q!s73r!#4w~!#4wFO!#=f8s!s73t!}gKu!}g8u!#=f@u!#=f~!#=fWO!#=f8v!s73w!v6Kx!v68x!#8/@x!#=f~!#=f~!#=f%O!#=f8y!s73z!{m~!{mM!#=f4{!s73|!x]K}!x]8}!x]A}!#=f~!#=fWO!#=f8~!s7240!v6J41!v6741!#=f?41!v6-!#=`~!#=`P!#=+$!#QktT!#;'74!$%h1S43!s71!#;'~!#;'8T!#;'744!s735!~<~!~<HT!#;'746!s737!{+K8!{+88!~<@48!~<~!~<YT!#;'749!s73:!v6K;!v68;!~<A;!~<~!~</D!#;'yT!#;'74<!s73=!{m~!{mM!#;'34>!s73?!x]K@!x]8@!x]A@!x]\D!{m~!#;'44A!s73B!v6KC!v68C!v6-D!v65C!#Qk&E2n!#O]$E!v<PC!{sP!#D|W!#RAtF2l!#TO$Ff!#RA&5O1S4DQ26Q27Q!$<8'!$;~P3DQ1GQ!$:L34E!s71!}9=!$:6$2A!#Sp`!tU&!$7U24F!tUK!#SNh!tU&!$4q24G!tUK!#?#h!tU&!$2T24H!#5n~!#5n4!tU&!$0824I!~<KJ!~<8J!#R@?4J!#R@~!#R@E!ul%!#~p34K!ulKL!ul8L!#A%@L!#Qv~!#Qvs!vB&!#}a24M!z_~!z_<!#|e34!$#8IS4O!wq8O!wqAO!#Et~!#EtE!ul&!#{i24P!ulKQ!ul8Q!#?s@Q!#Ph~!#Ph~!#PhE!vp&!#{324R!#8E~!#8E:!#zi34S!|d~!|d=!#zG24T!yvKU!yv8U!|dAU!|d~!|dN!#y}24V!ulKW!ul8W!|dAW!#O8~!#O8s!vB&!#y[24X!z_~!z_=!#y924Y!wqKZ!wq8Z!wqAZ!#NL~!#NLE!ul&!#xo24[!ulK\!ul8\!#N&@\!ul-!#M|~!#M|~!#MH$!#x[b!wF&!#x924]!#8sJ!#Kin!#wo34^!#:J~!#:J;!#wM24_!~i~!~i=!#w'24`!{{Ka!{{8a!#:J@a!#:J~!#:JL!#va24!$5IJ4!$5I74c!#5W@c!#:J~!#:Jz!#v?24d!z_~!z_=!#uu24!$6VIS4f!wq8f!wqAf!#:J~!#:JL!#uS3!$7KJ4!$7K74h!#:J@h!#:J~!#:J[!#9t%!#Kig!#u14i!#8E~!#8E:!#tg4j!|d~!|d<!#tE4k!yvKl!yv8l!|dAl!|d~!|dM!#s{4m!ulKn!ul8n!|dAn!|d~!|d/F!#8Em!#sY4o!z_~!z_=!#s73p!wqKq!wq8q!wqAq!wq\F!z_o!#rm3!$<jIS4s!ul8s!ul-F!ul5s!#rm&G2n!$X;$G!urPE!zeP!#A0W!#LEw!#sCMH2l!$],$H!v]%qQ1xO1S4tQ1yQ1zQ!%5;+!%4tO3KQ1GQ!%3934!%7wJ!%2{%25!#traOQ!#tr7v!tUK!#tri!tU%!#tr3w!tUK!#P/i!tU%!#tr3x!tUK!#>hi!tU%!#tr3y!#7/~!#7/5!tU%!#tr3!$A>IS4{!#4A7{!#tr5!$wV%2tQ2uO1Q!$};%Q2wQ!$}&%!${AV!${6&FO2S4|Q33Q34!${/&4}!$|C'3:O8Q3;Q3<!~Q$4!s+$5!s+$!$v]$!%#W$!$yJ-Ff0O2S4~Q!$x}93AQ3BfAfMO!st%9S50!uu,!#wJ~!#wJE!xD$!#wJ351!xDJ52!xD752!#UM6!ul+52!#wJ~!#wJt!vB%!#wJ253!}7~!}7<!#wJ354!wqK5!wq85!wqA5!#Z@~!#Z@F!ul%!#wJ256!ulK7!ul87!#Kg6!ul,7!#wJ~!#wJ~!#wJF!vp%!#wJ258!#:u~!#:u:!#wJ359!|d~!|d=!#wJ25!$DnJ5!$Dn75;!|dA;!|d~!|dN!#wJ25<!ulK=!ul8=!|dA=!#c~~!#c~t!vB%!#wJ25>!z_~!z_=!#wJ25!$FpJ5!$Fp75@!wqA!$Fp~!$FpF!ul&!#wJ25A!ulKB!ul8B!#UM6!ul,B!#wJ~!#wJ~!#wJt!wF%!#wJ25C!#8sJ!#NAn!#wJ35D!#:J~!#:J;!#wJ25E!~i~!~i=!#wJ25F!{{KG!{{8G!#:J5!#NA~1HO2S5H!#NA05I!#NA^Hf0O2S5J!#NA@9!#NA-K!uu,!#<z~!#<zK!#yz25L!xDKM!xD8M!#8/7!ul+M!#<z~!#<zz!#yz25N!}7~!}7=!#yz25O!wqKP!wq8P!wq6!}7[g00RES5Q!}SV4g00RiQ4|!}J+RO6S5S!}O\Wf0!#Yf$5Tg00SPS5U!%Rw%5V!}`A1!}`,!vC,!#?x~!#?xK!#|x25!%FNJ5!%FN75X!#?x5!#6{[!xeX!%ZS$!#7@$JO!%Z[&O6S5Y!#79^>f0!%Xk,5Z!%g3$!xp,[!xpA5!xp5X!$#|~!$#|~!$#|F!yt$!$#|35\!#@w~!#@w:!$#|35]!#6f~!#6f:!$#|35^!|zK_!|z8_!#;Y@_!#3h~!#3hK!$#|35!$<1J5!$<175a!#Lb7!ul+a!$#|~!$#|t!vB%!$#|25b!z_~!z_=!$#|25c!wqKd!wq8d!#8[~!#8[L5H!#>@'eO6S5f!#8V]5Z!&%5$!#8G+g!#8G@=!#Hs-h!v8,!$&o~!$&oE!x_%!$&o25i!x_Kj!x_8j!$&o6!ul,j!ul-!$&i~!$&i~!$&iP!$&5$!$vJcTQ!$$V65k!#<<J!$$Vi!tU%!$$V25l!tUK!#Y;i!tU%!$$V25m!tUK!#?Bi!tU%!$$V25n!#7a~!#7a5!tU%!$$V25!$:6IS5p!~$8p!#l_@p!#Vc~!#VcF!ul$!#}~4q!ulKr!ul8r!#gl@r!#Vc~!#Vct!vB%!#}~3s!z_~!z_<!#}~4!%QEJ5!%QE75u!wqAu!#F{~!#F{F!ul%!#}~3v!ulKw!ul8w!#l_@w!#Pa~!#Pa~!#PaF!vp%!#}~3x!#8E~!#8E:!#}~4y!|d~!|d=!#}~3!$9uJ5!$9u75{!|dA{!|d~!|dN!#}~3!%U&J5!%U&75}!|dA}!#Pa~!#Pat!vB%!#}~3~!z_~!z_=!#}~26!%VeJ6!%Ve761!wq@61!#Mn~!#MnF!ul%!#}~262!ulK3!ul83!#Mn7!ul+3!#Mn~!#Mn~!#Mn,!#M@$!#}~c!wF%!#}~264!#8sJ!#Kin!#}~365!#:J~!#:J;!#}~266!~i~!~i=!#}~26!%ZJJ6!%ZJ768!#d,?68!#:J~!#:JL!#{N26!$=gIS6:!ul8:!#d,?6:!#:J~!#:Jz!#{N26;!z_~!z_=!#{N26!$>=J6!$>=76=!#d,~!#d,L!#{G+6>O6S6?!#d,aF!#d,,!#d&@E!#d&,6@!v5,!#=:~!#=:K!#{@26!$<:J6!$<:76B!#=:6!ul,B!#=:~!#=:[!#<d%!#NYg!#x<36C!#;5~!#;5:!#x<36D!#3T~!#3T:!#x<36!$;dIS6F!yv8F!#8G@F!|d~!|dM!#x<36G!ulKH!ul8H!#Fx7!ul+H!|d~!|d/H!#;5m!#x<36I!z_~!z_=!#x<26J!wqKK!wq8K!#5W@K!wq\H!z_o!#uI26!$?>J6!$?>76!$?>-H!ul5!$?>%i2I2n!&]e$I!urPG!zeP!#CxW!#O5w!$yh{J2l!&bW$J!w3%qQ1lO1S6NQ1mQ1nQ!'4m+p!y4>3D!y4$!'2?K!'2%%x!$zuO!t3%!'-fK!$zSX!t3&!''KJ!#xYX!t3&!'$2J!#SLX!t3&!&}+J!#>sX!t3&a!#6p~!t3'!&w_J6!%fl76!%fl-!$xYc!$wy,!sH:6>!#J6+9O8S6P!#J;HS6Q!td&4~Q1UQ3>!$Fc$6R!&rV'6S!#JC4S6T!$xZ,E!#JF+U!uv,!#9#+!$xZ~!$xZ%!w{%!&pNK6V!w{8V!w{-!#{~'!uJ,V!uJ-!$x8~!$x8W!ux&N!|&~!|&'!&mWK6!%cD76W!w,AW!w,\B!yQ^!$LiJ6!$Li76X!#]f6!uJ,X!#]f[!$w&~!$w&W!vN&[!#88~!#88%!&jM~!t3,!&iaJ6Y!xh8Y!{4AY!{4~!{4=!%ZRJ6!%i'76Z!{4AZ!{4~!{4/D!#5_]e!yQ~!yQ+!%VxJ6[!w,8[!w,A[!#i{~!#i{4!uJ&!&fYJ6!%lh76!%lh7!uJ,!%lh~!%lh~!%lhc!v|&n!#HT~!#HT%!&dm~!t3,r!|o~!|o+!$8vJ6]!zK8]!#7B5!#l3\!$r4+!#H,L^!t=&5JQ!#Go8_!$r0,!#Go,`!u9,!#96~!#96:!&dEJ6!$ZE76a!#5/7!uJ+a!#96~!#96iz!{E~!{E+!$4iJ6b!w,8b!w,6!{E]S!{ET!{B'V!{B8!$og,E!$iu16b!#:y~!#:y:!&clK6!%tx76c!#:y5!w5]Y!w5\[!w5A5!w55c!#<d~!#<d[!$DIW!x9&3!#;%~!#;%%!&d#~!t3,!$/oK!$e=76d!#6i@d!|w~!|w=!%D_J6e!uJ8e!#Dr7!uJ+e!{4~!{4/F!#95\!&ac~!t3,!%A,J6!%~,76f!#4~of!#4~[g!#4~@=!#AN-g!u3,!xs[F!{?^!&ayJ6!&#Q76!&#Q-!#vd+!uJ+!&#Q-!$jA~!$jA~!$jA~!$jA%!wR&!&aC~!t3+F!#Nn~!#Nn%!&`W~!t3,H!#4@~!#4@&!&_kJ6i!|-,!#NOf!sH;e!#o}/!#4EPJ!#ow&HO2!#ot&!#4U7!v4&OQ1eO3S6j!#O3$=!#4c+k!~?'i!#ab6!'k]%OO2S6l!sP,!#O]~!#O]9!&b+K6m!#55,!uU,m!#?r7!uJ+m!#O]~!#O]h!&ab~!t3,!&a@J6n!|4gR!|4C!%rP-!|4TT!%rU%1!|3B!{}%1fA!{},o!y/'n!yNAn!#FB~!#FB;!&c?J6!$vB-!uJ,p!#FB7!uJ+p!#NP~!#NP~!#NP;R!#:c~!#:c&S!}U~!}U+!&b1J6q!xh8q!{4Aq!{4~!{4=!&agJ6r!uJ8r!{4Ar!#NP~!#NPiX!yQ~!yQ+!&`{J6s!w,8s!w,As!#Lb~!#Lb;!&`YJ6t!uJ8t!#Lb7!uJ+t!#Lb~!#Lb~!#Lb,!$i5W!v|&]!#K#~!#K#&^!#7B~!#7B&_!|o~!|o+!%IvJ6u!#Ex7u!#7B@u!#7B~!#7B;!$'3Kv!uJ8v!#3;@v!#7B~!#7Bid!yQ~!yQ+!&]sJ6w!#HDf!$f084}O!+9&C!$ez-!#H]R4~!$et+6R!s2+!#HhEAfEO4S6x!t%$9S6y!yV'w!yuAw!#:2~!#:2;!$0GKz!|A/!uJ+z!#:2@z!#:2~!#:2[!$f,W!vN&i!#8O~!#8O&j!}|~!}|+!&_3J6{!#SB~!#SB'!%wQ-!#SBYH!#SBK9!#SB+!$Vy&6{!}UA{!}U~!}U=!&a2J6!%6Q-!uJ,}!}UA}!}U~!}U/H!#:p]o!{r~!{r+!&`FJ6~!#5\7~!w,A~!w,\H!yQ^!&_|J70!uJ770!uJ-H!uJ470!uJ-!$eb~!$eb~!$eb~!$e-$!&_hQ!x$&!&_F~!t3+!&^|~!t3+!&^Z~!t3+x!#=%~!#=%&y!#45~!#45&!%JUJ7!%Bt-6QQ6TQ!#EF'7!,'N&71!#p26!}x,1!#p#~!#p#:!&ZaK7!%Ba-!uJ,3!#Q,?73!#p#~!#p#h!&Z?~!t3,!&YuJ74!w,84!w,A4!#U4~!#U4:!&YSK75!uJ85!#Cf?75!#m^~!#m^~!#m^:!&Y1~!t3,9!{4~!{4+!$:dJ76!xh86!{4A6!{4~!{4=!%@dJ77!uJ87!{4A7!#]B~!#]Bh!&WY~!t3,!$=0J78!w,88!w,A8!#O{~!#O{:!&VmK79!uJ89!#Kt?79!#m^~!#m^~!#m^h!&VK~!t3,D!#7B~!#7B&E!|o~!|o+!&U=J7!%SO-6^Q6_!#Z-'!$_V-7;!zF':!#7\@:!#7\~!#7\;!%:EJ7<!}1/!uJ+<!#3U@<!#7\~!#7\i!%$f~!%$f&!&QqK7=!#mx|36!#mxD!sa;8O6S7>!#cW\3=!%U2,?!#n<NI!%UC,7?!yo'=!z6A=!#:e~!#:e;!%'oJ7!&mB-!uJ,@!#:e@@!#n9~!#n9~!#n9:!&N4~!t3,!%'o~!%'o&!&MHK7A!#6D7A!{4AA!{4~!{4=!$&-J7B!uJ8B!{4AB!#kp~!#kph!&L\~!t3,!&L:J7C!#3;7C!w,AC!#kp~!#kp:!&H}K7D!uJ8D!#kp@D!#kp~!#kp~!#kp[!#kB%!$]bV!&H[~!t3,l!#K%~!#K%&m!#8}~!#8}&n!~R~!~R+!&G'J7E!#K%-!$7=&7E!#Jg@E!#Jg~!#Jg;!&FaJ7F!uJ8F!#;I@F!#Jg~!#Jgis!yQ~!yQ+!%3}J7!'#k-!$GY'7G!w,AG!#?P~!#?P;!&ESJ7H!uJ8H!#;I@H!#G^~!#G^~!#G^;!#xn~!#xn&5!#xn~!#xn&!&DEK7I!xh8I!{4AI!{4~!{4=!%68J7J!uJ8J!{4AJ!#G^~!#G^i~!yQ~!yQ'!&C7K7K!w,8K!w,AK!#G^~!#G^:!&BmK7L!uJ8L!#G^@L!#G^~!#G^~!#G^,!#G0$!#i~W!&BK~!t3,5!#7B~!#7B%!&A_~!t3,!%8LJ7M!#CW7M!#7B@M!#7B~!#7B:!&@sK7N!uJ8N!#3;@N!#7B~!#7Bh!&@Q~!t3,!#~IKO!#UV7O!w,AO!#7B~!#7B;!#zBKP!uJ8P!#7B@P!#7B~!#7B[!#6l%!#E{V!&<S~!t3,D!{4~!{4+!&;gJ7!+a^-!$Q%'7Q!{4AQ!{4~!{4=!&;EJ7R!uJ8R!{4AR!{4~!{4/J!#5_]I!yQ~!yQ+!&:YJ7S!#3;7S!w,AS!w,\J!yQ^!#~pKT!uJ8T!uJ-J!uJ5T!uJ%i2K2n!#y?$K!uPPI!yWP!#=<W!#FWw!$T%~:!sTP=!w[%qQ1`O1Q1aQ1bQ!-MR+!-M3>3KQ1CQ!-JbOOQ!-JW+l!&;qPOQ!&;qO!t;%vO2S7U!t>%!&;|Q!t>$!-CdOOQ23O2S7V!{l%!$W<Q!t>%>!t>Q?O2S7W!t>%!#l8Q!t>%J!t>QKO2S7X!t>%!#MFQ!t>%W!t>QXO2S7!#>pX!t>%!-7oNO!-6f$7Z!#8PW!t>%!&<[J7[Q3K!#6+&!+C2'7[Q3O!#6+&!,+&47[Q3T!sE'!&:&~!&:&&!uJ$!&:&K7\!uJ8\!uJ-!+ac47\!uJ-!#5lW!#8JI!$ZS%J!y\V!&:&K!yQ_!&:&K7]!w,8]!w,A]!w,\B!yQ^!$59K^!uJ8^!uJ-B!uJ5^!uJ-!$^+~!&:&~!&:&&!vN%!&:&J!#5j^!&:&K!{4`!&:&J7_!xh8_!{4A_!{4~!{4=!%5uJ7`!uJ8`!{4A`!{4~!{4/D!#5_]e!yQ~!yQ+!%0aJ7a!w,8a!w,Aa!w,\D!yQ^!&:&J7b!uJ8b!uJ-D!uJ5b!uJ-!$%e~!#K|~!#ff%l!#FDU!&:&K!#F9^!&:&K!#7B_r!|o~!|o+!$,'Kc!zK8c!#7B@c!#7B~!#7B;!&86J7d!uJ8d!#3;@d!#7B~!#7Biz!yQ~!yQ+!$$|Ke!w,8e!w,Ae!#7B~!#7B:!&6KK7f!uJ8f!#7B@f!#7B~!#7B[!#6l%!#E{V!&4`K!#5_^!&4`K!{4_!&4`K7g!xh8g!{4Ag!{4~!{4=!$xzKh!uJ8h!{4Ah!{4~!{4/F!#5_\!&4`K!yQ`!$vVKi!w,8i!w,Ai!w,\F!yQ^!&2rJ7j!uJ8j!uJ-F!uJ5j!uJ-!$vV~!$vV~!&2r~!&2r&!wR%!&2rJ!#f|^!&2rK!#G^^!&2rK!#8}_H!~R~!~R+!&2rJ7k!|--!#uB+k!#G^6!sE0!#G^~!#G^8!&07K7l!uJ8l!#;I6!sE0!#G^~!#G^f!&07K!yQ`!&07J7m!w,8m!w,Am!#?P~!#?P;!&,nJ7n!uJ8n!#;I6!sE0!#G^~!#G^~!#G^9R!#5_~!#5_&S!{4~!{4+!&,nJ7o!xh8o!{4Ao!{4~!{4=!&,nJ7p!uJ8p!{4Ap!#G^~!#G^iX!yQ~!yQ+!&,nJ7q!w,8q!w,Aq!#G^~!#G^;!&,nJ7r!uJ8r!#G^6!sE0!#G^~!#G^~!#G^'!%?6X!v|%]!#E{~!#E{&^!#7B~!#7B&_!|o~!|o+!%&fKs!zK8s!#7B@s!#7B~!#7B;!#vwKt!uJ8t!#3;@t!#7B~!#7Bid!yQ~!yQ+!&,nJ7u!w,8u!w,Au!#7B~!#7B;!#yCKv!uJ8v!#7B@v!#7B~!#7B[!$s3X!vN%i!#5_~!#5_&j!{4~!{4+!&&~J7w!xh8w!{4Aw!{4~!{4=!&$]J7x!uJ8x!{4Ax!{4~!{4/H!#5_]o!yQ~!yQ+!&$]J7y!w,8y!w,Ay!w,\H!yQ^!&$]Kz!uJ8z!uJ-!$VZ5z!uJ-!&$]~!&$]~!&$]~!&$]X!x$%!$QjJ!$PG^!&$]K!#h>_!&$]J!#IA_x!#:`~!#:`&y!#45~!#45&!%-mK{!}i8{!#h>@{!#h>~!#h>:!&$NL|!uJ8|!#Ke@|!#h>~!#h>h!&$NK!yQ_!&$NL}!w,8}!w,A}!#Ol~!#Ol:!&$NL~!uJ8~!#CW@~!#h>~!#h>~!#h>:!&$NK!#5_^!&$NK!{4`!$-RJ80!xh780!{4@80!{4~!{4=!%%'J81!uJ81!{4@81!#Wz~!#Wzh!&$NK!yQ`!$0vJ82!w,82!w,A2!#Ol~!#Ol:!&$NK83!uJ83!#Ke?83!#h>~!#h>~!#h>h!&$NK!#E{^!&$NK!#7B_E!|o~!|o+!&$NJ84!zK84!#7B@4!#7B~!#7B;!%$BJ85!uJ85!#3;@5!#7B~!#7Bi!$np~!$np&!&$4K86!w,86!w,A6!#7B~!#7B;!$npJ87!uJ87!#7B@7!#h>~!#h>~!#h>:!%}'K!#5__!$np~!$np&!%}'K88!xh88!{4A8!{4~!{4=!#yCJ89!uJ89!{4A9!#h>~!#h>h!%}'K!yQ`!%}'J8:!w,8:!w,A:!#h>~!#h>:!%}'K8;!uJ8;!#h>?8;!#h>~!#h>~!#h>[!%}'X!wR%!%}'J!#f[^!%}'K!#G^_m!#8}~!#8}&n!~R~!~R+!%}'J8<!|-8<!#G^@<!#G^~!#G^;!%}'J8=!uJ8=!#;I@=!#G^~!#G^is!yQ~!yQ+!$v~J8>!w,8>!w,A>!#?P~!#?P;!%}'J8?!uJ8?!#;I@?!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}'K8@!xh8@!{4A@!{4~!{4=!${,J8A!uJ8A!{4AA!#G^~!#G^i~!yQ~!yQ'!%}'K8B!w,8B!w,AB!#G^~!#G^:!%}'K8C!uJ8C!#G^@C!#G^~!#G^~!#G^,!%}'X!v|%4!#E{~!#E{%!%}'K!#7B^!%}'K!|o`!%$oJ8D!zK8D!#7B@D!#7B~!#7B:!%}'K8E!uJ8E!#3;@E!#7B~!#7Bh!%}'K!yQ`!#z~KF!w,8F!w,AF!#7B~!#7B;!#vwKG!uJ8G!#7B@G!#7B~!#7B[!%}'X!vN%C!#5_~!#5_&D!{4~!{4+!%}'J8H!xh8H!{4AH!{4~!{4=!%}'J8I!uJ8I!{4AI!{4~!{4/J!#5_]I!yQ~!yQ+!%}'J8J!w,8J!w,AJ!w,\J!yQ^!#{gKK!uJ8K!uJ-!%}'48K!uJ-!%|}~!%|}~!%|}~!%|}P!%|O$!,8$RTQ!%{5N!%{&Y!t3$!%{&K!$QVY!t3%!%zwJ!#iyY!t3%!%zlJ!#J|Y!t3%W!#<C~!t3'a!#5p~!t3'!%zKJ8L!#3L-!+uX&8L!#3L,!+~n48L!#3L,!$QV~!$QV&!uJ$!%zKK8M!uJ8M!uJ-B!uJ5M!uJ-!$QV~!$QVX!ux%N!yQ~!yQ'!%zKK8N!w,8N!w,AN!w,\D!yQ^!$2YKO!uJ8O!#Ss7!sE/!#SsY!$QV~!$QVX!vN%[!#5_~!#5_%!%zK~!t3,!%zKJ8P!xh8P!{4AP!{4~!{4=!%&RJ8Q!uJ8Q!{4AQ!{4~!{4/F!#5_]e!yQ~!yQ+!%$-J8R!w,8R!w,AR!#`0~!#`05!uJ%!%zKJ8S!uJ8S!#Ss7!sE/!#`0~!#`0'!$QV~!$QVX!v|%n!#E{~!#E{%!%zK~!t3,r!|o~!|o+!$&KKT!zK/!+va&8T!#7B7!sE/!#7B~!#7B9!%zKJ8U!uJ8U!#3;7!sE/!#7B~!#7Bgz!yQ~!yQ+!#~DKV!w,,!'Rd[!'Qe,!'RKP!/0&F:O2!/0#/!'S`,!'RzS!-%6%A!-%6-1UQ1:f1!s9-!'S1?!+zm$MfQ!'S1'8W!z<'V!z[7!sE0!#:p~!#:p8!%}yK8X!}#-!u',X!#:p6!sE0!#:p~!#:pY!$4LX!vN%3!#95~!#95%!%}y~!t3,!#|0KY!#6i7Y!#6i@Y!{4~!{4=!$vMKZ!uJ8Z!#B~7!sE/!{4~!{4,H!#95\!%}y~!t3,!$t%K[!#3;7[!#3;@[!w,\H!yQ^!%}yJ8\!uJ8!&Z&-H!uJ5!&Z&-!$U+~!$U+~!$U+~!$U+&!wR%!%}y~!t3+F!#K4~!#K4%!%}y~!t3,H!~R~!~R+!%}yJ8!&_'-!#v8+]!#K47!sE/!#K4~!#K48!%}yK8^!uJ8^!#;I7!sE/!#K4~!#K4f!%}y~!t3,!%}yJ8_!w,8_!w,A_!#?P~!#?P;!%}yJ8`!uJ8`!#?P7!sE/!#G^~!#G^~!#G^9R!#5_~!#5_&S!{4~!{4+!%}yJ8a!xh8a!{4Aa!{4~!{4=!%}yJ8b!uJ8b!{4Ab!#G^~!#G^iX!yQ~!yQ+!%}yJ8c!w,8c!w,Ac!#G^~!#G^;!%}yJ8d!uJ8d!#G^6!sE0!#G^~!#G^~!#G^'!$U+X!v|%]!#E{~!#E{&^!#7B~!#7B&_!|o~!|o+!%'\Ke!zK8e!#7B@e!#7B~!#7B;!#zMKf!uJ8f!#3;@f!#7B~!#7Bid!yQ~!yQ+!%}yJ8g!w,8g!w,Ag!#7B~!#7B;!#|qKh!uJ8h!#7B@h!#7B~!#7B[!$U+X!vN%i!#5_~!#5_&j!{4~!{4+!%}yJ8i!xh8i!{4Ai!{4~!{4=!%}yJ8j!uJ8j!{4Aj!{4~!{4/J!#5_]o!yQ~!yQ+!%}yJ8!&Z&78k!w,Ak!w,\J!yQ^!%}yJ8!&Z&78!&Z&-!$U+5!&Z&-!$U+~!$U+~!$U+~!$TV$!%}yR!x$%!%}y~!t3+!%}y~!t3+!%}y~!t3+x!#:`~!#:`&y!#45~!#45&!%/cK!&`f78!&`f@8m!#h>~!#h>:!%}yK8!&`f78!&`f@8n!#h>~!#h>h!%}y~!t3,!%}yJ8!&_'78o!w,Ao!#Ol~!#Ol:!%}yK8!&_'78p!#CW@p!#h>~!#h>~!#h>:!%}y~!t3,9!{4~!{4+!$-RK!&`f78!&`f@8q!{4~!{4=!%%yK!&`f78!&`f@8r!#Wz~!#Wzh!%}y~!t3,!$0vK!&]H78s!w,As!#Ol~!#Ol:!%}yL!&]H78t!#Ke@t!#h>~!#h>~!#h>h!%}y~!t3,D!#7B~!#7B&E!|o~!|o+!%}yK!&`f78!&`f@8u!#7B~!#7B;!%%8K!&`f78!&`f@8v!#7B~!#7Bi!$rF~!$rF&!%}yL!&_'78w!w,Aw!#7B~!#7B;!$rFK!&_'78x!#7B@x!#h>~!#h>~!#h>:!%}y~!t3,!$rF~!$rF&!%}yL!&`f78!&`f@8y!{4~!{4=!#yCK!&`f78!&`f@8z!#h>~!#h>h!%}y~!t3,!%}yK!&Z&78{!w,A{!#h>~!#h>:!%}yL!&Z&78|!#h>@|!#h>~!#h>~!#h>[!#gh%!$OsV!%}y~!t3,l!#G^~!#G^&m!#8}~!#8}&n!~R~!~R+!%}yK!&_'78}!#G^@}!#G^~!#G^;!%}yK!&_'78~!#;I@~!#G^~!#G^is!yQ~!yQ+!$zTJ9!&]H790!w,@90!#?P~!#?P;!%}yJ9!&]H791!#;I?91!#G^~!#G^~!#G^;!#u<~!#u<&5!#u<~!#u<&!%}yK9!&_'792!{4A2!{4~!{4=!$~[J9!&_'793!{4A3!#G^~!#G^i~!yQ~!yQ'!%}yK9!&[e794!w,A4!#G^~!#G^:!%}yK9!&[e795!#G^?95!#G^~!#G^~!#G^,!#G0$!#f[W!%}y~!t3,5!#7B~!#7B%!%}y~!t3,!%$oJ9!&_'796!#7B@6!#7B~!#7B:!%}yK9!&_'797!#3;@7!#7B~!#7Bh!%}y~!t3,!#z~J9!&]H798!w,A8!#7B~!#7B;!#vwJ9!&]H799!#7B@9!#7B~!#7B[!#6l%!#E{V!%}y~!t3,D!{4~!{4+!%}yJ9!&_'79:!{4A:!{4~!{4=!%}yJ9!&_'79;!{4A;!{4~!{4/=!#5_]I!yQ~!yQ+!%}yJ9!&Z&79<!w,A<!w,\=!yQ^!#{gJ9!&Z&79!&Z&-=!uJ5!&Z&%i2L2n!%J=$L!uPPK!yWP!#=<W!#FWw!$PO~!08;{M1R!s1$Mg00Smg00U1S9!4Z7/3g00V9!s8$SQ1Y!%Q{Zg00WL!%Q[[V!%Q[1S9?Q39O7!%Qa'9?!%Q_P!-b4$Vf0O2f1O2!s4&1O2!%QK71WQ1\Q1XO2Q1\f1O3!t#$9i2N1H!s1$NO2O6!{g%g00X0Q9>f0O2Q17Q1=Q1R!v]$!4P#%ei2O1a!t]$Oo").
Qed.

(* ================================================================= *)
(** ** Image-range lemmas (names kept for relocation-compatibility) *)
(* ================================================================= *)

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= AddrP.img_lo \/ AddrP.img_hi <= z) ->
  find_segment psegs z n = None.
Proof.
  intros z n Hn Hz. unfold psegs, Src_zlib_checksum_fuzzer_dsl.M.loaded_segments, Src_zlib_checksum_fuzzer_dsl_loaded_segments. cbn [find_segment].
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_000)) with AddrP.img_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_000)) with (addr! (AddrP.seg0_hi - AddrP.seg0_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_001)) with AddrP.seg1_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_001)) with (addr! (AddrP.seg1_hi - AddrP.seg1_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_002)) with AddrP.seg2_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_002)) with (addr! (AddrP.seg2_hi - AddrP.seg2_lo)) by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_003)) with AddrP.seg3_lo by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_003)) with (addr! (AddrP.seg3_hi - AddrP.seg3_lo)) by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 AddrP.img_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.img_lo + (addr! (AddrP.seg0_hi - AddrP.seg0_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg1_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg1_lo + (addr! (AddrP.seg1_hi - AddrP.seg1_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg2_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg2_lo + (addr! (AddrP.seg2_hi - AddrP.seg2_lo)))); cbn [andb]; try lia;
  destruct (Z.leb_spec0 AddrP.seg3_lo z); destruct (Z.leb_spec0 (z + n) (AddrP.seg3_lo + (addr! (AddrP.seg3_hi - AddrP.seg3_lo)))); cbn [andb]; try lia; reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= AddrP.img_lo \/ AddrP.img_hi <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

(** Shared data addresses / entries used by several walk families (names as
    in cjson's RMallocRep; the malloc layer (Plain/PMallocRep) re-uses
    these, it must not re-define them). *)
Definition RPAGE_SIZE : Z := (addr! (AddrP.d___libc + 0x30)).    (* __libc.page_size *)
Definition PREAD_STAGE : Z := AddrP.d_read_stage.   (* [comment removed for export] *)
Definition RAUXV_CELL : Z := (addr! (AddrP.d___libc + 0x8)).    (* __libc.auxv *)
Definition rmmap_entry : Z := AddrP.f_mmap.
Definition rmunmap_entry : Z := AddrP.f_munmap.
Definition rmprotect_entry : Z := AddrP.f_mprotect.

(** DSL-tier objects with NO flush counterpart (located from the code:                 sec 1;                , src/dsl.h, targets/zlib-checksum_fuzzer/dsl.c).
               's statics are ONE 24-byte block + the 4,096-byte extension copy right below it; dsl.c's statics are one 88-byte block right below that. *)
Definition PAEF_BLOCK : Z := AddrP.d_allocinj_armed.    (* +0           (byte), +4            (u32), +8       (u32), +16             (u64); written by                       / _extend         / _deny        , read by _count         *)
Definition PAEF_EXT : Z := AddrP.d_allocinj_ext.      (*        [4096] (                 ): the schedule bits 32.. = config[2..], copied by                 's memcpy *)
Definition PAEF_EXT_MAX : Z := 4096.
Definition PDSL_STATICS : Z := AddrP.d_dsl_alloc_armed.  (* dsl.c statics block, 88 bytes: +0 armed byte stored by target_alloc_init        , +8 sc_in, +16 sc_out, +24 sc_dict, +32 sc_win, +40 ihdr[48] (SPINE_DESIGN 2.1) *)
Definition paef_arm_entry : Z := AddrP.f_allocinj_alloc_arm.         (*              , 7 insns *)
Definition paef_extend_entry : Z := AddrP.f_allocinj_alloc_extend.      (*                 , 22 insns (calls memcpy        ) *)
Definition paef_deny_entry : Z := AddrP.f_allocinj_alloc_deny.        (*               , 25 insns (        inlined) *)
Definition paef_count_entry : Z := AddrP.f_allocinj_alloc_count.       (*                , 3 insns *)
Definition paef_raw_malloc_entry : Z := AddrP.f_allocinj_alloc_raw_malloc.  (*                      = `j malloc` (the 1-word malloc thunk         -> __libc_malloc_impl        ) *)
Definition paef_malloc_entry : Z := AddrP.f_allocinj_malloc.      (*           , 19 insns: deny tick; denied -> errno := ENOMEM, 0; else tail-call malloc (zlib's zcalloc         calls it) *)
Definition ptarget_alloc_init_entry : Z := AddrP.f_target_alloc_init.   (* dsl.h target_alloc_init, 9 insns:              (bitmap); PDSL_STATICS+0 := 1 *)
Definition ptarget_alloc_count_entry : Z := AddrP.f_target_alloc_count.                             
Definition ptarget_run_entry : Z := AddrP.f_target_run.          (* [comment removed for export] *)
