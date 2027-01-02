(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.I9S Require Base.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require ZTac ZArr ZArr4 IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require ModelRel ItCovIface ItCovMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require ZStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S_It3 () := KReplay.lz_vm "#0\uC56Stdlib6ZArith6BinInt1Z3ltb!sC=addC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only5zspec6zmodel6ZIface7arr_getI47Corelib7Numbers7BinNums1Z00!t_~!t_+8Inftrees6t_work!tB~!tB55t_symK!u{?2!sD=8positive03!u+~!u+58it_match!tD~!tD54x_ty!yF,4Init9Datatypes4bool00!sF25Logic2eq00I!yb~!yb5ItStep!t^4!t~-prod00K!sFA1!y1@1!~I>eb!~+~!~+35wrap8!zB~!zB9extra!uz=sub!ta~!ta57it_base!}gG!~4H1C!y4<and!#7r=eq!xl~!xl46wrap16!w2~!w26t_count!#7T~!#7T6len!tA~!tA6x_maxK!#4j~!#4j:2!tD~!tD54ItSt!{X?neg!~,~!~,6<it_incr_back!#?p~!#?p6huff!~><4land!~?~!~?832!uz~!uz6x_lens!tB~!tB5:!tB%_ofs!x^~!x^8next!tB~!tB8curr!tB~!tB8drop!#7Z~!#7Z7ow!u]~!u]8use!}W~!}W45shl!}V~!}V-!#N}-se!zq~!zq67it_fill!tC~!tC+<InflateState9code_p!#8U~!#8U65t_tbl!#6t~!#6t6roo!#48~!#485x_mas!vy~!vy6=it_not_enough!#<W;6shift!wI~!wI6@it_subtable_curr!#D'~!#D';3!{P~!{P8min!u_~!u_=1!#4q~!#4q4x_!xG$!#Fe;3fst!sC=sndC=!t}x4UnpW3I9S5S_It3!s+$03FXG4Trip6tr_low!tJ~!tJ=7tr!#@8$!tK~!tK@nextK!#\E:1!#;H~!#;H7step!xs~!xsAbrk!tJ~!tJAst1!tJ~!tJBub!z>~!z>Ause!~T~!~TBst2!tJ~!tJC3I4ELinuxProcessSemantics5Riscv7Prelude4tree!#eB>list!sF/!#_Y<0C9!udx2IK4ZMem3mem!uK;?!s<25State5Model!tg~K4TSet!s'$!v`<6option00I45stdpp9bitvector;definitions2bv!#iI-!#i%3N02C!usP8m_haltedK!thC2!v>}5ZStep6zget_l!t5~IDefs3kSP!t2~!t2&RA!t2~!t2&G!u>~!u>'T!t2~!t2'S0!t2~!t2'1!t2~!t2&A!u>~!u>'A!u>~!u>+2!t2~!t2'3!t2~!t2'4!t2~!t2'5!zz~!zz'!wV~!wV'S!wV~!wV'S!wV~!wV'S!wV~!wV+6!t2~!t2'7!t2~!t2'8!t2~!t2'9!t2~!t2$4kS10!t3~!t3+!$+;<2le!tO}4ZMem6mem_w!#mcz!#JH':i9s_code_06R_segsK!#Ii@!$/e@!#3Z~ZCall5mpost!wB~ZMem7mem_u6!#4k}4ZArr!t5$arr!t5~TSet8realizes!wb~ZStep4zcfg!t3~!t3&upd!y|~!y|$<!y|$_stableI4!~c&9micromega:ZM!s1';!~x%!tS$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#U0<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F3!v|<8B!uJ&C!yM@CZ!sT$Checker_soun!#T?<!$B#$1!sxA=!sx0C!z%<4findC!#eS68eq_ind_r!$:d<pow!v;E7!~b~!~b$8two64_eq!|}@1!#3+~Call:wb!#3%%2!t9~!t9%!#4?$refl!t9~!t9$6framed!#7n~!#7n$get!t3~!t3$9zget_!#9$~!zQ+zu_opimmK!#`\C1!#o`74True01C!se@4BvWfK!#f??5Instr5aluo!#w0|!#Dm528RF_95788!tB~!tB5E!tB~!tB;D!tB%!#GOA2!#E{~Mem5zu_sd!xO~!xO:92!xO~!xO:!tB~!tB7D!tB&!x/~Tac?zadd_ass!sE$ld!yF~ZMemBstore_ok_of_!#Pk$!{$<3nat!#A]=!sE$!#A\E4!#?l5;ZifyClasses;rew_iff_rev!$2O<of_nat!sqB5mkrel!#@e8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!w$@0C8!y$x7CatExec6wbyt!#O}~!#O}$3w64!#tQJ6BvBase=Z_to_le_!to$!#K1E5!#J;H5!$bj73and00!#[2=!#@6~IXfer4zrng!$3j;6length!~~~ZMem<!~r%_frame!w9F6!sJF3!$fz8or!#~S~!uD$>!#Za%_store!#;m~!#;m:6!#;m~!#;m96!#;m~!#;m96!x8~ZMem=!x8'!zW$!}@~!}@$<zdisj_of_rng!t;~!t;$7zsep_sb!$?D<orb!zy~!zy98!$x3{!zy=!tB~!tB8D!tB~!tB;!vz%4!vz~!vz;4!vz~!vz;4!vz~!vz;!#Q1~!#Q18!tB~!tB8D!tB~!tB;!vz$1!#O\~!#O\8!tB~!tB8D!tB~!tB;!vz%!#>i~!#>i8!tB~!tB8D!tB~!tB;!vz$2!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j92!#:j~!#:j93!#:j~!#:j93!#:j~!#:j93!#:j~!#:j93!#:j~!#:j93!#:j~!#:j93!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j94!#:j~!#:j95!#:j~!#:j95!#:j~!#:j95!#:j~!#:j95!#:j~!#:j95!#:j~!#:j956!#ra~Step7alookupC<!uR~!$nv013FXG?!$GH%2_zero16!#e?;7nat_!$@d45Peano2le!#r}=6to_natC;!uQ~!uQ25preg!#w^}6ISpecs3cty!#iy~!$UF$T!vy=3mu!$lK~!$lK%A!$Z;~!$Z;%A7!y6~!y6304cntK!$%B79False_ind!$$-A7!$&y%!wb>ax!sC34Znat5Nat2Z6inj_le!$%`>@!$'_$_!|N%_eq!t:<8max_spec!#yi5!$Ma:2!#~PC5Psatz!#zf7!sO8!sxL4!$/@=3Pol!$/a7!u>;1!$Ez?3!$%-H1!#|v75!x{$00I!zY~!zY33itc0!$_c~!}#$6N_LENS!t5~!t5$7N_CODES!uE~!uE'WORK!%ie~!%ie&!%GK/8codetype00K!tJ~!tJB1!tJ~!tJC!%Aj~!%Aj'@!%8Z&Coverage7it_room!yn~!yn$9o_lenbits!t8~!t8$:o_dist!t9$!#B#;modulo!tY~!tY%STATE_SIZE!v~~!v~%DEXT_ADDR!uK~!uK%ROM_LO_ALL!t9~IConj9elim_treeK!t8~Conj5ctree02!t6~!t6/1!#C%~!#C%27cntK_!$rd~4ZArr;zu_lhu_arr'!#SG~!#SG88!#_;~!#_;98!#_;~!#_;984!$L:D!%#L}4ZTac9zadd_0_!xV~!xV=!#`o~!#`o9!$ZR~!$ZR9888!#Xw~Step;zu_shiftimm!$`6M3!xb~!xb:!$Ze~!$Ze98!$Ze~!$Ze98!$Ze~4ITac=zsetreg_lemm!&-y<?!%c>$_mul_pow!%GB~!zH$5zu_!%r6{!yn?!#eK~!#eK9!$Lf~!$Lf98!$Lf~4ZArr:zu_lh!#>8~!#>8<9!$Iy~!$Iy99!$Iy~!$Iy99!$Iy~!$Iy99!$Iy~!$Iy99!$Iy~!$Iy990!%5V~!$oh'h!x/~!x/;!#Ae~!#Ae89!$K-~!$K-9908!#cnM3!#gs=8inj_succ!sJ>9is_nonneg!#Mi~Arr;!#sZ%_!$~T~!t9%5zf!t3~!t3&=!uF'!$f7:!#iZ75!sOK7!}{~!}{%disj!t3~!$g4+16!$g4&!t<~!%D,'16!#EO~Tac!#{c&_!&1o~!&1o1!&32-len!#Yh~!#Yh28!#Yh%n!u^~!u^33arr!uZ~!uZ49!uZ$step!#e<<eq_dec!#ro16Specif7sum!&Y'$!#y473not!#Wm~Tac;zu_branch_b!%?vA2!#S#F;!ss&cond0!$2b~!$2b89!$^6~!$^699!$^6~!$^6991!%%-+4Bool!s'$>negb_f!$#Y$!$#2=6eqb_eq!#R1~Step=mod_small_u64K!$}a;1!{c86!%Et$!u]6=!u]$tru!u\A7eqb_n!%Dc7!${>2!%F@~ZCall;!%CV$trans!#4O~!#4O23mxA!$/0~!$/06!%un~!%un%T!%p2~!%p2%T!%iB~!%iB%T!%kZ~!%kZ%T2!z/~!z/6nA!&-l~!&-l113FXG4S7IT8cA_range!#9j~!#9j662!$i&~!$i&8!tB~!tB9D!tB~!tB;!vz%4!vz~!vz;4!vz~!vz;4!#<|~Step:!%Qh&!$bE~!$bE862!$j=~!$j=8!tB~!tB9!x5%8!%U#@8bv_swrap!#A%;sym!#Ii~Tac=!tO$32!#By$!xz~!xz:!$l=~!$l=8!tB~!tB9D!tB~!tB;!vz%6!vz~!vz;6!vz~!vz;!$l=~!$l=762!$l=~!$l=8!tB~!tB9D!tB~!tB;!vz%!#=}~!#=}9!$l=~!$l=8!tB$!#H[~!#H[16mn_all!#a+~!#a+3mn_fou!&^c~!&^c3!#I{+5Kleft!tI~!tI=:mxmn_fact!#U7~!#U735rootA!}g~!}g:!#{[~!#{[8!tB~!tB9D!tB~!tB;!vz%!#GS~!#GS9!#zN~!#zN8!tB~!tB9!vz$!#gF~!#gF8!tB~!tB9D!tB~!tB;!vz%!#ES~!#ES9!%FV~!%FV8!tB$!#9X~!#9X<in_loop_!$Z2<8ltb_sp!#sv3!#r&+8BoolSpec00!#r-S5!#DG~!#DG9!#5b~!#5b9!%,b~!%,b8!tB$!#qd;ltb_lt!xb=eq!xbB7reflect!${\>ltb_!#dk~!#dk:!%/7~!%/78!tB~!tB9D!tB~!tB;F_961!$Hj~!$Hj8!tB~!tB9D!tB~!tB;!#C'$!#Ud~!#Ud9!$GX~!$GX862!'_\~!'_\5!'PR$0!%3?~!%3?+3FXG5S7IT36cregsN!tE~!tE85sregs!tD~!tD84cmem!ua~!ua:pure!$#r~!$#r3tr_w!t?~!t?-3FXG2NE!#UO~!#UO3tr_!'NF~!'NF+;ItableModel7itm_ctx!u`~!u`5lens!$-D~!$-D36tr_val!#43~!#437pregs6!zq~!zq24EXAn!t=~!t=3BSAn!$-o~!$-o%!%=v~!%=v%T5!vU~!vU3lowS!{e~!{e5work1A!uX~!uX23isD!t<~!t<5L!t<~!t<3EX!vh~!vh4BS!$<,~!{d$4ZSEP!#5r~!#5r6;xaddr!#j~%!tJ~!tJ8!{v$!$8l%!tJ~!tJ7:base!tI~!tI>9ext!tH%!%=#~!%=#A!#S<~!#S<89!$9%~!$9%99!$9%~!$9%9924!%$@M7!wN~!wN;!#a1~!#a189!$8B~!$8B992!#a1=shift!$]%~!$]%4zext32_x!}0~!}0;!$8$~!$8$99!$8$~!$8$99!$8$~!$8$99!$8$~!$8$99!$8$~!$8$99!$8$~!$8$99!$8$~!$8$99!$8$~!$8$994!#s9T!wT~!wT<!#=V~!#=V9!$8Z~!$8Z99!%}q~!%}q869!#w5~!#w599!#w5~!#w5994!%D$~!'\z%u_ja!$MU~!$MU89!#vo~!#vo99!#vo~!#vo9952!$%\=e!#{x$!wD~!wD;!#<u~!#<u9!&#J~!&#J8!tB$!#XC~!#XC/7EXAn_ne!t@~!t@3BS!t@%!#3'~tep7zu_op32!#NgM!#E1~!#E197!#3X~!#3X97!#3X~!#3X97!vz~!vz<!#36~!#3697!#36~!#3697!#DW~!#DW98!#I,~!#I,98!#I,~!#I,98!$Z/~!$Z/89!%g1~!%g18!tB~!tB9D!tB~!tB;!vz%!#HS~!#HS9!%eU~!%eU8!tB$!#<N}Arr4>zu_lbu!&>1$lo!x9~!x9:!%e+~!%e+8!tB~!tB9D!tB~!tB;!vz%!#<%~!#<%9!$@L~!$@L999!#H9~!#H919wrap8_mo!'58~!'587696!#=E~!#=E96!#=E~!#=E96!#=E~!#=E96!#=E~!#=E96!#=E~!#=E96!#=E~!#=E96!#=E~!#=E96!#=E~!#=E9!tB|!%Sp64p!%Sq~!%Sq55tr_h!+|^=opp!t]~!t]9!+h-~!+h-3loopZ!#z$~!#z$3fill_body!tD~!tD47tr_her!#\;~!#\;19pow2_le1!$>R~!$>R18mul_S_g!$Mg~!$Mg3<!%8F/!#IQ~rr49arr4_hol!$br~!$br770!%H_~!%H_8!tB~!tB9D!tB~!tB;!vz%4!vz~!vz;4!vz~!vz;4!vz~!vz;8!vz~!vz;8!vz~!vz;!$~w~!$~w770!$4J~!$4J8!tB~!tB9D!tB&!$9d~!$9d:!|<~!|<;!$5h~!$5h8!tB~!tB9!x@%!'_X~!&0f'!'\f~!'\f770!$6u~!$6u8!tB~!tB9D!tB&!x/~!'da'8!&%d~!&%d+6!t;%!yE~!yE;!#?`~!#?`9!$8f~!$8f8!tB$!x0~!'rX&u8!'k#~!'k#+9!'ij%_r!yH~!yH;!#B-~!#B-9!$;4~!$;48!tB$!$_9~!$_96entry_write!#Z2;9!%~>'!xi~!xi:!$;l~!$;l8!tB~!tB9D!tB~!tB;!vz%!#BW~!#BW9!$;J~!$;J8!tB$!#_U~!#_U7last!#^9~!#^91!#\u$!,e<~!,e<,!#cP%;!&?3%_set!w#~!w#:more!uc~!uc+!%&T-:it_trip_ok!#dy~!#dy6tbl!&u~~!&u~3=!u^&!$rH%!w/~!w/;ext!&F%~!&F%64tr_c!}l~!}l2:NE!u\+!#<j::!&hM%1_!%/,~!%/,7<op_val!$uK%!#qg;di!+CJ<>pow_po!&Ux'!&=9;div_po!%Rn<Bdiv_le_upper_bou!'Ii4!+ST,!%M5<:pow!t['!&>M49SatDivModCZ_mod!sP&!u4C!&m9$r_!u;%w2C3!%~y$7tactics<f_equal_hel!&J?<9pow_add!#H/~!#H/:!%G'~!%G'8!tB~!tB9D!tB~!tB;!vz%!#RM~!#RM9!%k$~!%k$8!tB$!#68~!#68/7sllw_m1!x<~!x<;!#QA~!#QA9!%lB~!%lB8!tB$!#;N~!#;N0srlw!#Po~!#Po>!%m_~!%m_8!tB~!tB9!x?$12!'5BD6!wE~!wE;!#Q:~!#Q:9!%n&~!%n&8!tB$!#Zy~!#Zy6!#Q>$!%m~7!&qv$Z2Nat2id!&miJ!,5,<=pow_le_mono_r!#M2~!#M26fi!&/B~!&/B47tr_inc!u^~!u^6shl32_!#Oj~!#Oj3:!,x3%_eq!#U6~!#U63!-1`$ody!'crA9and_morph!+f`Beq_iff!,X\?!#?2~!#?29!$Eg~!$Eg8!tB~!tB9D!tB%!$pFM:!wN~!wN:!$pF~!$pF8!tB~!tB9D!tB&!$|x<and_0_!#B_~!#B_9!$ph~!$ph8!tB~!tB9!wD%!'}D~!&pv$!'KK,!%@%~!%@%870!$q~~!$q~8!tB~!tB9D!tB~!tB;!vz%!#VD~!#VD9!$q~~!$q~8!tB$!#?Q~!#?Q7last!#5pC!,@k<;!sH$!#aZ%!u3~!u34!tF$le_!#F{~!#F{3<!#cs$1_half!,D=;!&{#$!$-}|ITac;srli!#V6&!#e+;!vC$comm!yn~!yn:mor!%`{~!%`{74Kst!#FI~!#FI:!#8I~!#8I9!$m&~!$m&8!tB~!tB9!vz%!#8I~!#8I9!$m&~!$m&8!tB$!#bQ~!#bQ/6sllw_1!#Z2~!#Z27!#9f$!&I2@!#YC$t!#YC~!#YC9?!-^e-!#UL~!#UL58!#YK%!$Qm~!$Qm3:!ud$!#{#@!#98$m1!#<U~!#<U4!#=s'!,YK=b2z!#^5~!#^56huff!tB~!tB46tr_sy!&:C~!&:C74mx15!#W[M5!#J/~!#J/9!#\'~!#\'9!%93~!%938!tB~!tB9!vz$!%7t~!%7t8!tB~!tB9D!tB~!tB;!vz%!#[5~!#[59!%7t~!%7t8!tB~!tB9F_971!$1=~!$1=91!$1=~!$1=91!$1=~!$1=91!$1=~!$1=91!$1=~!$1=91!&u?~!&u?871!$/{~!$/{91!$/{~!$/{91!&u?~!&u?871!$-^~!$-^91!$-^~!$-^911!,eM~ZArr9!+&v'!x3~!x3;!#;{~!#;{81!$/L~!$/L911!$Y`~!$Y`3!'F?$16_cases!xD~!xD:!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!%3e~!%3e91!$$-~!$$-91!%2G~!%2G91!%2G~!%2G91!&A1~!&A1871!%1:~!%1:91!%1:~!%1:91!'R3~!'R3871!%-o~!%-o91!%-o~!%-o91!&@W~!&@W871!%+I~!%+I91!%+I~!%+I91!&@W~4ZArr!+9L'ext_mod!#sB~!#sB6!/[I~!/[I/!+:i-inb!$JY'!$Ry'div?!$lm$plus_fu!$,u=7mod!vL~!vL8:!#Ld%mod!$4d<eqb!-4j$!vp~!vp2;!/rf%_s!-Ho~!zk$8cell!%uT~!%uT:71!%3W~!%3W91!%3W~!%3W915!+==T!$3~~!$3~81!%41~!%4191!%41~!%4191!%41~!%4146t!+I\~!+I\7!/>T&!#~g~!#~g6smem!u^~!u^8br!%2]~!%2]39lensA_g!+P8{!}V>!$>V~!$>V91!$>V~!$>V91!$>V~!$>V91!$>V~!$>V91!$>V~!$>V91!&+Z~!&+Z871!$eq~!$eq91!$eq~!$eq9!tB~!tB8!vz$!$eE~!$eE91!$eE~!$eE91!&Ve~!&Ve871!$d{~!$d{91!$d{~!$d{91!&Ve~!&Ve871!$ce~!$ce91!$ce~!$ce91!$ce~!$ce91!$ce~!$ce91!$ce~!$ce91!$ce~!$ce4>negshift4!&Ia~!%ND;8itm!/|,~!/|,/8ItCovPre7N!+Tn~!tC:1N!t=~!t=+9!t=$Main6HtyC19!tC~!tC2Loop2CN!/j[9x!/j[~!/j[+!tY-IS!{4~!{487itm_st0!}w~!}w44tblA!yp~!yp67used_eq!+$i~!+$i+7PIc_mod3FXG2PI4Hmx'!uf~!uf64IS0'!xB~!xB45work!'cM~!'cM39!t@$_len!#YU~!#YU+!xC/3PIc".

Module S_It0.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.Inftrees OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ModelRel OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.InftreesCoverage OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ItableModel OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ItCovIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ItCovMain.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ZStep OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ZTac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ISpecs.
Import ListNotations.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
Definition lensA (lf : Z -> Z) : arr := arr_init N_LENS lf.
Definition tblA (cf : Z -> Z) : arr := arr_init N_CODES cf.
Definition workA (wf : Z -> Z) : arr := arr_init N_WORK wf.

Section Model.
  Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z).

  (* [comment removed for export] *)
  Definition cntK (k : Z) : arr := itm_count_k (lensA lf) lens_ofs k.
  Definition cntA : arr := itm_count (lensA lf) lens_ofs codes.
  Definition mxA : Z := itm_max cntA.
  Definition mnA : Z := itm_min cntA mxA.
  Definition rootA : Z := itm_root bits mxA mnA.
  Definition offsA : arr := itm_offs cntA.
  Definition work1A : arr := itm_work (lensA lf) lens_ofs codes offsA (workA wf).
  Definition resA : Z * arr * Z * Z * arr :=
    inflate_table ty (lensA lf) lens_ofs codes (tblA cf) nx bits (workA wf).
End Model.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record itc (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z)
           (p pb sp ret FR zc : Z) : Prop := ITC {   (* [comment removed for export] *)
  C_lf    : forall i, 0 <= i < N_LENS -> 0 <= lf i < 65536;
  C_cf    : forall i, 0 <= i < N_CODES -> 0 <= cf i < two32;
  C_wf    : forall i, 0 <= i < N_WORK -> 0 <= wf i < 65536;
  C_ofs   : 0 <= lens_ofs;
  C_ofs2  : lens_ofs + codes <= N_LENS;
  C_codes : 0 <= codes;
  C_codes2 : codes <= 288;
  C_lens15 : forall s, 0 <= s < codes -> lf (lens_ofs + s) <= 15;
  C_tyC   : ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> lf (lens_ofs + s) <= 7);
  C_tyD   : ty = DISTS -> codes <= 32;
  C_bits  : 1 <= bits;
  C_bits2 : bits <= 15;
  C_nx    : 0 <= nx;
  C_room  : nx + it_room ty <= N_CODES;
  C_pb    : pb = p + o_lenbits \/ pb = p + o_distbits;
  C_pal   : p mod 16 = 0;
  C_p0    : 0 < p;
  C_pceil : p + STATE_SIZE <= zc;
  C_sp    : zc + FR <= sp;
  C_zrom  : DEXT_ADDR + 64 <= zc;   (* [comment removed for export] *)
  C_sp2   : sp <= 140737488355328;
  C_spal  : sp mod 16 = 0;
  C_prom  : p + STATE_SIZE <= ROM_LO_ALL \/ DEXT_ADDR + 64 <= p;
  C_ret   : Z.land ret (-2) = ret;
  C_ret2  : 0 <= ret < two64 }.

(* [comment removed for export] *)
End FXG.
Ltac open_itc C :=
  destruct C as [Hlf Hcf Hwf Hofs Hofs2 Hcodes Hcodes2 Hlens15 HtyC HtyD Hbits Hbits2 Hnx Hroom
                 Hpb Hpal Hp0 Hpceil Hsp Hzrom Hsp2 Hspal Hprom Hret Hret2];
  cbv [N_LENS N_CODES N_WORK STATE_SIZE o_lenbits o_distbits ROM_LO_ALL DEXT_ADDR] in
    Hlf, Hcf, Hwf, Hofs2, Hcodes2, Hroom, Hpb, Hpceil, Hsp, Hzrom, Hprom;
  lazymatch type of Hpb with ?P => change (ZSEP P) in Hpb end;
  lazymatch type of Hprom with ?P => change (ZSEP P) in Hprom end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Safe.
  Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret FR zc : Z).
  Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret FR zc.

  Lemma lensA_get : forall i, arr_get (lensA lf) i = lf i.
  Proof using. intros. apply arr_get_init. Qed.
  Lemma workA_get : forall i, arr_get (workA wf) i = wf i.
  Proof using. intros. apply arr_get_init. Qed.
  Lemma tblA_get : forall i, arr_get (tblA cf) i = cf i.
  Proof using. intros. apply arr_get_init. Qed.

  Lemma it_safe_ok : it_safe ty (lensA lf) lens_ofs codes (tblA cf) nx bits (workA wf) = true.
  Proof using C zc FR ret sp pb p.
    destruct C.
    apply it_safe_true; unfold lensA, tblA, workA; rewrite ?arr_len_init.
    all: cbv [N_WORK N_LENS N_CODES] in *; try lia.
    - intros s Hs. rewrite arr_get_init. pose proof (C_lf0 (lens_ofs + s) ltac:(lia)).
      pose proof (C_lens16 s Hs). lia.
    - intros H. dand (C_tyC0 H) as (A & B & D). split; [exact A|]. split; [exact B|].
      intros s Hs. rewrite arr_get_init. apply D. exact Hs.
    - exact C_tyD0.
  Qed.
End Safe.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wrap16_small : forall z, 0 <= z < 65536 -> wrap16 z = z.
Proof. intros z Hz. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hz. Qed.

(* [comment removed for export] *)
Lemma cntK_le : forall lf lens_ofs k i, 0 <= k -> k < 65536 -> 0 <= arr_get (cntK lf lens_ofs k) i <= k.
Proof.
  intros lf lens_ofs k i Hk Hk2. unfold cntK.
  remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) in * by lia. clear Hk Hn. revert i.
  induction n as [|n IH]; intros i.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - assert (Hn : Z.of_nat n < 65536) by lia.
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite itm_count_k_step by lia. cbv zeta.
    rewrite arr_get_set. destruct (_ && _).
    + specialize (IH Hn (arr_get (lensA lf) (lens_ofs + Z.of_nat n))). rewrite wrap16_small by lia. lia.
    + specialize (IH Hn i). lia.
Qed.

Lemma cntK_len : forall lf lens_ofs k, arr_len (cntK lf lens_ofs k) = 16.
Proof. intros. unfold cntK. apply itm_count_k_len. Qed.

Lemma cntA_eq : forall lf lens_ofs codes, cntA lf lens_ofs codes = cntK lf lens_ofs codes.
Proof. intros. unfold cntA, cntK. apply itm_count_eq. Qed.

(* [comment removed for export] *)
Lemma cntK_step : forall lf lens_ofs k, 0 <= k -> k < 65535 ->
  cntK lf lens_ofs (k + 1) = arr_set (cntK lf lens_ofs k) (lf (lens_ofs + k)) (arr_get (cntK lf lens_ofs k) (lf (lens_ofs + k)) + 1).
Proof.
  intros lf lens_ofs k Hk Hk2. unfold cntK at 1. rewrite itm_count_k_step by lia. cbv zeta. fold (cntK lf lens_ofs k).
  unfold lensA at 1 2. rewrite !arr_get_init.
  pose proof (cntK_le lf lens_ofs k (lf (lens_ofs + k)) Hk ltac:(lia)).
  rewrite wrap16_small by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma mx_range : forall c, 0 <= itm_max c <= 15.
Proof. intros c. rewrite itm_max_rec. pose proof (find_max_rec_spec c 16 15 ltac:(lia) ltac:(cbn; lia)) as (A & _). exact A. Qed.

Lemma mx_found : forall c k, 1 <= k <= 15 ->
  (forall j, k < j <= 15 -> arr_get c j = 0) -> arr_get c k <> 0 -> itm_max c = k.
Proof.
  intros c k Hk Hz Hnz. rewrite itm_max_rec.
  pose proof (find_max_rec_spec c 16 15 ltac:(lia) ltac:(cbn; lia)) as (A & B & C). cbv zeta in *.
  set (r := find_max_rec c 16 15) in *.
  destruct (Z.lt_trichotomy r k) as [L | [E | G]]; [| exact E |].
  - exfalso. apply Hnz. apply C. lia.
  - exfalso. destruct B as [B | B]; [lia|]. apply B. apply Hz. lia.
Qed.

Lemma mx_zero : forall c, (forall j, 1 <= j <= 15 -> arr_get c j = 0) -> itm_max c = 0.
Proof.
  intros c Hz. rewrite itm_max_rec.
  pose proof (find_max_rec_spec c 16 15 ltac:(lia) ltac:(cbn; lia)) as (A & B & C). cbv zeta in *.
  set (r := find_max_rec c 16 15) in *. destruct (Z.eq_dec r 0) as [E|NE]; [exact E|].
  destruct B as [B | B]; [exact B|]. exfalso. apply B. apply Hz. lia.
Qed.

Lemma mn_range : forall c mx, 1 <= mx <= 15 -> 1 <= itm_min c mx <= mx.
Proof.
  intros c mx Hmx. rewrite itm_min_rec by lia.
  pose proof (find_min_rec_spec c mx 16 1 ltac:(lia) ltac:(cbn; lia)) as (A & _). exact A.
Qed.

Lemma mn_found : forall c mx m, 1 <= mx <= 15 -> 1 <= m < mx ->
  (forall j, 1 <= j < m -> arr_get c j = 0) -> arr_get c m <> 0 -> itm_min c mx = m.
Proof.
  intros c mx m Hmx Hm Hz Hnz. rewrite itm_min_rec by lia.
  pose proof (find_min_rec_spec c mx 16 1 ltac:(lia) ltac:(cbn; lia)) as (A & B & C). cbv zeta in *.
  set (r := find_min_rec c mx 16 1) in *.
  destruct (Z.lt_trichotomy r m) as [L | [E | G]]; [| exact E |].
  - exfalso. destruct B as [B | B]; [lia|]. apply B. apply Hz. lia.
  - exfalso. apply Hnz. apply C. lia.
Qed.

Lemma mn_all : forall c mx, 1 <= mx <= 15 ->
  (forall j, 1 <= j < mx -> arr_get c j = 0) -> itm_min c mx = mx.
Proof.
  intros c mx Hmx Hz. rewrite itm_min_rec by lia.
  pose proof (find_min_rec_spec c mx 16 1 ltac:(lia) ltac:(cbn; lia)) as (A & B & C). cbv zeta in *.
  set (r := find_min_rec c mx 16 1) in *. destruct (Z.eq_dec r mx) as [E|NE]; [exact E|].
  destruct B as [B | B]; [exact B|]. exfalso. apply B. apply Hz. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint lzk (c : arr) (k : nat) : Z :=
  match k with O => 1 | S k' => 2 * lzk c k' - arr_get c (Z.of_nat k) end.
Definition LZ (c : arr) (k : Z) : Z := lzk c (Z.to_nat k).

Lemma LZ_S : forall c k, 0 <= k -> LZ c (k + 1) = 2 * LZ c k - arr_get c (k + 1).
Proof.
  intros c k Hk. unfold LZ. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  cbn [lzk]. f_equal. f_equal. lia.
Qed.

Lemma left_rec_adv : forall c (m : nat) (n : nat) k,
  0 <= k -> k + Z.of_nat m <= 15 -> (m <= n)%nat ->
  (forall j, k < j <= k + Z.of_nat m -> 0 <= LZ c j) ->
  left_rec c n (k + 1) (LZ c k) = left_rec c (n - m) (k + Z.of_nat m + 1) (LZ c (k + Z.of_nat m)).
Proof.
  intros c m. induction m as [|m IH]; intros n k Hk Hm Hn Hpos.
  - cbn [Z.of_nat]. rewrite !Z.add_0_r. replace (n - 0)%nat with n by lia. reflexivity.
  - destruct n as [|n]; [lia|]. rewrite left_rec_S.
    destruct (Z.leb_spec (k + 1) MAXBITS); [|unfold MAXBITS in *; lia].
    rewrite Z.shiftl_mul_pow2, Z.pow_1_r by lia.
    replace (LZ c k * 2 - arr_get c (k + 1)) with (LZ c (k + 1)) by (rewrite LZ_S by lia; lia).
    pose proof (Hpos (k + 1) ltac:(lia)) as P1.
    destruct (Z.ltb_spec (LZ c (k + 1)) 0); [lia|].
    cbn [Nat.sub]. replace (k + Z.of_nat (S m)) with (k + 1 + Z.of_nat m) by lia.
    apply IH; try lia. intros j Hj. apply Hpos. lia.
Qed.

Lemma left_check_some : forall c, (forall j, 1 <= j <= 15 -> 0 <= LZ c j) -> it_left_check c = Some (LZ c 15).
Proof.
  intros c Hpos. rewrite it_left_check_rec.
  change (left_rec c 16 1 1) with (left_rec c 16 (0 + 1) (LZ c 0)).
  rewrite (left_rec_adv c 15 16 0); try lia; [| intros; apply Hpos; lia].
  cbn [Nat.sub Z.of_nat]. reflexivity.
Qed.

Lemma left_check_none : forall c k, 1 <= k <= 15 ->
  (forall j, 1 <= j < k -> 0 <= LZ c j) -> LZ c k < 0 -> it_left_check c = None.
Proof.
  intros c k Hk Hpos Hneg. rewrite it_left_check_rec.
  change (left_rec c 16 1 1) with (left_rec c 16 (0 + 1) (LZ c 0)).
  rewrite (left_rec_adv c (Z.to_nat (k - 1)) 16 0); try lia; [| intros; apply Hpos; lia].
  replace (0 + Z.of_nat (Z.to_nat (k - 1))) with (k - 1) by lia.
  replace (16 - Z.to_nat (k - 1))%nat with (S (16 - Z.to_nat k))%nat by lia.
  rewrite left_rec_S. destruct (Z.leb_spec (k - 1 + 1) MAXBITS); [|unfold MAXBITS in *; lia].
  rewrite Z.shiftl_mul_pow2, Z.pow_1_r by lia.
  replace (LZ c (k - 1) * 2 - arr_get c (k - 1 + 1)) with (LZ c k).
  2:{ replace k with (k - 1 + 1) at 1 by lia. rewrite LZ_S by lia. lia. }
  destruct (Z.ltb_spec (LZ c k) 0); [reflexivity | lia].
Qed.

(* [comment removed for export] *)
Lemma LZ_bound : forall c k N, 0 <= N -> (forall j, 0 <= arr_get c j <= N) -> 0 <= k <= 15 ->
  - 65536 * N <= LZ c k <= 32768.
Proof.
  intros c k N HN Hc Hk. unfold LZ. remember (Z.to_nat k) as n eqn:Hn.
  assert (Hn15 : (n <= 15)%nat) by lia. clear Hn Hk k.
  assert (G : - (2 ^ Z.of_nat n - 1) * N <= lzk c n <= 2 ^ Z.of_nat n).
  { induction n as [|n IH].
    - cbn. lia.
    - cbn [lzk]. specialize (IH ltac:(lia)). pose proof (Hc (Z.of_nat (S n))).
      replace (2 ^ Z.of_nat (S n)) with (2 * 2 ^ Z.of_nat n) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia).
      pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n) ltac:(lia) ltac:(lia)). nia. }
  assert (2 ^ Z.of_nat n <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2 ^ 15) with 32768 in *.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n) ltac:(lia) ltac:(lia)). nia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma zext32_x2 : forall c, 0 <= c < 2147483648 ->
  Z.shiftr ((Z.shiftl c 32) mod 18446744073709551616) 31 = 2 * c.
Proof.
  intros c Hc. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
(* [comment removed for export] *)
Lemma zext32_id : forall c, 0 <= c < 4294967296 ->
  Z.shiftr ((Z.shiftl c 32) mod 18446744073709551616) 32 = c.
Proof.
  intros c Hc. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia). apply Z.div_mul. lia.
Qed.
(* [comment removed for export] *)
Lemma zext32_x4 : forall c, 0 <= c < 1073741824 ->
  Z.shiftr ((Z.shiftl c 32) mod 18446744073709551616) 30 = 4 * c.
Proof.
  intros c Hc. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with (4 * 2 ^ 30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(* [comment removed for export] *)
Lemma zext16_id : forall c, 0 <= c < 65536 ->
  Z.shiftr ((Z.shiftl c 48) mod 18446744073709551616) 48 = c.
Proof.
  intros c Hc. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 48) with 281474976710656; lia). apply Z.div_mul. lia.
Qed.

Lemma LZ_0 : forall c, LZ c 0 = 1.
Proof. reflexivity. Qed.
Lemma LZ_1 : forall c, LZ c 1 = 2 - arr_get c 1.
Proof. intros c. change 1 with (0 + 1) at 1. rewrite LZ_S by lia. rewrite LZ_0. reflexivity. Qed.

Lemma LZ_S' : forall c k, 1 <= k -> LZ c k = 2 * LZ c (k - 1) - arr_get c k.
Proof.
  intros c k Hk. replace k with (k - 1 + 1) at 1 by lia. rewrite LZ_S by lia. f_equal. f_equal. lia.
Qed.

(* [comment removed for export] *)
Fixpoint osk (c : arr) (n : nat) : Z :=
  match n with O => 0 | S n' => osk c n' + arr_get c (Z.of_nat n) end.
Definition OZ (c : arr) (k : Z) : Z := osk c (Z.to_nat (k - 1)).

Lemma OZ_1 : forall c, OZ c 1 = 0.
Proof. reflexivity. Qed.
Lemma OZ_S : forall c k, 1 <= k -> OZ c (k + 1) = OZ c k + arr_get c k.
Proof.
  intros c k Hk. unfold OZ. replace (Z.to_nat (k + 1 - 1)) with (S (Z.to_nat (k - 1))) by lia.
  cbn [osk]. f_equal. f_equal. lia.
Qed.
Lemma OZ_S' : forall c k, 2 <= k -> OZ c k = OZ c (k - 1) + arr_get c (k - 1).
Proof. intros c k Hk. replace k with (k - 1 + 1) at 1 by lia. apply OZ_S. lia. Qed.

Lemma OZ_range : forall c N k, 0 <= N -> (forall j, 0 <= arr_get c j <= N) -> 1 <= k ->
  0 <= OZ c k <= (k - 1) * N.
Proof.
  intros c N k HN Hc Hk. unfold OZ. remember (Z.to_nat (k - 1)) as n eqn:Hn.
  replace (k - 1) with (Z.of_nat n) by lia. clear Hn Hk k.
  induction n as [|n IH]; [cbn; lia|]. cbn [osk]. pose proof (Hc (Z.of_nat (S n))). lia.
Qed.

Lemma offs_spec : forall c, (forall j, 0 <= arr_get c j <= 288) ->
  forall k, 1 <= k <= 15 -> arr_get (itm_offs c) k = OZ c k.
Proof.
  intros c Hc. rewrite itm_offs_eq. unfold MAXBITS.
  assert (G : forall n : nat, (n <= 14)%nat -> forall k, 1 <= k <= 1 + Z.of_nat n ->
             arr_get (itm_offs_k c (1 + Z.of_nat n)) k = OZ c k).
  { induction n as [|n IH]; intros Hn k Hk.
    - cbn [Z.of_nat Z.add] in *. replace k with 1 by lia. rewrite itm_offs_k_1.
      rewrite arr_get_set_same by (rewrite arr_len_make; lia). rewrite OZ_1. reflexivity.
    - replace (1 + Z.of_nat (S n)) with (1 + Z.of_nat n + 1) in * by lia.
      rewrite itm_offs_k_step by lia. cbv zeta.
      destruct (Z.eq_dec k (1 + Z.of_nat n + 1)) as [->|Hne].
      + rewrite arr_get_set_same by (rewrite itm_offs_k_len; lia).
        rewrite IH by lia. rewrite OZ_S by lia.
        pose proof (OZ_range c 288 (1 + Z.of_nat n) ltac:(lia) Hc ltac:(lia)). pose proof (Hc (1 + Z.of_nat n)).
        apply wrap16_small. lia.
      + rewrite arr_get_set_other by lia. apply IH; lia. }
  intros k Hk. change 15 with (1 + Z.of_nat 14). apply G; lia.
Qed.

(* [comment removed for export] *)
Lemma sort_ok_at : forall lens lens_ofs codes offs work WN i,
  it_sort_ok lens lens_ofs codes offs WN = true -> 0 <= i < codes ->
  arr_get lens (lens_ofs + i) <> 0 ->
  0 <= arr_get (fst (itm_sort_k lens lens_ofs i offs work)) (arr_get lens (lens_ofs + i)) < WN.
Proof.
  intros lens lens_ofs codes offs work WN i Hok Hi Hnz. rewrite it_sort_ok_eq in Hok.
  pose proof (itm_sort_ok_k_le lens lens_ofs offs WN codes (i + 1) ltac:(lia) Hok) as H1.
  exact (proj2 (itm_sort_ok_k_inv lens lens_ofs offs work WN i ltac:(lia) H1) Hnz).
Qed.

(* [comment removed for export] *)
Lemma sort_k_skip : forall lens lens_ofs i offs work, 0 <= i -> arr_get lens (lens_ofs + i) = 0 ->
  itm_sort_k lens lens_ofs (i + 1) offs work = itm_sort_k lens lens_ofs i offs work.
Proof.
  intros lens lens_ofs i offs work Hi Hz. rewrite itm_sort_k_step by lia.
  destruct (itm_sort_k lens lens_ofs i offs work) as [o w]. cbn [sort_body]. rewrite Hz. reflexivity.
Qed.
Lemma sort_k_take : forall lens lens_ofs i offs work, 0 <= i -> arr_get lens (lens_ofs + i) <> 0 ->
  itm_sort_k lens lens_ofs (i + 1) offs work =
  (let ow := itm_sort_k lens lens_ofs i offs work in
   let l := arr_get lens (lens_ofs + i) in
   let o := arr_get (fst ow) l in
   (arr_set (fst ow) l (wrap16 (o + 1)), arr_set (snd ow) o (wrap16 i))).
Proof.
  intros lens lens_ofs i offs work Hi Hnz. rewrite itm_sort_k_step by lia.
  destruct (itm_sort_k lens lens_ofs i offs work) as [o w]. cbn [sort_body fst snd].
  destruct (Z.eqb_spec (arr_get lens (lens_ofs + i)) 0); [lia|]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sort_k_work_range : forall lens lens_ofs k offs work n,
  (forall i, 0 <= i < n -> 0 <= arr_get work i < 65536) ->
  forall i, 0 <= i < n -> 0 <= arr_get (snd (itm_sort_k lens lens_ofs k offs work)) i < 65536.
Proof.
  intros lens lens_ofs k offs work n B. unfold itm_sort_k.
  destruct (Z_lt_le_dec k 0).
  - rewrite forZ_nil by lia. exact B.
  - apply (forZ_ind (fun _ ow => forall i, 0 <= i < n -> 0 <= arr_get (snd ow) i < 65536)); [| exact B | lia].
    intros j [o w] _ H i Hi. cbn [sort_body snd] in *.
    destruct (negb _); cbn [snd]; [|apply H; exact Hi]. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply H; exact Hi].
Qed.

Lemma sort_k_len : forall lens lens_ofs k offs work,
  arr_len (fst (itm_sort_k lens lens_ofs k offs work)) = arr_len offs /\
  arr_len (snd (itm_sort_k lens lens_ofs k offs work)) = arr_len work.
Proof. intros. apply itm_sort_k_len. Qed.

Lemma offsA_len : forall lf lens_ofs codes, arr_len (offsA lf lens_ofs codes) = 16.
Proof. intros. unfold offsA. rewrite itm_offs_eq. apply itm_offs_k_len. Qed.
Lemma workA_len : forall wf, arr_len (workA wf) = 288.
Proof. intros. unfold workA. apply arr_len_init. Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint allr (f : Z -> Z) (lo hi : Z) (n : nat) : bool :=
  match n with O => true | S n' => (lo <=? f (Z.of_nat n')) && (f (Z.of_nat n') <? hi) && allr f lo hi n' end.
Lemma allr_spec : forall f lo hi n, allr f lo hi n = true -> forall j, 0 <= j < Z.of_nat n -> lo <= f j < hi.
Proof.
  intros f lo hi n. induction n as [|n IH]; intros H j Hj; [lia|].
  cbn [allr] in H. apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
  apply Z.leb_le in H0. apply Z.ltb_lt in H1.
  destruct (Z.eq_dec j (Z.of_nat n)) as [->|]; [lia|]. apply IH; [exact H2 | lia].
Qed.
Lemma lbase_range : forall j, 0 <= j < 31 -> 0 <= arr_get lbase_a j < 65536.
Proof. apply (allr_spec (arr_get lbase_a) 0 65536 31). vm_compute. reflexivity. Qed.
Lemma lext_range : forall j, 0 <= j < 31 -> 0 <= arr_get lext_a j < 65536.
Proof. apply (allr_spec (arr_get lext_a) 0 65536 31). vm_compute. reflexivity. Qed.
Lemma dbase_range : forall j, 0 <= j < 32 -> 0 <= arr_get dbase_a j < 65536.
Proof. apply (allr_spec (arr_get dbase_a) 0 65536 32). vm_compute. reflexivity. Qed.
Lemma dext_range : forall j, 0 <= j < 32 -> 0 <= arr_get dext_a j < 65536.
Proof. apply (allr_spec (arr_get dext_a) 0 65536 32). vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Trip.
  Variables (x : ItCtx) (st : ItSt).
  Definition tr_hb : Z := t_len st - t_drop st.
  Definition tr_w : Z := arr_get (t_work st) (t_sym st).
  Definition tr_ov : Z * Z :=
    let ty := x_ty x in let w := tr_w in
    if w + 1 <? it_match ty then (0, w)
    else if it_match ty <=? w then (wrap8 (it_extra ty (t_work st) (w - it_match ty)), it_base ty (t_work st) (w - it_match ty))
    else (96, 0).
  Definition tr_op : Z := fst tr_ov.
  Definition tr_val : Z := snd tr_ov.
  Definition tr_here : Z := code_pack tr_op (wrap8 tr_hb) tr_val.
  Definition tr_incr : Z := shl32 1 tr_hb.
  Definition tr_fill : Z := shl32 1 (t_curr st).
  Definition tr_tbl1 : arr := it_fill tr_here tr_incr (t_huff st) (t_drop st) (t_next st) tr_fill (t_tbl st).
  Definition tr_incr2 : Z := it_incr_back (t_huff st) (t_len st).
  Definition tr_huff : Z := if negb (tr_incr2 =? 0) then Z.land (t_huff st) (tr_incr2 - 1) + tr_incr2 else 0.
  Definition tr_sym : Z := wrap32 (t_sym st + 1).
  Definition tr_c : Z := wrap16 (arr_get (t_count st) (t_len st) - 1).
  Definition tr_count : arr := arr_set (t_count st) (t_len st) tr_c.
  Definition tr_brk : bool := (tr_c =? 0) && (t_len st =? x_max x).
  Definition tr_len : Z := if (tr_c =? 0) && negb (t_len st =? x_max x)
                           then arr_get (x_lens x) (x_lens_ofs x + arr_get (t_work st) tr_sym) else t_len st.
  Definition tr_st1 : ItSt := mkItSt tr_huff tr_sym tr_len (t_next st) (t_curr st) (t_drop st) (t_low st) (t_used st)
                                     tr_fill tr_count tr_tbl1 (t_work st).
  Definition tr_sub : bool := (x_root x <? tr_len) && negb (Z.land tr_huff (x_mask x) =? t_low st).
  Definition tr_drop : Z := if t_drop st =? 0 then x_root x else t_drop st.
  Definition tr_next : Z := t_next st + tr_fill.
  Definition tr_curr : Z := it_subtable_curr tr_count tr_len tr_drop (x_max x).
  Definition tr_used : Z := wrap32 (t_used st + Z.shiftl 1 tr_curr).
  Definition tr_st2 : ItSt := mkItSt tr_huff tr_sym tr_len tr_next tr_curr tr_drop (t_low st) tr_used
                                     tr_fill tr_count tr_tbl1 (t_work st).
  Definition tr_low : Z := Z.land tr_huff (x_mask x).
  Definition tr_tbl2 : arr := arr_set tr_tbl1 (x_table x + tr_low) (code_pack tr_curr (x_root x) (tr_next - x_table x)).
  Definition tr_st3 : ItSt := mkItSt tr_huff tr_sym tr_len tr_next tr_curr tr_drop tr_low tr_used
                                     tr_fill tr_count tr_tbl2 (t_work st).

  Lemma it_step_eq : it_step x st =
    if tr_brk then ItBreak tr_st1
    else if tr_sub then (if it_not_enough (x_ty x) tr_used then ItFail tr_st2 else ItCont tr_st3)
    else ItCont tr_st1.
  Proof using.
    ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "##v7p%1p%2p'2g0000S10g000MS11g000jS12g002]S13g003;S14p,2stO1g004oS15!s5&O3S16g006bS17g007@S18O1O2g007eg009[S19p,1xO1O1S1:O2S1;g00;MS1<Q1<g00;mS1=g00<GS1>g00>=S1?Q13!s%$>Q1<Q!s5'O2S1@f0g00>]S1A!s;%g00?=S1BQ16O4S1C!sW$@g00?[Q1:Q16O2S1DQ!sU-@8S1Eg00AiQ!tj'Q!uW/C_S1FQ16Q!t}%GO3O1S1Hg00D<!sX6Q1GO3S1IO4S1J!t6+Q!v-$F1S1KQ!s%-g00FVQ!vB$!s$-S1LQ1BO4S1Mn010!s#$2!w_%N!s701S1O!uW$>g00G;S1Pg00GYS1Qg00H6Q1FQ12!u\%IhS1R!uK,K]S1S!w|+Q17!tS%2O1S1TQ1BO2S1UQ1QQ!sL+g00MPS1V!x+&2S1WO2S1Xg00OCS1Yg00Q9S1Z!t^$3g00RmS1[Q!tY$SKg00UES1\!vC+!tK+2S1]!t?$O1Q!z-$W9S1^Q!sQ-FQ1]!tp-2Q1]O2Q1B!v:3_g00WWS1`Q11Q!zR+!uR1a!tm%Q1PQ1UQ1[Q1WO1O2!vE+YI!x>'1g00[=!s4'2!s[$!xR,aO3O2O3!u>,!t[3bg00]5S1c!v],^iS1d!s5,`]S1e!s5,bQS1f!s5,dDS1g!s5,f8S1h!uA'Q!sm+O2S1ig00giS1j!tq$R!w$4Q1TO4S1kg00i\S1lg00kQS1mf1Q1E!v|$!sP,e!s~-nO1S1of0O3Q!tI/nO2S1p!wf/!s['Q!uc+Q!tc$mLS1q!sw'7S1r!v_,O<S1sO1!zz%!wS$0g00o?S1t!w8'bO2S1u!wi$QQ1^Q1_g0113!z=,vQ1fQ1sO1S1wO2!x4%!{q%12gS1x!}R-!y$%g!sT$g014bS1y!uH'g015BS1zQ1kQ1b!y5'QQ1e!t'&{!z\$Q!th,{!}:3|Q!{}+4S1}O2!z&%~O2g017@S20Q1ZQ1_Q1a!t1$1Q1c!tZ'96S21!t8%22O2S23Q1}Q1|Q1wQ1~Q22!tf$rQ14!sK$O<S24!s_$:iS25!s~0!sa,v!sa$1Q24O1!sf$!y2%r!{<$1<_S26!uC'vO2S27Q1m!sb$!uZ+FQ23Q!sL'O2O3O4Q14!sw$O<!{T0101Q25!tk$!s<1i203brkn0112!s;+S28i211xi227here_opi238!s1$valn2001121000121122123!y;'XQ1Y!vf1!z,,d!zK6!|['Q!|V+Q1i!v+$lQ1mg01>TS29!#7E&OO3Q1og01?1S2:!s<-O3Q!{UFQ!{P/2;!{P02<!{P0!{:+v!tr,!z~%S2=!sN'!z|6!t;+!zy+Q!zt7!sM+!zs1!s>'!#4V12>!zz/2?!zz&2@O2S2AQ!zx7!uk,O2S2BQ2?Q2>!w5-2@!w-&!u}1O!y=%!zn/!sb+v!s[,!zi%2;Q11!z>+g01?NO2S2C!x#%AJ!zh/g01CG!zj0S2D!zm$!tJ-!zo52!s<4!s41O3f0g01EDS2E!#?_&!zDtQ1BQ1oQ16!y|WF!y|1GO1S2H!tv&!y`+!x35!wy@F!wy]FQ2CQ!w@H!tx$I!wC@2Q1=!w<0!uP+!|Q4!sv&J!#8R-!|O8!sO$!|MC!st&K!|N22K!#8C12L!|G0M!|G'NO2!|D8!tK%21!t-&OO2S2PQ2MQ2LQ2JQ2NQ2O!wH+!sK$O<S2Q!wI6!s\'1v!s\$1Q!sL$!wN07Q1mQ2M!#7v0P!#7v6Q!wk9!wc5!#7j,!{qz!#72+CO3Q1oQ!#7,+C!#7,XR!|/1SO1!|+bR!|+]R!|+LS!#4FBeQ1D!u6$<!|3'!#M61@f0Q1JQ!#J\32TQ28!#<Q~!#<Q0!x@,2T!x@22T!x@YU!x@1V!x@dU!x@]U!x@LV!#9`DQ!#9[~1HQ1oQ1I!w8WW!w81XO1S2Y!w;bW!w;]W!w;L!tx$Z!#9[QY!#9[<!sv$[!#9[EXO!#9[E!st$\!#9[2\!#9[2]!#9[/^!#9[&_!#9[;X!#9[%!t-$`O2S2aQ2^Q2]Q2[Q2_Q2`!wH+!sK$O<S2b!wI6!s\'1v!s\$1Q!sL$!wN0!#9[$^!#9[0a!#9[6b!wk9Z!#9[~!#9[CJ!#9[2J!#4AXc!|/1dO!#4Abc!|+]c!|+Ld!#9[D!#4@~1LQ1oQ1B!w7We!w71fO1S2g!w:be!w:]e!w:L!tx$h!#4@Qg!#4@<!sv$i!#4@EfO!#4@E!st$j!#4@2j!#4@2k!#4@/l!#4@&m!#4@;f!#4@%!t-$nO2S2oQ2lQ2kQ2iQ2mQ2n!wH+!sK$O<S2p!wI6!s\'1v!s\$1Q!sL$!wN0!#4@$l!#4@0o!#4@6p!wk9h!#4@~!#4@CM!#4@2M!#4@Xq!|/1rO!#4@bq!|+]q!|+Lr!#4@Ci241b!wZ$401!s<%pB2124!s:7!#GA:Q1;Q1CQ!#jg32s!#GB~!#GB>s!#GB2s!xeYt!xe1u!xedt!xe]t!xeLu!#L\E=!#fT$E^p,1x!su%!#fj+GSQ1Yg01IOS2v!uj'g01KK!#5j4g01MGO2Q20g01OD!uJ$g01Q@!tS0000!ti$v!s<3!s41O3eo").
Qed.
End Trip.

End FXG.
Ltac split_all := repeat match goal with |- _ /\ _ => split end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition BOX (P : Prop) : Prop := P.
End FXG.
Ltac box H := lazymatch type of H with ?P => change (BOX P) in H end.
Ltac unbox H := unfold BOX in H.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition tr_hd (st : ItSt) : Z := Z.shiftr (t_huff st) (t_drop st).
Definition fill_body (here incr hd next : Z) (ft : Z * arr) : bool * (Z * arr) :=
  let '(fill, tbl) := ft in
  let fill' := wrap32 (fill - incr) in
  let tbl' := arr_set tbl (next + (hd + fill')) here in
  if negb (fill' =? 0) then (true, (fill', tbl')) else (false, (fill', tbl')).
Lemma it_fill_eq : forall here incr huff drop next fill tbl,
  it_fill here incr huff drop next fill tbl = snd (loopZ fill (fill_body here incr (Z.shiftr huff drop) next) (fill, tbl)).
Proof. reflexivity. Qed.
Lemma fill_last : forall here incr hd next n f t, 0 < n -> wrap32 (f - incr) = 0 ->
  loopZ n (fill_body here incr hd next) (f, t) = (0, arr_set t (next + (hd + 0)) here).
Proof.
  intros here incr hd next n f t Hn H0. rewrite loopZ_step by lia. cbn [fill_body]. rewrite H0. cbn [Z.eqb negb]. reflexivity.
Qed.
Lemma fill_more : forall here incr hd next n f t, 0 < n -> wrap32 (f - incr) <> 0 ->
  loopZ n (fill_body here incr hd next) (f, t) =
  loopZ (n - 1) (fill_body here incr hd next) (wrap32 (f - incr), arr_set t (next + (hd + wrap32 (f - incr))) here).
Proof.
  intros here incr hd next n f t Hn H0. rewrite loopZ_step at 1 by lia. cbn [fill_body].
  destruct (Z.eqb_spec (wrap32 (f - incr)) 0); [lia|]. cbn [negb]. reflexivity.
Qed.
Lemma shl32_1 : forall k, 0 <= k <= 15 -> shl32 1 k = 2 ^ k.
Proof. intros k Hk. exact (itm_used_pow2 k Hk). Qed.
Lemma wrap32_small : forall z, 0 <= z < 4294967296 -> wrap32 z = z.
Proof. intros z Hz. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
(* [comment removed for export] *)

Lemma land_le_l : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= a.
Proof.
  intros a b Ha Hb.
  pose proof (Z.add_lor_land (Z.ldiff a b) (Z.land a b)) as Hal.
  rewrite Z.lor_ldiff_and in Hal.
  assert (Hand : Z.land (Z.ldiff a b) (Z.land a b) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  rewrite Hand in Hal.
  assert (0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; lia_std). lia_std.
Qed.
Lemma land_le_r : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= b.
Proof. intros. rewrite Z.land_comm. apply land_le_l; assumption. Qed.
Lemma shiftr1_half : forall c m, 0 <= c < 2 ^ Z.of_nat (S m) -> 0 <= Z.shiftr c 1 < 2 ^ Z.of_nat m.
Proof.
  intros c m Hc. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma wrap16_mod : forall z, wrap16 z = z mod 65536.
Proof. intros z. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma swrap16_cases : forall c, 0 <= c < 65536 ->
  (c < 32768 /\ bv_swrap 16 c = c) \/ (32768 <= c /\ bv_swrap 16 c = c - 65536).
Proof.
  intros c Hc. unfold bv_swrap, bv_wrap. change (bv_half_modulus 16) with 32768. change (bv_modulus 16) with 65536.
  destruct (Z_lt_le_dec c 32768).
  - left. rewrite Z.mod_small by lia. lia.
  - right. replace (c + 32768) with ((c - 32768) + 1 * 65536) by lia. rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.
(* [comment removed for export] *)
Lemma negshift48_mod : forall n, -32769 <= n <= -1 ->
  (n * 281474976710656) mod 18446744073709551616 = (n + 65536) * 281474976710656.
Proof.
  intros n Hn. replace (n * 281474976710656) with ((n + 65536) * 281474976710656 + (-1) * 18446744073709551616) by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Definition incr_body (huff : Z) (incr : Z) : bool * Z :=
  if negb (Z.land huff incr =? 0) then (true, Z.shiftr incr 1) else (false, incr).
Lemma it_incr_back_eq : forall huff len, it_incr_back huff len = loopZ 32 (incr_body huff) (shl32 1 (len - 1)).
Proof. reflexivity. Qed.
Lemma incr_last : forall huff n c, 0 < n -> Z.land huff c = 0 -> loopZ n (incr_body huff) c = c.
Proof. intros huff n c Hn H0. rewrite loopZ_step by lia. unfold incr_body. rewrite H0. cbv beta iota. reflexivity. Qed.
Lemma incr_more : forall huff n c, 0 < n -> Z.land huff c <> 0 ->
  loopZ n (incr_body huff) c = loopZ (n - 1) (incr_body huff) (Z.shiftr c 1).
Proof.
  intros huff n c Hn H0. rewrite loopZ_step at 1 by lia. unfold incr_body at 1.
  destruct (Z.eqb_spec (Z.land huff c) 0); [lia|]. cbv beta iota. reflexivity.
Qed.
Lemma incr_range : forall huff n c, 0 <= c -> 0 <= loopZ n (incr_body huff) c <= c.
Proof.
  intros huff n. destruct (Z_lt_le_dec 0 n) as [Hn|Hn].
  2:{ intros. rewrite loopZ_le0 by lia. lia. }
  remember (Z.to_nat n) as m eqn:Hm. replace n with (Z.of_nat m) by lia. clear n Hn Hm.
  induction m as [|m IH]; intros c Hc.
  - rewrite loopZ_le0 by lia. lia.
  - destruct (Z.eq_dec (Z.land huff c) 0) as [E|E].
    + rewrite incr_last by lia. lia.
    + rewrite incr_more by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
      assert (0 <= Z.shiftr c 1 <= c) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 1) with 2; split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]).
      specialize (IH (Z.shiftr c 1) ltac:(lia)). lia.
Qed.

(* [comment removed for export] *)
Definition curr_body (count : arr) (drop max : Z) (cl : Z * Z) : bool * (Z * Z) :=
  let '(curr, lft) := cl in
  if wrap32 (curr + drop) <? max then
    let lft' := lft - arr_get count (wrap32 (curr + drop)) in
    if lft' <=? 0 then (false, (curr, lft')) else (true, (wrap32 (curr + 1), Z.shiftl lft' 1))
  else (false, (curr, lft)).
Lemma it_subtable_curr_eq : forall count len drop max,
  it_subtable_curr count len drop max =
  fst (loopZ 16 (curr_body count drop max) (wrap32 (len - drop), swrap32 (Z.shiftl 1 (wrap32 (len - drop))))).
Proof. reflexivity. Qed.
Lemma curr_stop_ge : forall count drop max n curr lft, 0 < n -> 0 <= curr + drop < 4294967296 -> max <= curr + drop ->
  loopZ n (curr_body count drop max) (curr, lft) = (curr, lft).
Proof.
  intros count drop max n curr lft Hn Hr Hge. rewrite loopZ_step by lia. unfold curr_body at 1.
  rewrite wrap32_small by lia. destruct (Z.ltb_spec (curr + drop) max); [lia|]. reflexivity.
Qed.
Lemma curr_stop_le : forall count drop max n curr lft, 0 < n -> 0 <= curr + drop < 4294967296 -> curr + drop < max ->
  lft - arr_get count (curr + drop) <= 0 ->
  loopZ n (curr_body count drop max) (curr, lft) = (curr, lft - arr_get count (curr + drop)).
Proof.
  intros count drop max n curr lft Hn Hr Hlt Hle. rewrite loopZ_step by lia. unfold curr_body at 1.
  rewrite wrap32_small by lia. destruct (Z.ltb_spec (curr + drop) max); [|lia].
  destruct (Z.leb_spec (lft - arr_get count (curr + drop)) 0); [|lia]. reflexivity.
Qed.
Lemma curr_more : forall count drop max n curr lft, 0 < n -> 0 <= curr + drop < 4294967295 -> 0 <= curr -> curr + drop < max ->
  0 <= drop -> max <= 65536 ->
  0 < lft - arr_get count (curr + drop) ->
  loopZ n (curr_body count drop max) (curr, lft) =
  loopZ (n - 1) (curr_body count drop max) (curr + 1, Z.shiftl (lft - arr_get count (curr + drop)) 1).
Proof.
  intros count drop max n curr lft Hn Hr Hc Hlt Hd Hm Hgt. rewrite loopZ_step at 1 by lia. unfold curr_body at 1.
  rewrite wrap32_small by lia. destruct (Z.ltb_spec (curr + drop) max); [|lia].
  destruct (Z.leb_spec (lft - arr_get count (curr + drop)) 0); [lia|]. rewrite wrap32_small by lia. reflexivity.
Qed.

Lemma curr_result_range : forall count drop max n curr lft,
  0 <= curr -> 0 <= drop -> max <= 65536 -> 0 < n -> curr + drop < 4294967296 ->
  curr <= fst (loopZ n (curr_body count drop max) (curr, lft)) /\
  (curr + drop <= max -> fst (loopZ n (curr_body count drop max) (curr, lft)) <= max - drop) /\
  (max <= curr + drop -> fst (loopZ n (curr_body count drop max) (curr, lft)) = curr).
Proof.
  intros count drop max n. intros curr lft Hc Hd Hmx Hn Hcd.
  remember (Z.to_nat n) as m eqn:Hm. replace n with (Z.of_nat m) by lia_std. assert (Hm1 : (1 <= m)%nat) by lia_std. clear n Hn Hm.
  revert curr lft Hc Hcd. induction m as [|m IH]; intros curr lft Hc Hcd; [lia_std|].
  destruct (Z_lt_le_dec (curr + drop) max).
  - destruct (Z_lt_le_dec 0 (lft - arr_get count (curr + drop))).
    + rewrite curr_more by lia_std. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia_std.
      destruct m as [|m'].
      * rewrite loopZ_le0 by lia_std. cbn [fst]. lia_std.
      * specialize (IH ltac:(lia_std) (curr + 1) (Z.shiftl (lft - arr_get count (curr + drop)) 1) ltac:(lia_std) ltac:(lia_std)). lia_std.
    + rewrite curr_stop_le by lia_std. cbn [fst]. lia_std.
  - rewrite curr_stop_ge by lia_std. cbn [fst]. lia_std.
Qed.

Lemma it_fill_len_tr : forall x st, arr_len (tr_tbl1 x st) = arr_len (t_tbl st).
Proof. intros. unfold tr_tbl1. apply it_fill_len. Qed.

Lemma code_pack_range : forall op bits val, 0 <= code_pack op bits val < 4294967296.
Proof.
  intros. unfold code_pack.
  pose proof (wrap16_range val) as A. change (2 ^ 16) with 65536 in A.
  assert (W8 : forall z, 0 <= wrap8 z < 256).
  { intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia_std. apply Z.mod_pos_bound. lia_std. }
  pose proof (W8 op). pose proof (W8 bits). lia_std.
Qed.
Lemma fill_get_cases : forall here incr hd next n f t j,
  arr_get (snd (loopZ n (fill_body here incr hd next) (f, t))) j = here \/
  arr_get (snd (loopZ n (fill_body here incr hd next) (f, t))) j = arr_get t j.
Proof.
  intros here incr hd next n. destruct (Z_lt_le_dec 0 n) as [Hn|Hn].
  2:{ intros. rewrite loopZ_le0 by lia_std. cbn [snd]. right. reflexivity. }
  remember (Z.to_nat n) as m eqn:Hm. replace n with (Z.of_nat m) by lia_std. clear n Hn Hm.
  induction m as [|m IH]; intros f t j.
  - rewrite loopZ_le0 by lia_std. right. reflexivity.
  - destruct (Z.eq_dec (wrap32 (f - incr)) 0) as [E|E].
    + rewrite fill_last by first [lia_std | exact E]. cbn [snd]. rewrite arr_get_set. destruct (_ && _); [left | right]; reflexivity.
    + rewrite fill_more by first [lia_std | exact E]. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia_std.
      destruct (IH (wrap32 (f - incr)) (arr_set t (next + (hd + wrap32 (f - incr))) here) j) as [A|A]; [left; exact A|].
      rewrite arr_get_set in A. destruct (_ && _); [left | right]; exact A.
Qed.
Lemma tr_tbl1_range : forall x st, (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) ->
  forall j, 0 <= j < 1444 -> 0 <= arr_get (tr_tbl1 x st) j < 4294967296.
Proof.
  intros x st H j Hj. unfold tr_tbl1. rewrite it_fill_eq.
  destruct (fill_get_cases (tr_here x st) (tr_incr st) (Z.shiftr (t_huff st) (t_drop st)) (t_next st) (tr_fill st) (tr_fill st) (t_tbl st) j) as [A|A]; rewrite A.
  - unfold tr_here. apply code_pack_range.
  - apply H. exact Hj.
Qed.
Lemma tr_tbl2_range : forall x st, (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) ->
  forall j, 0 <= j < 1444 -> 0 <= arr_get (tr_tbl2 x st) j < 4294967296.
Proof.
  intros x st H j Hj. unfold tr_tbl2. rewrite arr_get_set. destruct (_ && _); [apply code_pack_range | apply tr_tbl1_range; assumption].
Qed.
Lemma tr_count_range0 : forall st, (forall j, 0 <= j < 16 -> 0 <= arr_get (t_count st) j < 65536) ->
  forall j, 0 <= j < 16 -> 0 <= arr_get (tr_count st) j < 65536.
Proof.
  intros st H j Hj. unfold tr_count. rewrite arr_get_set. destruct (_ && _); [|apply H; exact Hj].
  pose proof (wrap16_range (arr_get (t_count st) (t_len st) - 1)) as W. change (2 ^ 16) with 65536 in W. unfold tr_c. lia_std.
Qed.

(* [comment removed for export] *)
Lemma trip_ok_facts : forall x WN LN TN st, it_trip_ok x WN LN TN st = true ->
  0 <= t_sym st < WN /\ 1 <= t_len st <= 15 /\ 0 <= t_drop st <= t_len st /\
  t_len st - t_drop st <= t_curr st <= 15 /\ 0 <= t_huff st < 65536 /\ 0 <= t_next st /\
  0 <= t_used st < 65536 /\ 0 <= t_min st < 65536 /\
  0 <= tr_w st < 65536 /\
  (it_match (x_ty x) <= tr_w st -> tr_w st - it_match (x_ty x) < it_ext_len (x_ty x) WN) /\
  t_next st + Z.shiftr (t_huff st) (t_drop st) + Z.shiftl 1 (t_curr st) - Z.shiftl 1 (t_len st - t_drop st) < TN /\
  (tr_c st = 0 -> t_len st <> x_max x ->
     t_sym st + 1 < WN /\ 0 <= arr_get (t_work st) (t_sym st + 1) /\
     0 <= x_lens_ofs x + arr_get (t_work st) (t_sym st + 1) < LN /\
     1 <= arr_get (x_lens x) (x_lens_ofs x + arr_get (t_work st) (t_sym st + 1)) <= 15) /\
  (forall st', it_step x st = ItCont st' -> (t_low st' <> t_low st \/ t_next st' <> t_next st) ->
     0 <= x_table x + t_low st' < TN /\ 1 <= t_curr st' <= 15 /\ t_next st <= t_next st').
Proof.
  intros x WN LN TN st H. unfold it_trip_ok in H. cbv zeta in H. fold (tr_w st) in H. fold (tr_c st) in H.
  repeat match goal with G : (_ && _) = true |- _ => apply andb_prop in G as [? ?] end.
  repeat match goal with
  | G : (_ <=? _) = true |- _ => apply Z.leb_le in G
  | G : (_ <? _) = true |- _ => apply Z.ltb_lt in G
  end.
  split_all; try lia.
  - intros Hm. match goal with G : (if tr_w st + 1 <? _ then _ else _) = true |- _ =>
      destruct (Z.ltb_spec (tr_w st + 1) (it_match (x_ty x))); [lia|];
      destruct (Z.leb_spec (it_match (x_ty x)) (tr_w st)); [|lia]; apply Z.ltb_lt in G; exact G end.
  - intros Hc Hne. match goal with G : (if (tr_c st =? 0) && _ then _ else _) = true |- _ =>
      rewrite Hc in G; cbn [Z.eqb] in G;
      destruct (Z.eqb_spec (t_len st) (x_max x)); [lia|]; cbn [negb andb] in G; cbv zeta in G;
      repeat (apply andb_prop in G as [G ?Y]) end.
    repeat match goal with
    | G : (_ <=? _) = true |- _ => apply Z.leb_le in G
    | G : (_ <? _) = true |- _ => apply Z.ltb_lt in G
    end. lia.
  - intros st' Hs Hch. match goal with G : match it_step x st with _ => _ end = true |- _ =>
      rewrite Hs in G;
      destruct (Z.eqb_spec (t_low st') (t_low st)); destruct (Z.eqb_spec (t_next st') (t_next st)); cbn [negb orb] in G; try lia;
      repeat (apply andb_prop in G as [G ?W]) end.
    all: repeat match goal with
      | G : (_ <=? _) = true |- _ => apply Z.leb_le in G
      | G : (_ <? _) = true |- _ => apply Z.ltb_lt in G
      end; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Res.
  Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z).
  Let cnt := cntA lf lens_ofs codes.
  Let mx := mxA lf lens_ofs codes.
  Let mn := mnA lf lens_ofs codes.
  Let rt := rootA lf lens_ofs codes bits.
  Let w1 := work1A lf lens_ofs codes wf.
  Let X := itm_ctx ty (lensA lf) lens_ofs nx rt mx.
  Let st0 := itm_st0 mn nx rt cnt (tblA cf) w1.
  Let R := resA ty lf lens_ofs codes nx bits cf wf.

  Lemma res_phases : R =
    (if mx =? 0 then (0, arr_set (arr_set (tblA cf) nx (code_pack 64 1 0)) (nx + 1) (code_pack 64 1 0), nx + 2, 1, workA wf)
     else if itm_reject ty mx (it_left_check cnt) then (-1, tblA cf, nx, bits, workA wf)
     else if it_not_enough ty (itm_used rt) then (1, tblA cf, nx, bits, w1)
     else match it_loop X codes st0 with
          | inr st => (1, t_tbl st, nx, bits, t_work st)
          | inl st => (0, (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0) else t_tbl st),
                       nx + t_used st, rt, t_work st)
          end).
  Proof using.
    unfold R, resA. rewrite inflate_table_phases. cbv zeta.
    fold cnt. unfold mxA in mx. fold mx. unfold mnA in mn. fold mn. unfold rootA in rt. fold rt.
    unfold work1A, offsA in w1. fold w1. fold X. fold st0. reflexivity.
  Qed.
End Res.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Ltac destr_conj H :=
  lazymatch type of H with
  | _ /\ _ => let H1 := fresh "F" in destruct H as [H1 H]; destr_conj H1; destr_conj H
  | _ => idtac
  end.
Ltac split_conj := repeat match goal with |- _ /\ _ => split end.
Ltac zkeys := cbv [kRA kSP kGP kTP kT0 kT1 kT2 kS0 kS1 kA0 kA1 kA2 kA3 kA4 kA5 kA6 kA7
                   kS2 kS3 kS4 kS5 kS6 kS7 kS8 kS9 kS10 kS11 kT3 kT4 kT5 kT6
                   o_strm o_mode o_last o_wrap o_havedict o_flags o_dmax o_check o_total o_head o_wbits
                   o_wsize o_whave o_wnext o_window o_hold o_bits o_length o_offset o_extra o_lencode
                   o_distcode o_lenbits o_distbits o_ncode o_nlen o_ndist o_shave o_next o_lens o_work
                   o_codes o_sane o_back o_was STATE_SIZE N_LENS N_WORK N_CODES WIN_SIZE
                   ORDER_ADDR LENFIX_ADDR DISTFIX_ADDR LBASE_ADDR LEXT_ADDR DBASE_ADDR DEXT_ADDR JTAB_ADDR MOD31_ADDR
                   FRA ROM_LO_ALL] in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac zregv := cbv [zget_l kRA kSP kGP kTP kT0 kT1 kT2 kS0 kS1 kA0 kA1 kA2 kA3 kA4 kA5 kA6 kA7
                  kS2 kS3 kS4 kS5 kS6 kS7 kS8 kS9 kS10 kS11 kT3 kT4 kT5 kT6];
             cbn [alookup Pos.eqb]; rewrite ?zget_zupd; cbv [zget_l]; cbn [alookup Pos.eqb];
             zrefold_getl; zbase.
Ltac zreg := zregv; first [ reflexivity | assumption | OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ITac.zarith_goal; lia ].
Ltac hyp := lazymatch goal with |- ?G => match goal with Hh : G |- _ => exact Hh end end.
End S_It0.

Module S_It1.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.Inftrees OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.InftreesCoverage OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.ItableModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.I9S.Base.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ZTac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ZArr OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ZArr4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ISpecs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.ITac.
Import S_It0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac zmem_transport_loop_S_It3 M a bs :=
  repeat match goal with
  | H : mem_arr ?k ?segs M ?base ?n ?f |- _ =>
      first [ apply (mem_arr_frame segs k M base n f a bs) in H; [|unfold zdisj; zlen_norm; zlia]
            | idtac "WARNING: mem_arr fact dropped at store" a base; clear H ]
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 8;
      first [ apply (mem_u64_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 4;
      first [ apply (mem_u32_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 2;
      first [ apply (mem_u16_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 1;
      first [ apply (mem_u8_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      zrng_ensure a' (Z.of_nat (length bs'));
      first [ apply (mem_is_frame segs M a bs a' bs') in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_frame segs M a bs a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_frame M a bs) in H; [| zlia | zlen_norm; zlia | unfold ROM_LO, ROM_HI; zdisj_tac]
            | idtac "WARNING: rom_ok dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable ?Fr ?lo ?hi |- _ =>
      first [ apply (HS M a bs) in H; [|zlia|zlen_norm; zlia]
            | idtac "WARNING: framed fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable2 ?Fr _ _ _ _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; zlia]
            | idtac "WARNING: framed2 fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stableL ?Fr _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; in_some_tac]
            | idtac "WARNING: framedL fact dropped at store" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac zmem_transport M a bs ::=
  zxfer_pre a bs;
  zmem_transport_loop_S_It3 M a bs;
  zxfer_post a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

Definition A_ITABLE : Z := 95788.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mem_arr2_zero16 : forall M a,
  0 <= a -> a + 32 <= two64 ->
  mem_u64 R_segs M a 0 -> mem_u64 R_segs M (a + 8) 0 -> mem_u64 R_segs M (a + 16) 0 -> mem_u64 R_segs M (a + 24) 0 ->
  mem_arr 2 R_segs M a 16 (fun _ => 0).
Proof.
  intros M a Ha Ha2 H0 H1 H2 H3.
  apply mem_arr_of_elems; [lia | lia | lia | lia |].
  intros i Hi. change (Z.to_nat 2) with 2%nat.
  assert (E : forall b j, mem_u64 R_segs M b 0 -> 0 <= j < 4 -> mem_is R_segs M (b + 2 * j) (Z_to_le_bytes 2 0)).
  { intros b j Hb Hj. unfold mem_u64 in Hb.
    pose proof (mem_is_sub R_segs M b (Z_to_le_bytes 8 0) (2 * j) 2 Hb ltac:(lia) ltac:(cbn; lia)) as X.
    unfold mem_is. cbn [length Z_to_le_bytes]. rewrite X.
    assert (J : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
    destruct J as [-> | [-> | [-> | ->]]]; reflexivity. }
  assert (C : i < 4 \/ (4 <= i < 8) \/ (8 <= i < 12) \/ 12 <= i) by lia.
  destruct C as [C | [C | [C | C]]].
  - apply (E a i H0). lia.
  - replace (a + 2 * i) with (a + 8 + 2 * (i - 4)) by lia. apply (E (a + 8) (i - 4) H1). lia.
  - replace (a + 2 * i) with (a + 16 + 2 * (i - 8)) by lia. apply (E (a + 16) (i - 8) H2). lia.
  - replace (a + 2 * i) with (a + 24 + 2 * (i - 12)) by lia. apply (E (a + 24) (i - 12) H3). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Prologue.

Lemma it_prologue_s : forall Rb l M MD T (sp v1 v4 v5 v8 v9 v10 v11 v12 v13 v14 v15 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  m_halted MD = None ->
  zget_l Rb l kSP = sp -> zget_l Rb l kRA = v1 -> zget_l Rb l kGP = v4 -> zget_l Rb l kTP = v5 ->
  zget_l Rb l kS0 = v8 -> zget_l Rb l kS1 = v9 ->
  zget_l Rb l kA0 = v10 -> zget_l Rb l kA1 = v11 -> zget_l Rb l kA2 = v12 -> zget_l Rb l kA3 = v13 ->
  zget_l Rb l kA4 = v14 -> zget_l Rb l kA5 = v15 ->
  zget_l Rb l kS2 = v18 -> zget_l Rb l kS3 = v19 ->
  zget_l Rb l kS4 = v20 -> zget_l Rb l kS5 = v21 -> zget_l Rb l kS6 = v22 -> zget_l Rb l kS7 = v23 ->
  zget_l Rb l kS8 = v24 -> zget_l Rb l kS9 = v25 -> zget_l Rb l kS10 = v26 -> zget_l Rb l kS11 = v27 ->
  192 <= sp -> sp <= 140737488355328 ->   (* [comment removed for export] *)
  mem_wr R_segs M (sp - 192) 192 ->
  (forall R' M',
     zget_l R' [] kSP = sp + -192 -> zget_l R' [] kGP = v4 -> zget_l R' [] kTP = v5 ->
     zget_l R' [] kA0 = v10 -> zget_l R' [] kA1 = v11 -> zget_l R' [] kA2 = v12 -> zget_l R' [] kA3 = v13 ->
     zget_l R' [] kA4 = v14 -> zget_l R' [] kA5 = v15 ->
     mpost R_segs M M' (sp + -192) sp 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_u64 R_segs M' (sp + -8) v1 -> mem_u64 R_segs M' (sp + -16) v8 -> mem_u64 R_segs M' (sp + -24) v9 ->
     mem_u64 R_segs M' (sp + -32) v18 -> mem_u64 R_segs M' (sp + -40) v19 -> mem_u64 R_segs M' (sp + -48) v20 ->
     mem_u64 R_segs M' (sp + -56) v21 -> mem_u64 R_segs M' (sp + -64) v22 -> mem_u64 R_segs M' (sp + -72) v23 ->
     mem_u64 R_segs M' (sp + -80) v24 -> mem_u64 R_segs M' (sp + -88) v25 -> mem_u64 R_segs M' (sp + -96) v26 ->
     mem_u64 R_segs M' (sp + -104) v27 ->
     mem_arr 2 R_segs M' (sp + -136) 16 (fun _ => 0) ->
     realizes R_segs (zcfg R_segs 95860 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs 95788 (zupd Rb l) M MD) T.
Proof using.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#1_Ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g01S<S10g002]S11O1g01SiS12g00>=g01TIS13Q11O2S14!sE$TnS15g01VQg01WGQ11!s%bg00;mS16g01XkS17g01YMS18g01Z0S19g00F1S1:Q!s%1g007@S1;O1O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1B!u0$ZNfG!s/$[ES1CQ1BO1O3Q16!tR$1[gS1DfKfJg01]NS1EO3fF!sF'Q1DfLfKg01_2!s>3MfLg01`VS1F!sA3NfMg01b:S1G!sA3OfNg01c^!s>3PfOg01eB!s>3QfPg01ffS1H!sA3RfQg01hJS1I!sA3SfRg01inS1J!sA3TfSg01kRS1K!sA3UfTg01m6S1L!sA3VfUg01nZS1M!sA3WfVg020>!s>3XfWg021b!s>3YfXg023!vS4ZfYg024j!s>3[fZg026N!s>3\f[g028!w^4]f\g029V!s>3^f]g02;:!s>3_f^g02<!wX4`f_g02>C!s>%g02?hS1Ng006bS1OQ!zW7FVS1PQ!zZ'QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1Wf\O2Q1Nf]Q!st7!s%~!s%3!|>$XO1S1YO1S1ZO1!s$mS1[O1S1\O2g02@DS1]g02AjS1^fag00C_S1_f^Q1WO2Q1WO4Q10Q11O1Q15!wP,1g02C\S1`Q14O1S1aQ1EO3g000MS1bfag02D<S1cQ!vx%dO2S1e!x9/2Q1aQ!}]$`!s=/3!s=$G!s=34!s=$HO3f^!s=/5!s=$I!s=36!s=$J!s=37!s=$K!s=38!s=$L!s=39!s=$M!s=%g02DZS1fQ1^fmf9Q1bfjQ1dO2fjg00?=S1gQ1gO7Q1]Q1^f:Q1_fk!va,g02F@S1hQ1^f;Q1bflQ1cQ!#5{$iO2fkO4Q!sD%<Q1bfm!sD$>O1S1jO2fi!sD+=Q1bfn!sD$!z~$k!sD0>Q1bfo!sD$?O1S1lO2fc!sD+?Q1bfp!sD$!y}+P!s+$!|&&mO1S1nO1S1oO1S1pO1S1q!si0@Q1bfq!si$!|H$r!sD0AQ1bfr!t/4!}3,sO1S1tO1S1uO1S1vO1S1w!si0BQ1bfs!si$!{h$x!sD0CQ1bft!t/4<O1S1yO1S1zO1S1{O1S1|O1S1}!sd0DQ1bfu!sd'!uT$~O1S20!sL0EQ1bfv!t24mO1S21O1S22O1S23O1S24O1S25!sd0FQ1bfw!sd$UO1S26!sD0GQ1bfx!t&4QO1S27O1S28!vF$29O1S2:!sa%g02Gg!#4<&!vf%2;Q1^fHQ1bfy!ss4=!~D+2<O1S2=O2!sd$>O1S2>!{A$gpB0000O6g02INS2?Q1^g02K6S2@p,2fxQ1^!#5V,P!s+'P!s2':!s2-PQ!v5%AO1S2B!tK,CO1S2DO1S2E!s7%F!sB'g02L[S2GfJQ1aO2fIf|O6f{O3pB1000!s+~!s+Xi202M'pB1120i212R!s2%1g02N@Q1^fcQ1bf`!~k$S2Hf`Q!~i$!w0$`g02OmS2IO1Q12Q2I!ut$PYQ11f1O2S2Jg02Q7S2KQ!#Cw$2QUS2Lg02R9S2M!s;'RdS2Ng02SCS2OQ2Og02ScS2Pg02TCS2QQ!sQ&Q2NQ!sG$Q!sB%gS2RQ11g02URS2S!ta$WO2S2Tg02V5S2Ug02V\!s>$;O2S2V!z-$W?S2WO7S2XQ1CQ2OO1Q!t29Q!t,$Q!t$&gO2S2YQ!s{$W_S2Z!sB$V!sE'dO2O3S2[O4Q2WO7O8g02XB!s},PO2S2\g02Xdf0f2g01EDS2]g00;MS2^g02YVS2_O2Q16Q!s6$Z6f0f2O2Q2_O3dg02Zb!tW%f1O3O4S2`i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!sr$NQ1Wf0O2S2a!s3$gQ1bf!uD&2!y=+125f0faf4O2i267__arith!s{$6g02[AS2b!wO%[_Q2;!|k$@O1S2cO2S2d!t8%faf0O2i271z!tO$7!yY%Q!yT/Q2JQ!yC&Q2L!wZ9!wq@VQ2U!wX'\O2!wS&S2e!xYJV!xN%\<!xg,2;O2Q1AO3S2f!xK+Q2\Q2`!w>%!w2%!w%%!vy/f0!tR$S2gQ1Nf1Q2d!vq63O!sf%6!#BpZ[O1!s$ES2hg02\_S2iO6!w;3g02^HS2j!v3&!wE'!vF@Y!w-$Y!v-&!v+;!yi'gO2f0!u]&!y@$Q!y''Q1gf0O2!y#'!x|3!tbVf!tbI2d!tb/hQ2iO6O:g02^fQ15Q!#A@$df0Q1efa!u;&7i281M!tz$8Q!#5a+O5g02`Q!sW$!sU/6g02b<S2k!sw,ef0Q1bfb!#B9$b!s~,91X!s~$9fdO2Q2GfgffO2!#Ep'!vS%1DfhfgQ1uO3!s5$6Q11f0fOO3!v^%f7g02ccS2lQ2GfhfgO2Q1uO2S2mg02eHS2n!sg+O6!#D8%2mfNO3!t0,ifhQ1PQ!#=G$o!t81Q!t8+9Q!t3%ifhO2Q2oO2S2pQ2n!se$2o!t-/pfP!t-/jfiQ28!s~1S!s~+;!s~&jfiO2Q28O2S2qQ2n!s]+!s~,qfR!s~/kfjQ1PQ1RO1S2r!t-1U!t-+=!t-&kfjO2Q2rO2S2sQ2n!se$2r!t-/sfT!t-/lfkQ1S!s~1W!s~+?!s~&lfkO2Q1SO2S2tQ2n!s]+!s~,tfV!s~/mflQ2A!s~1Y!s~+A!s~&mflO2Q2AO2S2uQ2n!s]+!s~,ufX!s~/nfmQ22!s~1[!s~+C!s~&nfmO2Q22O2S2vQ2n!s]+!s~,vfZ!s~/ofn!w-$nO1S2w!t-1]!t-+E!t-&ofnO2Q2wO2S2xQ2n!se$2w!t-/xf\!t-/pfoQ1!z62_!s~+G!s~&pfoO2Q1!z6$yQ2n!s]+!s~,yf^!s~/qfp!u-$yO1S2z!t-1a!t-+I!t-&qfpO2Q2zO2S2{Q2n!se$2z!t-/{f`!t-/rfqQ1>!s~1c!s~+K!s~&rfqO2Q1>O2S2|Q2n!s]+!s~,|fb!s~/sfr!u-$sO1S2}!t-1e!t-+M!t-&sfrO2Q2}O2S2~Q2n!se$2}!t-/~fd!t-/tfsQ1t!s~1g!s~+O!s~&tfsO2Q1tO2S30Q2n!s]+!s~+30ff!s~/uftQ27!s~1i!s~+Q!s~&uftO2Q27O2S31Q2n!s]+!s~,1fh!s~/vfuQ1R!s~1k!s~+S!s~&vfuO2Q1RO2S32Q2n!s]+!s~,2fj!s~/wfvQ21!s~1m!s~+U!s~&wfvO2Q21O2S33Q2n!s]+!s~,3fl!s~/xfwQ1n!s~1o!s~+W!s~&xfwO2Q1nO2S34Q2n!s]+!s~,4fn!s~/yfxQ1y!s~1q!s~+Y!s~&yfxO2Q1yO2S35Q2n!s]+!s~,5fp!s~/zfyQ1m!s~1s!s~+[!s~&zfyO2Q1mO2S36Q2n!s]+!s~,6fr!s~/{fzQ1<!s~1u!s~+]!s~&{fzO2Q1<O2S37Q2n!s]+!s~,7ft!s~/|f{Q1!#PJ%!t'0w!t'+_!t'&|f{O2!sS+2S38Q2n!sg1!t5,8fv!t5/}f|Q!#UA&!t50y!t5+a!t5&}f|O2!sS+2S39Q2n!sg1!t5,9fxO3g02g2!#QQ8!#QT':Q2CO1O1S3:!#C`/3;fFQ1af|f{fzg02h[S3<Q19!#Xr$3=!su$!#R91:!s27:!s>F!sD-2}O1S3>!tX/?!s,%@O1!s$KS3Ag02i>S3Bg02iZS3CQ3=Q3AO2d!v5$j=Q!uD&mO1S3DQ2;Q3BQ3CQ!s2$!sM$S3EQ3E!sN'RO1S3FQ1OQ3@O1S3G!sV'FQ3G!s}+ig02l]g02nQfc!xT%fyQ11Q2?Q1^Q!#V#-bQ3!#L@$<O1S3H!#B}$Gg030ES3IQ14g00>]S3JQ1!y/%!xS%Q1bf0!#S<$3KO4Q1aO3O2!y3$!#Ud%0127g030eS3L!xk6!w2'3:O1S3MO1S3N!vV,OfFQ!tL$Q!tG7y!tG&P!tG&!y4%Q3<Q!y#6!x^5P!s%-!sG5PQ1~O1!s$MS3Q!wJ'=Q3Q!wJ$!ww&3D!t\$;O1!xD,!s7&!sM&<Q!x;%!tJ%!#Yx&S3R!xE-R!sR%!un%iO2S3Sg032Jg034>g0362!xR'Q3S!}r-Q1bfz!sX&T!wX'Q2]!sO%O2S3U!xm$P!t1$g037fS3V!v{$Q3RQ1i!sR&1b!s8%O2O2O5O6g039US3WQ1^f|Q1_fy!#W>$3XQ1WQ!tk$;GS3YQ!s%7g03;f!va5ZfJ!t9$!#S6=!#M3=g03<E!{E$VQ2TO3S3[Q2UQ!#Wj2iO2O3S3\!#MYA!vG$!#V>'_f0!uU&]!{Z&!vo$^O2!#RE'zO1!#V'&3<hS3_!s_$b!v%%=SS3`Q3ZO1S3aO2S3b!sA$X!s{&cO2S3d!sW+!xz$=O1S3eO2S3fQ3c!wa$>3S3!#]'$!td%1f0i2:1x!tz$:!s9%!v#%>XQ1Nf1f0O2O1i2;1y!sJ$;!sP%S3hQ3bQ3fg03?6S3i!sz'!s%/b!t-$!t%'!s19!#9/$1!y9%g03?\!tP+@?Q1b!tP&4O2i2<1m!s]$<i2=1n!s1$=S3jQ3S!s%$UQ3aQ3eg03@cg03AHS3k!t\,3`Q3`!tT:3k!{5'`f0O1!#So%:Q3ZQ3e!sA'eO2O<S3lOBQ3cQ3c!s>'cO2O<Q!z3]!yu&3\!yu&!wx%mO3S3n!z<,3[!zP&o!z4PbQ3^!sx&p!s4$]!yF&q!z67O4Q3deO9!#88%xQ!#88:OQ!#80'!#6]=z!#^_$!#7{&g03AgS3rf}g03CMS3sQ3TO1S3tg03E1S3uQ3Zf0O2S3vO3!#8O0!v~C!#^C9!#]f,!sH:!#cc'g03EnS3w!sM8!s=:!#Y_E!#3+'S3x!sVA3\g03FRS3y!#_8&hO2S3z!#_3&7!seB!yC$!sU+S3{O7O8!#_iBS3|!t9$g!#cj%1O2S3}g03G9S3~Q3~!#cu+2!#4`$40!x8$GTS41Q40!tt$O2!z'&40!z'$!s;&!#jd1125S42f0fzfLfMO3!#5B'H0S43!}y$`g03IUS44Q18Q19!#o-%S45Q!y3%xO2O2O1O2S46eQ46g03J5S47Q1^f}Q3T!sM&yO2S48Q1_fz!{U%49Q1WfK!#w?&Q3rf}Q3tQ48O3Q!sC$O4fJf~Q1bf{!u^&:!ss&zO2S4;fIp-0!zDAg03KaS4<!yXm[!yX0!xnG2V!yE+g03LE!sW7f3O6S4=!#3IBi2>4__p!#i}$>!ut%g03LiS4>!y/&3KQ3^!xk%3pf0O2O2f1!#3_&!s+$>f0!y[0|!v{&?!yI,?!yI%1g!se$|!#fg&O5Q!#aI,p+01@!#?q$|!#aL$|!#aL&!tn$8Q3rf~Q3sQ4:O1Q4;!#3w%MCS4@!sf'Q4?f{!#3PY!#ok+3x!#iNF!#m?1!uk$A!#iO3}fP!#iO+!#58a3{!tfHg!w>'A!}a,!td4O!wL+6!#zS$Q3r!va%3sQ4?O1!|&&{O2O3!vu$O4!sI&AQ3sQ1bf}!#A^$!sP'|O2S4BO3Q1BQ17Q45O1!tD%S4CQ!#IO7PQ!#I?,4DfK!#9`=~!#I?$4E!#I?&0!tY$!u%&!#IEI:!#IE?!s%'2w!t_%FO1S4G!#EX2!s$=S4H!#IU+4H!#IU13e!#IP+3e!#IK424!sj%I!#IF+4I!#IF'~Q1jO2S4Jg03O1g03Peg03RYfh!#IF%4!#G<$!#IF'!v7%!s[%K!#II14JO2S4L!y:$E!t4$Q3V!w$$Q4IQ1j!#ID/4I!#ID&Q!#I?$0Q1_f~!#6t%MQ1WQ4JQ3Zf3Q!#AX]!#HU8jO2O3S4N!#AGN!#HK'!uq$O!#A;+!v0$!#A>&Q!#HI'4JQ3aO2S4P!s4$M!uO&QO2S4R!sJ-eO2S4SQ4QO2Q!#H/2!#EF&NQ3hQ4PQ4SQ!#GV^3jQ4J!s%$L!#Fo$Q3lOBQ4QQ4Q!x1'Q!#Ejh4NQ3mO3S4TQ2UQ!#EQS4O!v7&UQ!#EF-!w10O4Q4R!#EI+zQ!#EI94D!#EI'L!~g=!{>&!#EL-Q3rf1Q3sQ4KO1Q3vO3p+01BO6p+01A!#E6~!#E60Q!#E1s!{`+S4V!sVA4NQ3yQ!#DyK!x]&!#Dy'4W!#DyG4X!tj$gQ3}Q!#Dj4!}#$YO2Q41Q4Y!#De1Y!#DeBZ!yM&fQfR!#Dh&Q43!}2$`Q44Q45Q4;!#DJ&[eQ4[Q3|Q42!#8X%fR!#v<$!s^'!yA+iO2!zc&\eQ4\g03TMS4]Q1^f2!sL&A!u3&^Q4B!s9,iO2S4_!tc%3g03V:S4`Q4^!t^-BO2O1Q4_Q3ef1f0g03WgS4a!sz'Q3eQ1i!#Pp%2^g03YOS4bg00?[S4c!~n$j!tk&d!tx%!s<&i!s<&e!#5[$2O2O6O7O8!#=B'f2!{X$^O1Q4BO3Q!tw&O4Q!#GR$!uw'B!uQ&f!#=<%}O2S4gQ1_!sC&WO2S4hQ1Wf6!#Gb-3!t+$fO1Q4gO3Q!sH$O4fQf4!s~&C!s~&i!s~&~O2S4jf6!#GjCQ!#Ges!#8n,!{ZE!#Ge,Q!#GHD!#G@-Q!#G;-4O!{A%4U!#G;Fp+01D!vO&k!{z,k!#G>-!sJ$!#GA<G!#=l'DQ1d!sU&!#GG44!w~$iO1Q4jO3O2Q4@Q1^f5Q4k!{u&!#GBa4V!#GBU!uo$l!#E\2p+01EfW!#GEk4W!#GEPl!#GE:!tg%V!#GH5f5!v~$k!#Fs&!}&%2O3!v~'O4Q3rf6!#GH$!sn$!}w%!sV-AO2S4mO3Q!#G=:!#G@$MO1S4n!#E2+ofR!#;\@F!#GH%p!#GH/H!yS$!#igN:!#GH<PQ4FO1!s$MS4q!#G8,q!#ig5yO1S4r!#G@+4r!#G@14GO1S4s!#G;,s!#G;&!uk&kO2S4tg03Ylg03[`g03]Tfo!#G>&t!vH$!#G>/G!s[&u!#G>2tO2S4v!y3$p!t7$Q3V!vy'Q4sQ1k!#GA0s!#GA5!sV&WO2S4wQ1WQ4t!#GDyk!#GD$x!#GDW!uw$y!#C90G!#GD5t!#GD%z!s4$w!uO&{O2S4|!sJ-eO2S4}Q4{!#GDCzQ4}!#GDct!s%$v!#GD/{Q4{!x7'{!#GDix!#GD%~!#GDXy!v7%50!#GD3G!#GD-|!#GD'!~~$Q!#GG:o!#GG'S!~iAG!#GG:u!#GG,I!#GG$H!#GG~!#GG~Q2UQ!{c+S5!x?B4x!#GGP~!#GG052!#GGG5!wS$!#GG:kO2S54!#GG$54!#GG054!#GGA5!yP'fX!$:u$!#GG't!#Eg,m!#GG%56eQ56Q4XQ!#H#&HfYfZ!#GG4GQ1j!#GG&57eQ57Q!#GB0H!u-&8!#:`+CO2S59!sF,jO2S5:p+01Df3Q4`Q58!ta,59O2O1Q5:!#GJ%Q!#GE$HQ1kQ3e!#GK%2]Q2^Q4b!#F}&!#AP$S5;!tl%4cQ4d!#5G$!#G0:58O1Q59O3Q!tX&O4!u?&!u`'I!u?&<!u?,DO2S5=!sF,iO2S5>!vL%7!u?$<!u?-=O2O1S5?Q5>Q3ef2f8!uB&I!uB'i!uB35;!#IL'4e!u7<3!u7$<O1Q5=O3Q!tP&!#IA'!#HA&J!u7&@!u7,EO2S5A!#9l%J!#7C$5BQ1Wf7!#ID-4!t/$@O1Q5AO3Q!sH$O4fYf5!t%&K!t%&C!t%,FO2S5Df7!#IG~!#IG:x!#IGH~!#IGny!}A%50!#IGJL!vR&E!}z,E!#IG2L!#IG<O!#?u'L!#IG'L!#IG45!x%$CO1Q5D!#IG,6Q5Ep!}u%!#IGa51!#IGU!uo$F!#G^6Mf_!#IGk52!#IGO5F!#IG>Mf^!#IG66!v~$E!#Ho-GO2S5GO3!w%'!#IJ$7!#IJ+M!~$%!sY-HO2S5H!#IJ=PQ!#IB,5IfZ!#=W@N!#IB$5J!#IB/P!yN$!#idN!#IB=!s5$23O1!s$OS5K!#IG+5K!#IG5zO1S5L!#IG+5L!$4-5~!sr%M!#IL+5M!#IL-NQ1lO2S5Ng03_Hg03a<g03c0fw!#IL%5!$-D$!#IL/O!s[&O!#IL15NO2S5P!y8$J!t7$!#IL%NQ1dQ5MQ1l!#IL/5M!#IL9N!#6^%QQ1WQ5N!#ILylO2O3S5R!#ILW!uw$S!#EA0O!#IL45N!#IL$5T!s4$Q!uO&UO2S5V!sJ-eO2S5WQ5U!#ILB5TQ5W!#ILb5N!s%$P!#IL-5UQ5U!x7'U!#ILh5R!#IL$5X!#ILW5S!v7&Y!#IL3O!#IL,5V!#IL/BQ!#IL95I!#IL'[!~sAO!#IL95O!#IL,Q!#IL$P!#IL~!#IL~Q2UQ!{c+S5Z!sVA5R!#ILO!x`&!#IL+[!#ILH\Q!#IL=!}&$]!#IL%]!#IL1]!#ILB^!yP&f`!$Y3$!#Hl&5N!#EP+!#9]'BO!$/C&5_eQ5_Q53Q!#J6&Pfafb!#IV4OQ1k!#IV'`eQ5`!#IV1P!u8&aQ!#G0'P!#=w%!#DI$!#II%aQ5?Q5b!#I<0PQ1lQ3e!#F~%!#I<2!#_G$S5c!tR%!#G6%l!#I<>a!#G''!tK%!#I<3Q!t}&dQ5A!s9,jO2S5ep+01Mf8!t}$d!#I/,A!#KH$e!#I+$9!u2&Q!u2'!#KH35c!#K=/l!#I+>d!#G{'!tM%!u#+!#I+&R!u#&fQ5D!s9,iO2S5g!tU$!u#&f!u#-D!u#%gQ3ef3fA!u#&R!u#'i!u#7!#K,,!u#:!#I|$f!#Dy%Q!tM&!#K,'!#J&&S!u#&hQ5G!#;@%S!#8o%iQ1Wf8!#Jx-!#Eu$hO1Q!#Ah$i!#Jx$bf6!st&T!st&jQ5Hf8!#Jk~!#Jk9!#<8,!~yE!#Jki5S!#Jk%Y!#JkJU!vE&!#m4+5!#m43U!#Jk<X!#A<'U!#Jk'U!#Jk4!#Fk$jO1Q5H!#Jk,7Q5kp!#Q~$!#JkbZ!#JkU!uo$!#m47Vfh!#Jkl[!#JkP!#m4?Vfg!#Jk67!v~$!#m4/IO2O3!v~'!#Jh$8!#Jh+V!}c%!sV-JO2S5!#m4A!s%'2DO1S5nO1S5oO1S5p!#Hu+qfc!#?3@W!#K$%r!#K$/Y!yc$!$X,lPQ1{O1!s$OS5s!#K$,s!#K$42zO1S5t!#K$,t!$X071:!sQ$!s|'u!#K2,u!#K2-WQ1qO2S5vg03ddg03fXg03hLp+01A!#K5&v!v_$!#K5/X!s^&w!#K52vO2S5x!yZ$r!t:$!#K5%WQ1dQ5uQ1q!#K50u!#K59W!#6s%yQ1WQ5v!#K5yq!#K5$z!#K5W!uw${!#G&0X!#K55v!#K5%|!s4$!$Zc%5}O2S5~!sJ-eO2S60Q5}!#K5C|Q60!#K5cv!s%$x!#K5/}Q5}!x7'}!#K5iz!#K5$61!#K5X{!v7&2!#K53X!#K5-~!#K5/JQ!#K5:q!#K5'd!#3$@X!#K5:w!#K5,Z!#K5$Y!#K5~!#K5~Q2UQ!{c+S63!#>cAz!#K5O!x`&!t,,4!#K5G6!#:$&!#K57qO2S66!#K5$66!#K5066!#K5A67!yP&fifj!#K5/v!#EU,!#m[&68eQ68Q5\Q!#Km&Yfj!$xr$!#K'0XQ1l!#K'&69eQ69!#K'1Y!u-&:!#;/+LO2S6;!sF,lO2S6<p+01M!#K8$6:!ta,6;O2O1Q6<!#KE0YQ1qQ3e!#G>%!#KE2q!t_&=!tl%!#GN%q!#KE=6:O1Q6;O3Q!tX&!#KE3Z!u?&>!u?,MO2S6?!sF,kO2S6@p+01Uf9!u?$>!u?-?!u?%@!#KR$:!u?&Z!u?'!#M^36=!#MS/q!#KR=6>O1Q6?O3Q!tM&!#KR3[!u4&A!u4,NO2S6B!sF,jO2S6Cp+01W!u4&A!u4-!$:N$6C!#K_$C!u4&[!u4'j!u47!#M`,q!#K_=6AO1Q6BO3Q!tM&!u4+!#K_&\!u4&D!u4,OO2S6E!sF,iO2S6F!tb$!u4&D!u4-E!u4%FQ3ef4fK!u4&\!u4'i!u47!#Mm,!u4:5!u4$DO1Q6EO3Q!tM&!#Mm'!#Lw&]!u4&G!u4,PO2S6H!#>,%!$eM%6IQ1Wf9!#Mz-6!t/$GO1Q6HO3Q!sH$O4flf7!t%&^!t%&J!t%,QO2S6Kf9!#N/~!#N/:z!#N/G!#5s$!#N/j{!#5Z$62!#N/J_!vR&L!#6;+L!#N/2_!#N/<b!#D6'_!#N/'_!#N/47!x%$JO1Q6K!#N/,8Q6Lp!#U$$!#N/a63!#N/U!uo$M!#LF6`fr!#N/k64!#N/O6M!#N/>`fq!#N/68!v~$L!#MW-RO2O3!v~'!#N/$9!#N/+`!}}%!sV-SO2S6N!#qq?!#Mo,6Ofm!#Am@a!#Mo$6P!#Mo/c!yK$!$\WoP!#p{$6QO1S6RO1!s$MS6S!#Mz+6S!#q|5oO1S6T!#Mz+6T!#Mz5|!sr%U!#Mp+6U!#Mp-aQ1rO2S6Vg03j@g03l4g03mhp+01K!#Mp%6V!v`$!#Mp/b!s^&W!#Mp16VO2S6X!yC$P!t:$!#Mp%aQ1dQ6UQ1r!#Mp/6U!#Mp9a!#6i%YQ1WQ6V!#MpyrO2O3S6Z!#MpW!uw$[!#Ie0b!#Mp46V!#Mp$6\!s4$Y!uO&]O2S6^!sJ-eO2S6_Q6]!#MpB6\Q6_!#Mpb6V!s%$X!#Mp-6]Q6]!x7']!#Mph6Z!#Mp%`!#MpW6[!v7&a!#Mp3b!#Mp,6^!#Mp/!$vw$!#Mp56!${9+n!#3%@b!#Mp96W!#Mp,d!#Mp$c!#Mp~!#Mp~Q2UQ!{c+S6b!#>LAZ!#MpP`!#Mp1c!#MpHdQ!#Mp=!}&$e!#Mp%e!#Mp1e!#MpBf!yP&fsft!#M8-6V!#EX,N!#Mp&geQ6gQ65Q!#NP&cft!%Bd$!#Mp0bQ1q!#Mp'heQ6h!#Mp1c!u-&i!#:p+UO2S6j!sF,qO2S6kp+01V!#Mp%i!ta-!$Pl$6k!#Mp0cQ1rQ3e!#GA%!#Mp2r!t_&l!tl%!#GQ%r!#Mp>iO1Q6jO3Q!tX&!#Mp3d!u?&m!u?,VO2S6n!sF,lO2S6op+01Xf:!u?$m!u?-n!u?%o!#Mp$;!u?&d!u?'!#P136l!#O~/r!#Mp>mO1Q6nO3Q!tM&!#Mp3e!u4&p!u4,WO2S6q!sF,kO2S6rp+01`!u4&p!u4-!#?|$6r!#Mp$E!u4&e!u4'k!u47!#O~,r!#Mp>pO1Q6qO3Q!tM&!#Mp3f!u4&s!u4,XO2S6t!sF,jO2S6up!{H$!u4%s!u4-t!u4%u!#Mp$N!u4&f!u4'j!u47!#O~,r!#Mp>sO1Q6tO3Q!tM&!u4+!#Mp&g!u4&v!u4,YO2S6w!sF,iO2S6x!tb$!u4&!#X>,6w!u4%xQ3ef5fV!u4&g!u4'i!u47!#O~,!u4:!#Nu$vO1Q6wO3Q!tM&!#O~'!#N{&h!u4&y!u4,ZO2S6z!#@;%h!#=j%{Q1Wf:!#O~-!#J{$yO1Q6zO3Q!sH$O4fwf8!t%&i!t%&|!t%,[O2S6}f:!#O~~!#O~9!#A@,!#8%D!#O~i6[!#O~%a!#O~Jj!vR&~!#8I+~!#O~2j!#O~<m!#FD'j!#O~'j!#O~4!#K~$|O1Q6}!#O~,9Q6~p!#W9$!#O~bb!#O~UrO2S70!#N=6kf}!#O~lc!#O~O70!#O~>k!%2,,!#O~,9!v~$~!#ON-\!#O~$!v~%!#O~$:!#O~+k!}}%!sV-]O2S71!$e=B5oO1S72!#Mp'73fx!#D'@l!#P-$74!#P-/n!yS$!$e=k!#OvQ75!#Ov+75!#vr5wO1S76!#Ov+76!#Ov12<O1S77!#Oq+77!#Oq-lQ1wO2S78g03o\g041Pg043Dp+01V!#Oq%78!vK$!#Oq/m!s^&9!#Oq178O2S7:!y6$4!t:$!#Oq%lQ1dQ77Q1w!#Oq/77!#Oq9l!#6\$7;Q1WQ78!#OqywO2O3S7<!#OqW!uw$=!#Kf0m!#Oq478!#Oq$7>!s4$;!uO&?O2S7@!sJ-eO2S7AQ7?!#OqB7>Q7A!#Oqb78!s%$:!#Oq-7?Q7?!x7'?!#Oqh7<!#Oq$7B!#OqW7=!v7&C!#Oq3m!#Oq,7@!#Oq/!u8$!#Oq673!#Oq'y!~lAm!#Oq979!#Oq,o!#Oq$n!#Oq~!#Oq~Q2UQ!{c+S7D!sVA7<!#OqO!x`&!#Oq'7E!#OqG7FQ!#Oq=!}&$G!#Oq$7G!#Oq07G!#OqA7H!yP&f~p+01@!#O<-7!$c`,71!#Ot%7IeQ7IQ6dQ!#PT&n!s_$p!%3F&!#Oz0mQ1r!#Oz&7JeQ7J!#Oz1n!u7&K!#:l+_O2S7L!sF,rO2S7Mp+01`!#Oz$7K!tg-LO2O1Q7M!#Oz0nQ1wQ3!#KY&!#Oz2w!t_&N!tl%!#GM%w!#Oz=7KO1Q7LO3Q!tX&!#Oz3o!u?&O!u?,`O2S7P!sF,qO2S7Qp+01bf;!u?$O!u?-P!u?%Q!#Oz$<!u?&o!u?'!#R;37N!#R0/w!#Oz=7OO1Q7PO3Q!tM&!#Oz22!#7b&R!u4,aO2S7S!sF,lO2S7Tp+01d!u4&R!u4-S!u4%T!#Oz$G!u4%!s}$!#R087N!#R0/w!#Oz=7RO1Q7SO3Q!tM&!#Oz22!#:U$S7U!u4,bO2S7V!sF,kO2S7Wp+01l!u4&U!u4-V!u4%W!#Oz$Q!u4&1!u4'k!u47!#R0,w!#Oz=7UO1Q7VO3Q!tM&!#Oz22!}z'X!u4,cO2S7Y!sF,jO2S7!s@$n!u4&X!u4-Y!u4%Z!#Oz$Z!u4&2!u4'j!u47!#R0,w!#Oz=7XO1Q7YO3Q!tM&!u4+!#Oz%23!u4&[!u4,dO2S7\!sF,iO2S7]!tb$!u4&[!u4-\!u4%]Q3ef6fb!u4&3!u4'i!u47!#R0,!u4:7!u4$[O1Q7\O3Q!tM&!#R0'!#Q,%24!u4&^!u4,!~x$_!#BR$24!#@%%`Q1Wf;!#R0-8!t/$^O1Q7_O3Q!sH$O4p+0!&RD$!t+$5!t+&a!t+,fO2S7bf;!#R3~!#R39!#CZ,!#:CD!#R3i7=!#:&$7C!#R3I26!vR&c!#:c+c!#R3126!#R3;29!#H^&26!#R3&26!#R349!x+$aO1Q7b!#R3,:Q7cp!#YF$!#R3a7D!#R3U!uo$d!#PJ527p!$GV$!#<N%!#B3b7E!#R6Pd!#R6=!tj%I!#R96:!w+$c!#Qa-gO2O3!w+'!#R9$;!#R9'27!~-%!sV-hO2S7e!#{9?!#R1-fp+01E!#FF?28!#R4%g!#R4-2:!yT$!$n/n6QO1!s$OS7h!#R9,h!#R952O1S7i!#R9,i!#{12XO1S7j!#R9,j!#R9,28Q1xO2S7kg0458g046lg048`p+01b!#R9&!%s+$!#R9-29!s^&l!#R92kO2S7m!y9$g!t:$!#R9$!w%$Q7jQ1x!#R90!%Hn$!#R9328!#6e%nQ1WQ7k!#R9yx!#R9$o!#R9W!uw$p!#N-/29!#R95k!#R9%q!s4$n!uO&rO2S7s!sJ-eO2S7tQ7r!#R9CqQ7t!#R9ck!s%$m!#R9/rQ7!$#k&7r!#R9io!#R9%u!#R9Xp!v7&v!#R92!w1,O4Q7s!#R9/hQ!#R9:f!#R9&p+01F!~tA9!#R<:l!#R<+2;O6p+02:!#R<~!#R<~Q2UQ!{f+S7w!#>HAo!#R<Pu!#R<1x!#R<H!&5Y$!#R<9!},$z!#R<%z!#R<1z!#R<B{!yS&p+01Kp+01L!#R?/k!#E],e!#R?&|eQ7|Q7FQ!#Rz%2:!s_$p+01M!#R?329Q1w!#R?'}eQ7}!#R?02:!u:&~!#:r+jO2S80!sF,wO2S8!{1$k!#R?%~!tg,80O2O1Q81!#R?/!s}$Q3e!#GL%!#R?2x!t_%8!#Jy$!#G\&xO!#R?=~O1Q80O3Q!tX&!#R?22;!u?%83!u?,kO2S84!sF,rO2S85p+01mf<Q4`Q83!u?-4!u?%5!#R?$=!u?&;!u?'!#TX382!#TM/!u4:3Q3sQ83O1Q84O3Q!tM&!#R?3<!u4&6!u4,lO2S87!sF,qO2S88p+01o!u4&6!u4-7!u4%8!#R?$I!u4&<!u4'q!u47!#TM,!u4:4!u4$6O1Q87O3Q!tM&!#R?3!sg%S89!u4,mO2S8:!sF,!uD$;p+021!u4&9!u4-:!u4%;!#R?$T!u4&=!u4'l!u47!#TM,!u4:5!u4$9O1Q8:O3Q!tM&!#R?3>!u4&!%?4,nO2S8=!sF,!y`$>p+029!u4&!%?4,8=!u4%>!#R?$^!u4&>!u4'k!u47!#TM,!u4:6!u4$<O1Q8=O3Q!tM&!#R?3?!u4&?!u4,oO2S8@!sF,!~/$A!{4$!u4&?!u4-@!u4%A!#R?$g!u4&?!u4'j!u47!#TM,!u4:7!u4$?O1Q8@O3Q!tM&!u4+!#R?&@!u4&B!u4+20O2S8C!sF,iO2S8D!tb$!u4&B!u4-C!u4%DQ3ef7fo!u4&@!u4'i!u47!#TM,!u4:8!u4$BO1Q8CO3Q!tM&!#TM'!#SG&A!u4&E!u4,1O2S8F!#Df%A!#B=$8GQ1Wf<!#TM-9!t/$EO1Q8FO3Q!sH$!#TM$Qf!|D'B!t+&H!t+,2O2S8If<!#TM~!#TM:o!#TMHu!#TMnp!#TM%v!#TMJC!vR&J!#<t'8J!#TM2C!#TM<F!#Jr'C!#TM'C!#TM4:!x+$HO1Q8I!#TM,;Q8Jp!#[c$!#TMbw!#TMU!uo$K!#Ra6Dp!$5[$!#>\%!#DDb7x!#TMO8K!#TM>!#zW$!#TM6;!w+$J!#Su,23O2O3!w+'!#TM$<!#TM+D!~-%!sV-4O2S8L!$wiCPQ5nO1S8MO1S8!&-F+8Op+01!%f&@2E!#T]$8!$Ps/2G!yd$!$wdoPQ1tO1!s$QS8!&Pu,8!&Pu52AO1S8!&PG'DQ8R!$wi73>O1S8SO1S8TO1S8!$Px,8!$Px-2EQ1}O2S8Vg04:Tg04<Hg04><p+01!%fG&8!$Px42F!s^&!$Px28VO2S8X!y^$P!t:$!#Tr%EQ1dQ8UQ1}!#Tr/8!$Px92E!#72%YQ1WQ8!$Pxz}O2O3S8!$PxX!uw$!$Px02F!#Tr48!$Px%8\!s4$!$Px%8]O2S8^!sJ-eO2S8_Q8!$PxC8\Q8!$Pxc8V!s%$!$Px/8]Q8!$Px&8!$Pxi8!$Px%8!$PxX8!$Px%8!$Px3!w1,O4Q8!$Px/24Q!#Tr98O!#Tr-!%fJ@2F!#Tr98!$P{,2H!#Tr$G!#Tr~!#Tr~Q2UQ!{f+S8!$P{A8!$P{P8!$P{18!$P{H8!$P{?!},$!$P{%8!$P{18!$P{B8!$#M$2Fp+01Xp!$|o&!#T4&8!$Q%,8L!#Tr%8geQ8gQ7yQ!#UX&!yT$Yp+01!%fV42FQ1x!#Tr&8heQ8!$Q/12G!u:&!$Q/+26O2S8j!sF,xO2S8kp+027!#Tr$8!$Q/,8!$Q/$8!$Q/0!s}$Q3e!#Gq%!#Tr2}!t_&!#RY$!#H%&}O!#Tr<8iO1Q8jO3Q!tX&!#Tr3H!u?&!$Q/+27O2S8n!sF,wO2S8op+029f=!u?$!$Q/,8!$Q/$8!$Q/%>!u?&H!u?'!#W338l!#W$/!u4:!#Tr$mO1Q8nO3Q!tM&!#Tr3I!u4&!$Q/+28O2S8q!sF,rO2S8rp+02;!u4&!$Q/,8!$Q/$8!$Q/%!$uk%!s}$Q!#W$8l!#W$/!u4:!#Tr$pO1Q8qO3Q!tM&!#Tr3J!u4&!$Q/+29O2S8t!sF,qO2S8up+02=!u4&!$Q/,8!$Q/$8!$Q/%W!u4&J!u4'q!u47!#W$,!u4:!#Tr$sO1Q8tO3Q!tM&!#Tr3K!u4&!$Q/+2:O2S8w!sF,lO2S8xp+02?!u4&!$Q/,8!#r6$8!$Q/%!#}}&K!u4'l!u47!#W$,!u4:!#Tr$vO1Q8wO3Q!tM&!#Tr3L!u4&!$Q/+2;O2S8z!sF,kO2S8{p+02G!u4&y!u4-z!u4%{!#Tr$l!u4&L!u4'k!u47!#W$,!u4:!#Tr$yO1Q8zO3Q!tM&!#Tr3M!u4&!$R:+2<O2S8}!sF,jO2S8~p+02I!u4&|!u4-}!u4%~!#Tr$u!u4&M!u4'j!u47!#W$,!u4:!#Tr$|O1Q8}O3Q!tM&!u4+!#Tr&!~U%S90!u4,=O2S91!sF,iO2S92!tb$!u4%90!u4,91!u4$92Q3ef8f}!u4&N!u4'i!u47!#W$,!u4:9Q3sQ90O1Q91O3Q!tM&!#W$'!#Uz&O!u4&!#c|+2>O2S94!#Ft%O!#DK$95Q1Wf=!#W$-:!t/$3O1Q94O3Q!sH$!#W$$_f!%2&%2P!t+&!#bt+2?O2S97f=!#W$~!#W$98!$W\H8!$W\n8!$W\%8!$W\J2Q!vR&8!#?&'98!#W$2Q!#W$<T!#M$'Q!#W$'Q!#W$4;!x+$6O1Q97!#W$,<Q98p!#^>$!#W$a8!$W\V!uo$9!#U<6Rp!$4%$!#@j%!#FRb8!$W_P99!#W$>!tj$d!#W$6<!w+$8!#VP-!&=y$!w+&!#W$$=!#W$+R!~-%!sV-AO2S9:!$+O?!#Vp,9;p+01`!#Je@S!#Vp$9<!#Vp/U!yT$!%$eh8TO1!s$KS9=!#Va+9=!%$P5SO1S9>!#Va+9>!#Va5vO1S9?O1S9@!#VY+9@!#VY-SQ20O2S9Ag04@0g04Adg04CXp+02=!#VY%9A!vN$!#VY/T!s^&B!#VY19!wb$C!y7$<!t:$!#VY%SQ1dQ9@Q20!#VY/9@O2!#VY7!%_:%9DQ1WQ9A!#VYx20O2O3S9E!#VYV!uw%F!#RN0T!#VY49A!#VY$9G!s4$D!uO&HO2S9I!sJ-eO2S9JQ9H!#VYB9GQ9J!#VYb9A!s%$C!#VY-9HQ9H!x7'H!#VYh9E!#VY$9K!#VYW9!&$C$S9L!#VY3T!#VY,9I!#VY/!&=z;9;!#VY-a!~rAT!#VY99B!#VY,V!#VY$U!#VY~!#VY~Q2UQ!{f+S9M!sVA9E!#VYO!xc&!#VY'9N!#VYG9OQ!#VY<!},%P!#VY$9P!#VY09P!#VYA9Q!yS&p+01fp+01g!#Us-9!%ID,9:!#VY%9ReQ9RQ8dQ!#W?&U!s_$p+01h!#VY4TQ1}!#VY&9SeQ9S!#VY1U!u:&T!#:p+CO2S9U!sF+!#>3$Vp+02!&>1%9T!tg-U!#GD$V!#VY0UQ20Q3e!#GJ%!#VY1!sA$O2S9W!tl%!#GZ$20!#GO82!{M$TO1Q9UO3Q!tX&!#VY3V!u?&!$Q<+2DO2S9!$Q<&V!#Xr$9!s@$Ff>!u?$!$Q<,9!$Q<$9Z!#VY$?!u?&V!u?'!#Xr39W!#Xg-!u4;3!u4$XO1Q9YO3Q!tM&!#VY3W!u4&!$Q<+2EO2S9!$Q<&W!#Xg$9]p+02H!u4&!$Q<,9!$Q<$9]!#VY$M!u4&W!u4'w!u47!#Xg+!u4;4!u4$[O1Q9\O3Q!tM&!#VY3X!u4&!$Q<+2FO2S9_!sF+1rO2S9`p+02J!u4&!&e2,9_!u4%`!#VY$!$UX&X!u4'r!u47!#Xg+!u4;5!u4$^O1Q9_O3Q!tM&!#VY3Y!u4&!$RD+2GO2S9b!sF+1qO2S9cp+02L!u4&a!u4-b!u4%c!#VY$f!u4&Y!u4'q!u47!#Xg+!u4;6!u4$aO1Q9bO3Q!tM&!#VY3Z!u4&d!u4,HO2S9e!sF+1lO2S9fp+02N!u4&!%|`,9e!u4%f!#VY$q!u4&Z!u4'l!u47!#Xg+!u4;7!u4$dO1Q9eO3Q!tM&!#VY3[!u4&g!u4,IO2S9h!sF+1kO2S9ip+02V!u4&g!u4-h!u4%i!#VY${!u4&[!u4'k!u47!#Xg+!u4;8!u4$gO1Q9hO3Q!tM&!#VY3\!u4&j!u4,JO2S9k!sF+1jO2S9lp+02X!u4&j!u4-!&?A$9lQ3ef8p+01!%3S%!t$$Q!#Xj79W!#Xj-!u7;!#V\$jO1Q9kO3Q!tP&!u7+!#V\&]!u7&!#ef,KO2S9!#ef&]!#Xj%o!tb$!u7&!#ef,9!#ef$9oQ3ef9p+01!#4$&]!u7'i!u77!#Xm+!u7;!#Wd$mO1Q9nO3Q!tP&!#Xm'!#Wg&^!u7&!#ei,LO2S9q!#I0%!+3x$S9rQ1Wf>!#Xm-!#Sg$pO1Q9qO3Q!sH$!#Xm$nf<!t+&_!t+&!#da,MO2S9tf>!#Xm~!#Xm9!#J8,!#@vD!#Xmi9F!#@]$9L!#XmJ`!vR&u!#A>+u!#Xm2`!#Xm<c!#O<'`!#Xm'`!#Xm4!#Tg$sO1Q9t!#Xm,=Q9up!#`'$!#Xma9M!#XmT!uo%v!#W%6!{z$4!#Xmk9N!#XmPv!#Xm>!tj$3!#Xm6=!w+$u!#X=-N!#Xm$!w+%!#Xm$>!#Xm+a!~-%!sV-OO2S9w!%1QB8MO1S9x!#Vq+yp+01o!#M%@!%NY$S9z!#Xu/d!y\$!%1Tk8SO1!s$MS9{!#Xz,{!$0]5rO1S9|!#Xz,|!%1T29O1S9}!#Xr,}!#Xr-bQ25O2S9~g04ELg04G@g04I4p+02L!#Xr&~!vK$!#Xr/c!s^%:0!#Xr2~O2S:1!y<$z!t:$!#Xr%!#X`$}Q25!#Xr0!#iE$!#Xr4b!#6h$:2Q1WQ9~!#Xry5O2O3S:3!#XrW!uw$4!#Tg0c!#Xr5~!#Xr$:5Q1bQ!uG$O2S:6O2S:7!sJ-eO2S:8Q:6!#XrB:5Q:8!#Xrc~Q9~Q:1!#Xr-:6Q:6!we&:6!#Xrh:3!#Xr$:9!#XrW:!&iR$S::!#Xr3c!#Xr,:7!#Xr/!#Sj$!#Xr6y!#Xr,20!~oAc!#Xr9:0!#Xr,e!#Xr$d!#Xr~!#Xr~Q2UQ!{f+S:;!sVA:3!#XrO!xc&!#Xr':<!#XrG:=Q!#Xr=!},$>!#Xr$:>!#Xr0:>!#XrA:?!yS&p+025p+026!#Xr/!$\X,9w!#Xr%:@eQ:@Q9OQ!#YX&d!s_$p+027!#Xr4!#L3$!zu&AeQ:A!#Xr1d!u:&!$Q:,QO2S:C!sF,0O2S:Dp+02R!#Xr$:!$Q:,:!$Q:$:D!#Xr0dQ25Q3e!#GO%!#Xr25!t_&E!tl%!#G_$25!#GT82!{M$BO1Q:CO3Q!tX&!#Xr3e!u?&F!u?,RO2S:G!sF+1}O2S:Hp+02Tf?!u?$F!u?-G!u?%H!#Xr$@!u?&e!u?&!#[34:E!#[$/!u4:3!u4$FO1Q:GO3Q!tM&!#Xr3f!u4&I!u4,SO2S:J!sF+1xO2S:Kp+02V!u4&I!u4-J!u4%K!#Xr$O!u4&f!u4'x!u47!#[$,!u4:4!u4$IO1Q:JO3Q!tM&!#Xr3g!u4&L!u4,TO2S:M!sF+1wO2S:Np+02X!u4&L!u4-M!u4%N!#Xr$]!u4&g!u4'w!u47!#[$,!u4:5!u4$LO1Q:MO3Q!tM&!#Xr3h!u4&!%8++2UO2S:P!sF+1rO2S:Qp+02Z!u4&!%8+,:!%8+$:Q!#Xr$j!u4&h!u4'r!u47!#[$,!u4:6!u4$OO1Q:PO3Q!tM&!#Xr3i!u4&!%8++2VO2S:!%8+&i!#[$$:Tp+02\!u4&!%8+,:!%8+$:T!#Xr$v!u4&i!u4'q!u47!#[$,!u4:7!u4$RO1Q:SO3Q!tM&!#Xr3j!u4&!%8++2WO2S:!%8+&j!#[$$:Wp+02^!u4&!%8+,:!%8+$:WQ3ef7p+01B!u7&j!u7'l!u77!#[',!u7:8!u7$UO1Q:VO3Q!tP&!#Xu3k!u7&!#eq,XO2S:!#eq&k!#['$:!s@$f!u7&!#eq,:!#eq$:Z!#Xu'L!u7&k!u7'k!u77!#[-,!u7:9!u7$XO1Q:YO3Q!tP&!#Xu3!z?%S:!#et,YO2S:!#et&!$3u$S:]p+02h!u7&!#et,:!#et$:]!#Xu'U!u7&l!u7'j!u77!#[-,!u7::!u7$[O1Q:\O3Q!tP&!u7+!#Xu&m!u7&!#ew,ZO2S:!#ew&m!#[-$:`!tb$!u7&!#ew,:!#ew$:`Q3ef:p+01!#4-&m!u7'i!u77!#[-,!u7:;!u7$^O1Q:_O3Q!tP&!#[-'!#Z$&n!u7&!#ez,[O2S:b!#KD%!%$6%:cQ1Wf?!#[--<!t/$aO1Q:bO3Q!sH$O4p+02>f!$l/&o!t+&!#dr,\O2S:ef?!#[-~!#[-9!#LL,!#C2D!#[-i:4!#Bq$::!#[-I3!#Mf&f!#CR+f!#[-130!#[-;33!#QP&30!#[-&30!#[-4=!x+$dO1Q:e!#[-,>Q:fp!#b~$!#[-a:;!#[-U!uo$g!#YB531p!#s~$!#E:%!#Jzb:<!#[-O:g!#[-=!tj%C!#[-6>!w+$f!#ZV-]O2O3!w+'!#[-$?!#[-'3!#T8%!sV-^O2S:h!$4u?!#Z~,:ip+02?!#O5?32!#Z~$:j!#Z~-34!yT$!%:F_!+;z$!s$CS:k!#Zj+:k!#Zj58O1S:l!#Zj+:l!$4f2UO1S:m!#Zj+:m!#Zj,32Q26O2S:ng04Jhg04L\g04NPp!#lo$b!~D$n!v7$!#Zj-33!s^&o!#Zj1:nO2S:p!xx$j!t:$!#Zj$!vh$Q:mQ26!#Zj/:mO2!#Zj63!#XA&qQ1WQ:n!#Zjy6!#Zj$r!#ZjW!uw$s!#V_/33!#Zj4:n!#Zj%t!s4$q!uO&uO2S:v!sJ-eO2S:wQ:u!#ZjCtQ:w!#Zjb:n!s%$p!#Zj/uQ:u!x7'u!#Zjir!#Zj%x!#ZjXs!v7&y!#Zj2!w1,O4Q:v!#Zj/^Q!#Zj9:i!#Zj-@!~[A3!#Zj:o!#Zj+35O6!~q$!#Zj~!#Zj~Q2UQ!{f+S:z!#>/Ar!#ZjPx!#Zj1!+1yH:!+1y&!#Zj7!},$}!#Zj%}!#Zj1}!#ZjB~!yS&p+02Ep+02F!#Z+-:n!#EG,h!#Zj%;0eQ;0Q:=Q!#[P%34p!$d|%!$iy$!#Zj/33Q25!#Zj&;1eQ;1!#Zj034!u:%;2!#:Y+`O2S;3!sF,5O2S;!t4$a!#Zj$;2!tg,;3O2O1Q;4!#Zj/!s}$Q3!#XW&!#Zj2!&`9$S;5!tl%!#GC$26!#G882Q3sQ;!t3$3O3Q!tX&!#Zj235!u?&!$T%,aO2S;7!sF,0O2S;8p+02cf@!u?$!%7w,;!%7w$;8!#Zj$!'#_%!s}$Q!#]'7;5!#\x/!u4:3!u4$6O1Q;7O3Q!tM&!#Zj236!u4&!%7w+2bO2S;:!sF+1}O2S;;p+02e!u4&!%7w,;!%7w$;;!#Zj$!%c8%!s}$Q!#\x7;5!#\x/!u4:4!u4$9O1Q;:O3Q!tM&!#Zj237!u4&!%7w+2cO2S;=!sF+1xO2S;>p+02g!u4&!%7w,;!%7w$;>!#Zj$`!u4&7!u4'x!u47!#\x,!u4:5!u4$<O1Q;=O3Q!tM&!#Zj238!u4&!%7w+2dO2S;@!sF+1wO2S;Ap+02i!u4&!%7w,;!%7w$;A!#Zj$n!u4&8!u4'w!u47!#\x,!u4:6!u4$?O1Q;@O3Q!tM&!#Zj239!u4&!#ec,!|j$C!sF+1rO2S;Dp+02k!u4&!#ec,;!#ec$;D!#Zj$!$2P%!s}$Q!#\x7;5!#\x/!u4:7!u4$BO1Q;CO3Q!tM&!#Zj23:!u4&!%7w,fO2S;F!sF+1qO2S;Gp+02m!u4&E!u4-F!u4%G!#Zj'H!u7&:!u7'q!u77!#\{,!u7:8!u7$EO1Q;FO3Q!tP&!#Zj23;!u7&!%9&,gO2S;I!sF+1lO2S;Jp+02o!u7&H!u7-I!u7%J!#Zj'S!u7&;!u7'l!u77!#\{,!u7:9!u7$HO1Q;IO3Q!tP&!#Zj23<!u7&!%vo+2hO2S;L!sF+1kO2S;M!}H$!u7&!%vo,;!%vo$;M!#Zj'!#XY%!t$$Q!#\{7;5!#\{/!u7::!u7$KO1Q;LO3Q!tP&!#Zj23!x1%S;N!u7,iO2S;O!sF+1jO2S;P!{=$!u7&!'>`,;O!u7%P!#Zj'!$?X%!t$$Q!#\{7;5!#\{/!u7:;!u7$NO1Q;OO3Q!tP&!u7+!#Zj%3>!u7&Q!u7,!u#$R!sF+1!uG$S!tb$!u7&Q!u7-R!u7%SQ3ef;p+01!#41&>!u7'i!u77!#\{,!u7:<!u7$QO1Q;RO3Q!tP&!#\{'!#8,&?!u7&!$Lb,!yI$U!#MU%?!#K+$;VQ1Wf@!#\{-=!t/$TO1Q;UO3Q!sH$!#\{$Of>!t+&@!t+&W!t+,!|`$Xf@!#\{~!#\{:r!#\{Hx!#\{ns!#\{%y!#\{JA!vR&Y!#Ec';Y!#\{2A!#\{<D!#Sa'A!#\{'A!#\{4>!x+$WO1Q;X!#\{,?Q;Yp!#ds$!#\{bz!#\{U!uo$Z!#[76Bp!#q]$!#GK%!#M3b:!+J1P;Z!#\{>!tj$T!#\{6?!w+$Y!#\K-mO2O3!w+'!#\{$@!#\{+B!~-%!sV-nO2S;[!';_E2EO1S;\O1S;]!#[>';^p+02P!#QV@!%I5$S;_!#]3/E!yd$!%Btn22O1!s$OS;`!#]L+;`!#]L5oO1S;a!#]L+;a!$9824O1S;b!#]L+;b!#]L-CQ2:O2S;cg04PDg04R8g04Sl!{i%!#]L$;c!vP$!#]L/D!s^&d!#]L1;cO2S;e!yI$_!t:$!#]L%CQ1dQ;bQ2:!#]L/;bO2!#]L7C!#6u%fQ1WQ;c!#]Ly:O2O3S;g!#]LW!uw$h!#YA0D!#]L4;c!#]L$;i!s4$f!uO&jO2S;k!sJ-eO2S;lQ;j!#]LB;iQ;l!#]Lb;c!s%$e!#]L-;jQ;!+O&&;j!#]Lh;g!#]L$;m!#]LW;h!v7&n!#]L3D!#]L,;k!#]L/nQ!#]L9;^!#]L-Q!~tAD!#]L9;d!#]L,F!#]L$E!#]L~!#]L~Q2UQ!{f+S;o!sVA;g!#]LO!xc&!#]L';p!#]LG;qQ!#]L=!},$r!#]L$;r!#]L0;r!#]LA;s!yS&p+02Vp+02W!#\f-;c!#Ep,[!#]L&teQ;tQ:|Q!#^2&E!s_$p+02X!#]L4DQ26!#]L'ueQ;u!#]L1E!u:&!%9t+30O2S;w!sF,6O2S;xp+031!#]L%!%9t,;!%9t$;x!#]L0EQ2:Q3e!#[9&!#]L1:!t_&y!tl%!#[I%:!#Ga8!#]L$vO1Q;wO3Q!tX&!#]L3F!u?&z!u?,!vN${!sF,5O2S;|p+033fA!u?$z!u?-{!u?%|!#]L$!$-G%!s}$Q!#_e7;y!#_Z/!u4:!#]L$zO1Q;{O3Q!tM&!#]L3G!u4&}!u4,2O2S;~!sF,0O2S<!x`$5!u4&}!u4-~!u4$<0!#]L$!#RX&G!u4'0!u47!#_Z,!u4:!#]L$}O1Q;~O3Q!tM&!#]L3H!u4%<!#A_+33O2S<!y{'!%GC%<3p+037!u4%<1!u4,<2!u4%3!#]L$c!u4&H!u4&!#_Z5y!#_Z/!u4:5Q3sQ<1O1Q<2O3Q!tM&!#]L3I!u4&4!u4,4O2S<!uT'I!#_Z$<6p+039!u4&4!u4-!#zO$<6!#]L$r!u4&I!u4'x!u47!#_Z,!u4:6!u4$4O1Q<5O3Q!tM&!#]L3J!u4&7!u4,5O2S<!#[^&J!#_Z$<9p+03;!u4&7!u4-8!u4%9Q3ef!+\[$!u7&J!u7'w!u77!#_],!u7:7!u7$7O1Q<8O3Q!tP&!#]O3K!u7&!'Hd+36O2S<!#W<&K!#_]$<<p+03=!u7&!'Hd,<!'Hd$<<!#]O'!&s@%!t$$Q!#_`8y!#_`/!u7:8!u7$:O1Q<;O3Q!tP&!#]O3L!u7&=!u7,7O2S<!#S}&L!#_`$<?p+03?!u7&=!u7->!u7%?!#]O'!$sm%!t$$Q!#_`8y!#_`/!u7:9!u7$=O1Q<>O3Q!tP&!#]O3M!u7&!+79+38O2S<A!sF+1lO2S<Bp+03A!u7&@!u7-!'oA$<B!#]O'e!u7&M!u7'l!u77!#_`,!u7::!u7$@O1Q<AO3Q!tP&!#]O3!zB%S<!+8G+39O2S<D!sF+1kO2S<Ep+03I!u7&C!u7-!'oQ$<E!#]O'!%w4%!t$$Q!#_`8y!#_`/!u7:;!u7$CO1Q<DO3Q!tP&!#]O3O!u7&!$Lm+3!s6$G!sF+1jO2S<Hp+03K!u7&!$Lm,<!$Lm$<H!#]O&2!+=l%!t$$Q!#_`8y!#_`/!u7:<!u7$FO1Q<GO3Q!tP&!u7+!#]O&P!u7&!$Lp+3;O2S<J!sF+1iO2S<K!tb$!u7&!$Lp,<!$Lp$<KQ3ef<p+02!$O%%!t$$Q!#_`8y!#_`/!u7:=!u7$IO1Q<JO3Q!tP&!#_`'!}['Q!u7&!$Ls+3<O2S<M!#Oi%!+,t%<NQ1WfA!#_`->!t/$LO1Q<MO3Q!sH$!#_`$af!'T?%3R!t+&!$Kk+3=O2S<PfA!#_`~!#_`9!#Pq,!#GWD!#_`i;h!#G>$;n!#_`JS!vR&Q!#Gw'<Q!#_`2S!#_`<V!#Uu'S!#_`'S!#_`4?!x+$OO1Q<P!#_`,@Q<Qp!#gX$!#_`a;o!#_`U!uo$R!#]t6Tp!#o~$!#I_%!#OGb;p!#_`O<R!#_`>!tj$f!#_`6@!w+$Q!#_0,3>O2O3!w+'!#_`$!,&q%!sq$!~-%!sV-?!sV$!$=Z<!#_M+p+02b!#ST@!'z>$S<S!#_J/W!yN$!#_J`YO1!s$ES<!'LD'=Q<T!#_12g!#_%+1g!sC$S<U!$=R,vO1S<V!#_++<V!#_+-UQ2=O2S<Wg04U`g04WTg04YH!vc$!#_+%<W!v2$!#_+/V!s^$!#_%1<WO2S<X!xj$S!t7$!#_%%UQ1dQ<VQ2=!#_%/<VO2!#_%7U!#6>%YQ1WQ<W!#_%y!u7$S<!%zbW!vT%!%zb03V!#_%4<W!#_%$<\!s4$!%zb%<]O2S<^!sJ-eO2S<_Q<!%zbC<\Q<!%zbc<!vt$<!%zb/<]Q<!%zb&<!%zbi<!%zb%<!%zbX<!%zb%<!%zb3!w1,O4Q<^eO9Q1!#]T~!#]Tx!z9+S<!%y5A<!%y5P<!%y51<!%y5H<!%y5>!{X%!%y5%<!%y51<!%y5B<!%Ht$!$}&$hp+02i!#\n-<W!#Cd+3uQ3ZQ1gO2S<gO2O1S<hO2S<ieQ<iQ;qQ!#^H&W!sm$p+02j!#]b4VQ2:!#]b&<jeQ<j!#]b1W!uH&kQ<g!s9,:O2S<lp+03B!#]U$<kQ<hQ<l!#]H0WQ2=Q3e!#Y#&!#]H1!''`%<m!tR%!#Y7%=!#EI82Q3sQ<kO1Q<gO3Q!tK&!#]H3X!t}&n!t},X!#_T$<op+03DfB!t}$n!t}$!%xg%!'oT%!sc$!tw$!#_G3<m!#_</!tr:3!tr$n!tr+!t@%!#]-3Y!tr&p!tr,Y!#_/$<qp+03F!tr&p!tr$q!#\l$!$ay%!sc$!tl$5!tr7!#^z,!tr:4!tr$p!tr+!t@%!#\l3Z!tr&r!tr,!%Di%<sp+03H!tr&r!tr$s!#\R$!$,p&Z!tr'0!tr7!#^`,!tr:!#\R$r!tr+!t@%!#\R3[!tr&t!tr,[!#^S%up+03J!tr&t!tr$u!#\8$!$l<%!sc$Q!#^F7<m!#^F/!tr:!#\8$t!tr+!t@%!#\83\!tr&v!tr,\!#^9%wp+03L!tr&v!tr$w!#[v'F!tu&\!tu'x!tu7!#^/,!tu:!#[v$v!tu+!tC%!#[v3]!tu&x!tu,]!#]z%yp+03N!tu&x!tu$y!#[\'!&Sa%!sf$Q!#]m7<m!#]m/!tu:!#[\$x!tu+!tC%!#[\3^!tu&z!tu,^!#]`%{p+03P!tu&z!tu${!#[B'a!tu&^!tu'r!tu7!#]S,!tu:!#[B$z!tu+!tC%!#[B3_!tu&|!tu,!'tC%<}p+03R!tu&|!tu$}!#[$'m!tu&_!tu'q!tu7!#]9,!tu:!#[$$|!tu+!tC%!#[$3`!tu&~!tu,`!#]+$=!#KA$!tu&~Q<hQ=0!#Zf&!#XU'`!tu'l!tu7!#\w,!tu:!#Zf$~!tu'!tC&!#Zf3a!tu%=1!tu,a!#\j$=2p+03\!tu%=1!tu$2!#ZL'!#n+&a!tu'k!tu7!#\],!tu:<Q3sQ=1!tu+!tC%!#ZL3b!tu&3!tu,b!#\P$=4p+03^!tu&3!tu$4!#Z2'!&1N%3!#;W%!#\C5<m!#\C/!tu:=!tu$3!tu+!tC%!tu+!#Z2&!wU%S=5!tu,!+P1$S=6!tU$!tu&5!tu$6Q3ef=p+02!#od&c!tu'i!tu7!#\%,!tu:>!tu$5!tu+!tC%!#\%'!#Z{&!u^%S=7!tu$_!s9%1WO2S=8Q1WfB!#[t-?!sz$7!sz+8!#[t&34f!$LU&!t`%S=9Q<gfB!#[g~!#[g9<!&$=H<!&$=n<!&$=%<!&$=J3f!vE&:!#F2'=:!#[g2f!#[g<i!#RX'f!#[g'f!#[g4@!ww$9!ww&!#[g'AQ=:!sS$!#[ea<!&$;CS=;Q!#[h4!up$<!#Y|0S==!#Gm$gp!#gg$!#Gh%!#M^b<!&$AP=<!#[k>!tj$9!#[k6A!w0$:!|%+:Q!',^&BQ!#[_'g!}d%!sJ&!%N9?;\O1S=!-,i'p+035!#[]@h!#[]$=?!#[]/j!yD$!$r6_!-h`-S=@O1S=AO!#[c:=B!#[c+=B!#[c'!#[I'2c!#[A+2c!#[A-hQ1c!',@$=CO2S=Dg04[<g04]0g04^dp!#hY$bQ11Q=D!uv$!#[I/iQ=C!#[I3=DO2S=E!xH$?!t?$!#[I%hQ1dQ2cQ=C!#[I/2cO2!#[I7!'gj%=FQ1WQ=D!#[Ix!u7%S=G!#[IV!vT%H!#W>0i!#[I4=D!#[I$=I!s4$!,@w%=JO2S=K!sJ-eO2S=LQ=J!#[IB=IQ=L!#[Ib=D!s%$E!#[I-=JQ=J!x7'J!#[Ih=G!#[I$=M!#[IW=H!v7&N!#[I3i!#[I,=K!#[I~!#[I}!z9+S=O!sVA=G!#[IO!w6&!#[I'=P!#[IG=QQ!#[I<!{X%R!#[I$=R!#[I0=R!#[IA=S!w~&p+03;p+03<!#ZU-=DQ<hO2S=TeQ=TQ<dQ!#[z&j!sR$p+03=!#[-4iQ2=!#[-&=UeQ=U!#[-1j!u,&V!#DF+j!#;X%WQ1g!#[+$=VQ<hQ=W!#[+0jQ=CQ3e!#UK&!#[+0!sA$O2S=!#Z8$!#DW%=C!#DL82Q3sQ=V!#:M'W!#:M$!#[&0k!ty&Y!ty,k!#]%$=Zp+03VfC!t{$Y!t{$!%}8%D!t{&k!t{'!#]%3=X!#\v-!tp;3!tp$Y!tp+!t@%!#[&3l!tr&[!tr,!$gt$S=\p+03X!tr&[!tr$\!#[&$!&RC%!sc$!tl$6!tr7!#\v+!tr;4!tr$[!tr+!t@%!#[&3!wM%S=]!tr,!%>8%=^p+03Z!tr&]!tr$^!#[&$i!tr&m!tr'5!tr7!#\v+!tr;5!tr$]!tr+!t@%!#[&3n!tr&_!tr,n!#\v$=`p+03\!tr&_!tr$`!#[&$z!tr&n!tr'0!tr7!#\v+!tr;6!tr$_!tr+!t@%!#[&3o!tr&a!tr,o!#\v$=!s3$^!tr&a!tr$b!#[&'!#O`&o!tu&!#\y4=X!#\y-!tu;7!tu$a!tu+!tC%!#[&24!#<y&c!tu+4!'C/%=dp+03`!tu&c!tu$d!#[&'!$5O%!sf$Q!#\y7=X!#\y-!tu;8!tu$c!tu+!tC%!#[&24!#?U$S=e!tu,!'OR%=fp+03b!tu&e!tu$f!#[&'h!tu&1!tu'w!tu7!#\y+!tu;9!tu$e!tu+!tC%!#[&24!#85&g!tu,!+8w%=hp+03d!tu&g!tu$h!#[&&25!tu&2!tu'r!tu7!#\y+!tu;:!tu$g!tu+!tC%!#[&243!tu&i!tu,3!#\y$=jp+03f!tu&i!tu$j!#[&'!$?V%!sf$Q!#\y7=X!#\y-!tu;;!tu$i!tu+!tC%!#[&244!tu&!#m|+44!#\y%lp+03h!tu&k!tu$l!#[&'!%O@%!sf$Q!#\y7=X!#\y-!tu;!#[&$!#mt'!tC&!#[&24!#6q$S=m!tu,!$rJ$S=n!|1$!tu&m!tu$n!#[&'!+3?%!sf$Q!#\y7=X!#\y-!tu;!#[&$m!tu+!tC%!#[&246!tu&o!tu,6!#\y%p!z:$!tu&o!tu$p!#[&'_!tu&6!tu'j!tu7!#\y+!tu;!#[&$o!tu+!tC%!tu+!#[&%47!tu&q!tu,7!#\y%r!tU$!tu&q!tu$rQ3ef!%$r$!tu&7!tu'i!tu7!#\y+!tu;!#[}$q!tu+!tC%!#\y'!#\$%48!tu&s!#\y'4!'T/%=tQ1WfC!#\y-!#X$$s!sz+t!#\y'Hf!$CA%49!sw&uQ<gfC!#\y~!#\y9!#O/,!#GBD!#\yi=H!#G%$=N!#\yI4:!vE&v!#Gb+v!#\y14:!#\y;4=!#T0&4:!#\y&4:!#\y4!#Xo$u!ww&!#\y'BQ=v!#\yf=O!$9`T!um%w!#[/54;p+03N!#\sk=P!#\sPw!#\s=!tj%M!#\s6B!w&$!#t3'!vx$!#\s$CQ!#\s&4!#5L%!sJ&!$9J<!#\k0I!#\k?4<!#\k%x!#\k-4>!y6$!$9JM!#\G>y!#\G,y!#\G41OQ1|O1S=z!#\O+=z!#\O,4<Q1cQ8TO1S={O2S=|g04`Xg04bLg04d@p!#em$!#\O$|!uZ$!#\O-4=Q={!#\O4|O2S=}!w|$x!t?$!#\O$!v0$Q=zQ=!,o8&!#\O$=zO2!#\O64<!#5A%~Q1WQ=|!#\Oy!u7$S>0!#\OW{O2S>1!#XD/4=!#\O5|!#\O$>2!s4$!->f%>3O2S>4!sJ-eO2S>5Q>3!#\OB>2Q>5!#\Oc|!s%$}!#\O->3Q>3!we&>3!#\Oh>0!#\O$>6!#\OW>!-[b%>7!#\O2!w1,O4Q>4!#\O~!#\O}!z9+S>8!sVA>0!#\OO!w6&!#\O'>9!#\OG>:Q!#\O=!{X$;!#\O$>;!#\O0>;!#\OA><!w~&p+03Op+03P!#\O/|!#\O$>=eQ>=Q=QQ!#]$%4>!sR$p+03Q!#\O34!#Iy$!y;&>eQ>>!#\O04>!u,&?!#Ct+>!#;1$>@!#\O'>?Q<hQ>@!#\O/!sa$Q3e!#T|&!#\O1!,4t%>A!tP%!#D,$={!#Cz82Q3sQ>?!#9]&!tI$!#\O24?!ty&B!ty,?!#^J$>CQ1gfD!ty$B!ty$C!#\M$!&M`%!sa$!ts$!#^J3>A!#^?/!tn:3!tn$B!tn+C!tn/!#\K%4@!tn&D!tn,@!#^?$>Ep+03k!tp&D!tp$E!#\K$Y!tp&@!tp':!tp7!#^?,!tp:4!tp$D!tp+!t@%!#\K24A!tr&F!tr,!%6u%>Gp+03m!tr&F!tr$G!#\K$!',@%!sc$!tl$6!tr7!#^?,!tr:5!tr$F!tr+!t@%!#\K24B!tr&H!tr,B!#^?$>Ip+03o!tr&H!tr$I!#\K$~!tr&B!tr'5!tr7!#^?,!tr:6!tr$H!tr+!t@%!#\K24C!tr&J!tr,C!#^?$>Kp+041!tr&J!tr$K!#\K'P!tu&C!tu'0!tu7!#^B,!tu:7!tu$J!tu+!tC%!#\K3D!tu&L!tu,D!#^B$>Mp+043!tu&L!tu$M!#\K'!%R'%!sf$Q!#^B7>A!#^B/!tu:8!tu$L!tu+!tC%!#\K3!wU%S>N!tu,!&1+$S>Op+045!tu&N!tu$O!#\K'!$hI%!sf$Q!#^B7>A!#^B/!tu:9!tu$N!tu+!tC%!#\K3F!tu&P!tu,F!#^B$>Qp+047!tu&P!tu$Q!#\K'!'m<%!sf$Q!#^B7>A!#^B/!tu::!tu$P!tu+!tC%!#\K3G!tu&R!tu,G!#^B$>Sp+049!tu&R!tu$S!#\K'J!tu&G!tu'r!tu7!#^B,!tu:;!tu$R!tu+!tC%!#\K3H!tu&T!tu,H!#^B$>Up+04;!tu&T!tu$U!#\K'!#ZT&H!tu'q!tu7!#^B,!tu:<!tu$T!tu+!tC%!#\K3I!tu&!#q8+4I!#^B$>Wp+04=!tu&V!tu$W!#\K'!$@'%!sf$Q!#^B7>A!#^B/!tu:=!tu$!#q2'!tC&!#\K3J!tu&X!tu,!-+m%>Yp+04E!tu&X!tu$Y!#\K'k!tu&J!tu'k!tu7!#^B,!tu:>!tu$X!tu+!tC%!#\K3K!tu&Z!tu,K!#^B$>[p+04G!tu&Z!tu$[!#\K&34!tu&K!tu'j!tu7!#^B,!tu:?!tu$Z!tu+!tC%!tu+!#\K&L!tu&\!tu,L!#^B$>]!tU$!tu&\!tu$]Q3ef?p+03!+Kw%!sf$Q!#^B7>A!#^B/!tu:@!tu$\!tu+!tC%!#^B'!#]I&M!tu&^!#^B+!-bm%>_Q1WfD!#^B-A!sz$^!sz+_!#^B']f!,D>%4!#4&$S>`Q<gfD!#^B~!#^B9!#Pz,!#I5D!#^Bi>1!#Ht$>7!#^BJO!vE&a!#IU+a!#^B2O!#^B<R!#U{'O!#^B'O!#^B4B!ww$`!ww&O!#^B&CQ>a!#^Bf>8!#^BU!um$b!#\V6Pp+03c!#^Bk>9!#^BO>b!#^B>!tj$b!#^B6C!w&$!#wK'!vx$!#^B$DQ!#^B'P!}^%!sJ&!$<7<!/nH+p+03^!#^B@!'C?$S>c!#^B/S!y6$!$</NPQ=!/C}=S>d!#^G+>d!#^G8~O1S>!-st'FQ>e!#^G-QQ1cQ9?O1S>fO2S>gg04f4g04ghg04i\p+04;!#^G%>!zU%!#^G/RQ>f!#^G3>gO2S>h!x%$c!t?$!#^G%QQ1dQ>eQ>fQ!#^G->eO2!#^G7!%#S%>iQ1WQ>g!#^Gx!u7%S>j!#^GV!vT%k!#Z<0R!#^G4>g!#^G%l!s4$i!uO&mO2S>n!sJ-eO2S>oQ>m!#^GClQ>o!#^Gb>g!s%$h!#^G/mQ>m!x7'm!#^Gij!#^G%p!#^GX!+D|%>q!#^G3R!#^G-n!#^G~!#^G~!z9'S>r!#;aAj!#^GPp!#^G1s!#^GFQ!#^D<!{U%tO!#^D$t!#^D1t!#^D@!wx&p+03dp+03e!#]h->g!#^A%ueQ>uQ>:Q!#^r&S!sR$p+03f!#^A4RQ={!#^A'veQ>v!#^A1S!u&&w!#Cs+S!#;0%x!#^A+wQ<hQ>!%N:0!sa$Q3e!#T{&!#^A0!sA$O2S>!#ZT$!#D+%>f!#Cy8!#^A$w!#:$'x!#^A6T!ty&!$dX+4T!#`<%{Q1gfE!ty$z!ty${!#^A$!$hA%!sa$Q!#`<7>y!#`1-!tn;!#^A$!$dS'!t>$!#^A3U!tn&!$dQ+4!%&B%>}!tn,|!tn$}!#^?$[!tn&U!tn&!#`15y!#`1-!tn;!#^?$!$dL'!t>$!#^=3V!tn&!$dJ+4!$v%$S?!y_$A!tp&~Q<hQ?0!#^=$!#Vd&V!tp':!tp7!#`1+!tp;!#^=$!$dG'!t@&!#^=3W!tr%?1!tr,!&0x$S?2p+04C!tr%?1!tr$2Q3ef5p+01!$uE%!sf$!to$6!tu7!#`4+!tu;6Q3sQ?1!tu+!tC%!#^@3!y@%S?!$dG+4!$>`$S?4p+04E!tu&3!tu$4!#^@'!$uH%!sf$!to$5!tu7!#`7+!tu;7!tu$!$dG'!tC&!#^@3Y!tu&!$dG+4!'=A%?6p+04G!tu&5!tu$6!#^@'!$uK%!sf$!to$0!tu7!#`7+!tu;8!tu$!$dG'!tC&!#^@3Z!tu&7!tu,Z!#`7$?8p+04I!tu&7!tu$8!#^@&26!tu&Z!tu&!#`75!%Tn/!tu;9!tu$!$eB'!tC&!#^@3[!tu&9!tu,[!#`7$?:p+04K!tu&9!tu$:!#^@'!#kN&[!tu'x!tu7!#`7+!tu;:!tu$!$b@&Q!tC&!#^@3\!tu&;!tu,\!#`7$?<p+04M!tu&;!tu$<!#^@'!$j+%!sf$Q!#`78!%T=/!tu;;!tu$;!tu+!tC%!#^@3]!tu&=!tu,]!#`7$?>p+04O!tu&=!tu$>!#^@'!#et&]!tu'r!tu7!#`7+!tu;<!tu$=!tu+!tC%!#^@3^!tu&!#s%,!,n?%?@p+04Q!tu&?!tu$@!#^@'!#mM&^!tu'q!tu7!#`7+!tu;=!tu$!#r{'!tC&!#^@3_!tu&A!tu,_!#`7$?Bp+04S!tu&A!tu$B!#^@&37!tu&_!tu'l!tu7!#`7+!tu;>!tu$A!tu+!tC%!#^@3`!tu&C!tu,`!#`7$?Dp+04[!tu&C!tu$D!#^@'!$CA&`!tu'k!tu7!#`7+!tu;?!tu$C!tu+!tC%!#^@3a!tu&E!tu,a!#`7$?Fp+04]!tu&E!tu$F!#^@'!#gk&a!tu'j!tu7!#`7+!tu;@!tu$E!tu+!tC%!tu+!#^@&b!tu&G!tu,b!#`7$?H!tU$!tu&G!tu$HQ3ef@p+03R!tu&!#C+%!#`76!%RQ/!tu;A!tu$G!tu+!tC%!#`7'!#_>&!yL%S?I!tu$_!s9%1WO2S?JQ1WfE!#`7-B!sz$I!sz+J!#`7&43f!&@o%!vW&S?KQ<gfE!#`7~!#`7:j!#`7Hp!#`7n!-Fk%>q!#`7J!x#%S?!,xC+?!,xC24e!#`7<h!#Wk'e!#`7'e!#`74C!ww$K!ww&O!#`7&DQ?L!#`7gr!#`7T!um%!,xA64fp+049!#`7ls!#`7O?!,xD>!tj%8!#`76D!w&$!#y@'!vx$!#`7$EQ!#`7'f!}^%!sJ&4Cp+047!%~3$44!#_u@g!#_u$?N!#_u%S?OO2S?Pf0!#]q%1D!sl%?O!s`'O3S?Q!sA$!#^-/!$up$!#^-1?NO2!sN%Q1!%~j$1g04kPS?R!sx/2f0Q2l!t7%!s:+i2?1en10112:00021012?00Q?NO3e!s{&?Q!s5&2lQ?P!sb,S?SQ2n!u05O6!t\2Q?RQ1a!tW0?S!tCB1D!t:$!s\,3!tS'!vP4<O3S?T!vK-!wu$!vC'S?U!&'K'4eQ?!-f?%!s4$O2!v0,<O2S?Vp+03`!u78!t8%!u2$V!u25!su%!vQ,T!s7+!vS&!t,$W!vN0<!vI>!t8&W!t8D!vF,<O3!tC,!vC4mO3S?X!vC2!08x'S?Y!vC,dQ?Y!vC,d!vC/mO2S?Zp+03a!vC<m!u1%Z!u19d!vC-X!s7+!vC&!t,$[!vC0m!vC>!t8&[!t8D!vC,m!vC%d!vC82!},$\!vC2b!vC,]!vC,aQ?]!vC,a!vC-2!|%$^p+03d!vC;2!{l&^!u19a!vC-\!s7+!vC%!t,%_!vC/2!}'>!t8'_!t8D!vC+21!vC%a!y`9RO3S?`!vC2!0Ab'S?a!vC,`Q?a!vC,`!y`/RO2S?b!#_n$!y`;R!u1%b!u19`!vC-`!s7+!y`&!t,$c!y`0R!y`>!t8&c!t8D!y`,R!vC%`!y`97O3S?d!vC2`!vC,e!vC,_Q?e!vC,_!y`/7O2S?f!#bZ$!y`;7!u1%f!u19_!vC-d!s7+!y`&!t,$g!y`07!y`>!t8&g!t8D!y`,7!vC%_!y`9tO3S?h!vC2!0IL'S?i!vC,^Q?i!vC,^!y`/tO2S?jp+03g!y`<t!u1%j!u19^!vC-h!s7+!y`&!t,$k!y`0t!y`>!t8&k!t8D!y`,t!vC%^!y`9}O3S?l!vC2^!vC,m!vC,]Q?m!vC,]!y`/}O2S?np+03h!y`<}!u1%n!u19]!vC-l!s7+!y`&!t,$o!y`0}!y`>!t8&o!t8D!y`,}!vC%]!y`9>O3S?p!vC2!0Q-'S?q!vC,\Q?q!vC,\!y`/>O2S?rp+03i!y`<>!u1%r!u19\!vC-p!s7+!y`&!t,$s!y`0>!y`>!t8&s!t8D!y`,>!vC%\O3ef2!#K1+jf0Q?Np!#E`$!#K#$S?teQ!s&-f3!#P2$!#{B'gQ1!0wm&S?ueQ!s&-f!0r8&0!#F^+i!#L/$fO4S?veQ!s&-f5!sT5j!sT%cO4S?weQ!s&-f6!sT5k!sT%bO4S?xeQ!s&-f7!sT5l!sT%[O4S?yeQ!s&-f8!sT5q!sT%ZO4S?zeQ!s&-f9!sT5r!sT%YO4S?{eQ!s&-f:!sT5w!sT%XO4S?|eQ!s&-f;!sT5x!sT%!w6$}eQ!s&-f<!sT5}!sT%VO4S?~eQ!s&-f=!sT420!sT%UO4S@0eQ!s&-f>!sT55!sT%TO4S@1eQ!s&-f?!sT56!sT%SO4S@2eQ!s&-f@!sT5:!sT%RO4S@3eQ!s&-g04m8!sQ/=O2S@4Q=;Q!%G6%4hp+04;!#Pl'!~e%!0gZ+b!#M;'2!0xN&?O1S@5O2f!0gt,!#}7b!$#VD<Z!$'b%@5O2O3Q2!0hO,!%HQR@5O2!0m:5!v,+!%J=+!0h}%f!-m>&!vg'=CO2!s6$!wR$1f0Q1gO!t<%7S@6fBQ1bQ@!/Np%!$/O$g!#v$%!%DA'<m!$/G%!t%2{O2Q@6fC!si&2>!si12>Q!$g[-!s8$O2!sq8>f!sq%1!sq&9!sq29>Q!$1,-!s8$!sq'O8OKi2@2M!0l$$@i2A3H15!s3$Ai2B3HAG!s3$Bi2C2W!0uo$Ci2D1H!s1$Di2E2H!sc%Ei2F2H!$'\$Fi2G2H!v~%Gi2H2H!wq%Hi2I2H4!s2$Ii2J2H!t:%Ji2K2H6!s2$Ki2L2H7!s2$Li2M2H8!s2$Mi2N2H9!s2$Ni2O3H1!tG%Oi2P3H1!tH%Pi2Q3H1!tI%Qi2R3H1!tJ%Ri2S3H1!tK%Si2T5ZRg!s5&Ti2U3ZRs!s3$UODi2V2M!sw%V!sV%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!vH%!v7%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri2W!td$!u$%W!s+$UO!t9%@!sI%!s+$!tW~i2X!tQ$!v`%X!s+$!tQ'!v&%!tz%!tQxi2Y!tK$!wA%Y!s+$!uv1!tt%!tKri2Z!tE$!yf%Z!s+$U!#@l$2PQ1uO2p+02OO6!u~0!u&%!tYli2[4ZRg!{G%[!s+$!tR'?Q2o!tR%=!tR+!v,%!u7%!tRfi2\4ZRg!|y%\!tL/1oQ28!tL$1l!ux2M!tLei2]4ZRg!~M%]!tF0`Q2!#>u$1\!ul2L!tF_i2^4ZRg!#3s$^!t@0RQ1S!t@%M!u`2K!t@Yi2_4ZRg!#5;$_!t:0EQ2AO2f~!uQ2J!t7Si2`4ZRg!#4v$`!t1+fxQ22O2fq!u?2I!t-Mi2a4ZRg!#4:$a!t$,mQ2wO2fe!u02H!t$Gi2b4ZRg!#3c$b!sz,cQ1oO2fZ!t|2G!szAi2c4ZRg!#34$c!st,ZQ2zO2fP!tp2F!st;i2d4ZRg!~]%d!sn,RQ1nO2fA!td2E!sn5i2e3ZRg!s3$e!sg,KQ1yO2f9!tW2D!sg4!sT$FQ1!0jj&f1O6OD!s;&!#f|+O6OBi2f3LS!#5^$fi2g3LRA!s3$gi2h3LG!s@%hi2i3LT!s3%ii2j2L!~:%ji2k2L!#3l$ki2l3L!#5M%li2m3L!#6y%mi2n3L!#8S%ni2o3L!#:3%oi2p3L!#;~%pi2q3L!#>o%qi2r3L1!t5%ri2s3L1!t6%si2t3L2!t6%ti2u3L2!t6%ui2v3L!#CU%vi2w3L!#C\%wi2x3L2!t6%xi2y3L2!t6%yi2z3L2!}w%zi2{3L2!#3F${i2|1!#;h$|!s+$Bi2}3HST!s3$}!&m[43;Q2GfefdO2fcfbO6faO3ei2~1KpB012~!s+$Ci304Hsp2pB0130i313Hsp!s3$!0Lc${!s+$!16E$!0^<$!0^f$w!s+$v!s+$u!s+$t!s+$s!s+$r!s+$q!s+$!st$2o!s+$!0]G$!0]X$l!s+$k!s+$j!s+$i!s+$h!s+$g!s+$fi322H!s8$32i333v27!s3$3i343v26!s3$4i353v!#wn$35i363v!#G`$36i373v23!s3$7i383v2!ua%8i393v2!u[$39i3:3v20!s3$:i3;3v19!s3$;i3<3v18!s3$<i3=3v1!t6%=i3>3v1!t6%>i3?3v1!t6%?i3@3v1!t6%@i3A3v1!t6%Ai3B3v1!t6%Bi3C2v!t5%Ci3D2v!t4%Di3E2v!t3%Ei3F2v!t2%Fi3G2v!so%Gi3H2!wn&Hi3I1T!s1$Ii3J2MD!s2$JpB0128i3K1!w0$3Ki3L2Rb!s2$Lo").
Qed.
End Prologue.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition pregs (p lens_ofs codes pb sp vgp vtp tyv : Z) (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp /\
  zget_l R l kA0 = tyv /\ zget_l R l kA1 = p + 168 + 2 * lens_ofs /\ zget_l R l kA2 = codes /\
  zget_l R l kA3 = p + 160 /\ zget_l R l kA4 = pb /\ zget_l R l kA5 = p + 808.

End FXG.
Ltac open_pregs H := unfold pregs in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in let d := fresh "LA0" in
  let e := fresh "LA1" in let f := fresh "LA2" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in dand H as (a & b & c & d & e & f & g & h & i).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac clear_regs := repeat match goal with H : zget _ _ = _ |- _ => clear H | H : zget_l _ _ _ = _ |- _ => clear H end.
Ltac close_pregs := unfold pregs; split_conj; zreg.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S7IT.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation cnt i := (arr_get (cntK lf lens_ofs i)).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).

(* [comment removed for export] *)

Lemma cA_range : forall j, 0 <= cA j <= codes.
Proof using C zc ret sp pb p wf cf bits nx ty. intros j. destruct C. rewrite cntA_eq. pose proof (cntK_le lf lens_ofs codes j ltac:(lia) ltac:(lia)). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_loop_s : forall fuel i Rb l M MD T,
  (Z.to_nat (codes - i) <= fuel)%nat -> 0 <= i < codes ->
  m_halted MD = None -> PR Rb l ->
  zget_l Rb l kT0 = p + 168 + 2 * lens_ofs + 2 * i -> zget_l Rb l kA6 = p + 168 + 2 * lens_ofs + 2 * codes ->
  zget_l Rb l kA7 = sp + -136 ->
  mem_wr R_segs M (sp - 192) 192 ->
  mem_arr 2 R_segs M (p + 168) 320 lf ->
  mem_arr 2 R_segs M (sp + -136) 16 (cnt i) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost R_segs M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf ->
     mem_arr 2 R_segs M' (sp + -136) 16 (cnt codes) ->
     realizes R_segs (zcfg R_segs 95916 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs 95884 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#+8}p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g03AHS10g04o8Q10g002]S11g01S<S12Q11O!s3$iS13g00>=g01TIS14Q11O2S15O1S16g01TnS17g01VQS18g01WGS19g04oYS1:g0503S1;g00C_S1<p,5codesf5O2O1S1=f6O2g03G9S1>g02?hS1?g00?=S1@!sB'TS1Af6!sa'O2O2S1Bg00;mS1Cg01XkS1Dg01YMS1Eg01Z0S1Fg00F1S1GQ!s%1g007@S1HO1O1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1O!ux$ZNf3!s/$[ES1PQ1OO1O3S1Qg050SS1Rp,1pp,8lens_ofs!tu'p,2pbp,2spp,3vg!s+$tpg052ES1Sp,2tyO1f7f6O:S1TQ1CQ!wC$[gS1Uf8f7g053jO3g000MS1VQ!s%$p,1pg006bS1W!uI/FVS1X!s4$!s+%!uU&YO1S1ZO1!s$'S1[O2S1\g055NS1]Q!sl&!sU&^!u=-!w+%_Q1]Q1^f9O2S1`O2O3S1a!tz%Q1Uf9f8g055kO3!tm$!sT&!wo1bO3S1c!sZ,:f9g057OS1d!s]$!vA$g02D<S1e!wp-XQ!w_%fO1S1g!u6'hO2S1iO3S1jg02@DS1kg02AjS1lf9Q1<!st$Q!v;-!sx1!u_&mO1S1nO1S1o!t#'pO1S1qO2S1rQ1qO4S1sg02GgS1tQ1^Q1lf:Q1\!t$7!v~+S1u!s,%vp,2lfO6S1wQ!se+;Q1i!se$!z$$xg000jS1y!xd$593S1z!s\$!wI-f>O3O2O6S1{Q!}G&Q17Q!z0RQ!z',1g02C\S1|Q!}t%}O:S1~!wa,2Q1}Q!w]%iO3g02DZS20Q1lf@f2!u5$!wt%Q!wo3mO1S2!u|'22O1S23O2S24Q1@Q1@O7Q1kQ1lf3Q!v|'25!v8,4!vw$!vS+26!sA,5!tD$xQ!vF$Q!vA5!z%+!vG%27g02INS28Q1lg02K6S29p,2fxQ1l!x&-XQ!|<0X!s;4XQ!|J$2:!|J,!uR%;!s,%<O1S2=!s='g02L[S2>f7Q1}O2f6fCO6fBO3pB1000!s+Ai202M'pB1120i212R!s2%1S2?Q!u>$Q!u9AGQ2;O1S2@!tw1AQ2>f?f>O2f=f<O6f;O3S2B!t`G!t~C21T!tq$2i232MD!s2$3i241M!s1$4i251l!s1$5i262Rb!s2$6i271i!s1$7S2Ci284fuelpB0128!xL$!{I'6!{L$8Q19Q1:Q1=g03;fS2DO2Q1BQ1QQ1TQ1aQ1cQ1jQ1sQ1wQ1{Q2?g05:dQ2Bg05;CS2E!sd$;Q!#9k,@O2S2FO1S2GQ!sv%?g05;jS2HQ1@Q2FO2Q1!sK$Ig03>3S2JQ10!tk$:g03=SS2K!sZ%<GS2LQ2GQ11Q!sc$f0O2i291x!uG$9S2MQ2FO1g03@cS2N!sj$!sp%1!tc$1f0!sP%Q2KQ2Mg05<iS2OQ2FQ2Fg01EDS2P!t+$FO2O<Q2D!tp$!s9$1@O2O<f:O4Q2Ig05=VS2Q!|y$!ua,AO2S2RO2g03LiS2SQ1>Q1A!sj$RO2!~R&!um&RO2S2TQ2RO3O2!sO$?Q2R!t5$!sO'TQ1@!|s$2!s[&!t9-B!s=$11p-0!s%%!u]'1g030ES2Ug02OmS2Vg05>8S2Wg05>dS2X!#5S$?MS2Y!t4$DO2S2ZQ!s?'@6S2[!s1&_!sx$e!#7i$2S2\Q!sZ$g03;GS2]Q2]Q2D!{a%^O2S2_O3S2`!sK%!sC+2S2aO3O3g05A@S2bO2Q1|Q2VO1O3Q13!s0$g05AlS2c!t'$2PYS2dQ11f2O2S2ef1Q!s5%3O2S2fO4S2gg02Q7S2h!#Ah%2QUS2ig02R9S2j!s;'RdS2kg02SCS2lQ2lg02ScS2mg03KaS2nQ!sQ&Q2kQ!sG$Q!sB$EnS2o!sB92TCS2p!sB;gS2q!u8%URS2r!yL'S2sg03FRS2tg03<ES2u!sL%V\S2v!sL$G!w%+wQ!s9&HO2S2xO3S2yO4g02W?S2zO7Q!tM9Q!tH$!sb'X!su+{g05BJS2|Q2yO4Q2zO7O7Q!uU9!t%Byg02V5S2}Q2s!sq&g03LES2~!s]7f5O6S30!t>$1PQ2lO1Q2i!tFV{Q!tA/!srD!uQ:!tr96O6S31!tOBxQ2tQ2w!tO&S32!tT/!s~97O6S33O8O8O8g02XB!sL,mO2S34g02Xdf0f2Q2Pg00;MS35g02YVS36!~_%!s6$Z6f0f2O2Q36O3dg02Zb!yl%f1O3O4S37i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x2!s4$>i2?4__x3!s4$?i2@4__p!sP%@i2A4__p!sP%Ai2B4__p!sP%B!#414Q!#5Q-1<f1f0O2S38!#51&f2Q38!#5N,38!|7$f!#5B$1?f3!#5^%>f6Q1Af!s@&f8!#;f712=!s+$>!s+$?!s+$@!s+$A!s+$Bf0g05C1S39Q1?Q1@fD!tW+!}X$3S3:f1!#6Y'Df2f3f=O9i2C7__arith!v\$Ci2D2z0!s2$Di2E2H!s2%Ei2F6Hfuel!s6%FO2i2G1K!v=$Gi2H4Hcnt!s4$Hi2I5Hlens!s5$Ii2J2Wf!s2$Ji2K3LA7!s3$Ki2L3LA6!s3$Li2M3LT!#:Z$Mi2N2HP!s2$Ni2O2Hh!s2$Oi2P2Hi!s2$Pi2Q5H!#>$'Q!s+$!x&%!wz%4!s+$5!s+$!t2%7Q10Q2!#Ek$!#>R:Q2]f7O1!#>QBp,1Cg05CNS3;p,2ty!#Do:p,2nxp,4bitsp,2cfp,2wf!#H7$!#G|,retQ1qp,2zcO>Q!szt!#Cw4!#CN$Af@O2f?f>O6f=O3f!{E%>!yY&!{7$<Q1A!ys$E@S3=!z{%!sG&!tn$f1!vL%A!s4+!#M<9!s%/M!#F}0O1O1S3>O1S3?O1S3@O2O2!{b-7!te&!t[,FgS3A!t[3c!t[0c!t[K!s%43?!tm5!t{3BO1!tsDHO!tp3w!tp0!s4%Q!ue7!sV%!#S;,!s9$V!#Kh62Q3=!sF&@!s;-1?!s3'!uy7XQ1IO1S3CO1S3D!uO/EO2!u?1!#S|/3F!t#$2lf!t\1f1O2O1S3G!t;$X!s%'!#Ru$3HO1S3!t>$J!u_'i2R1s!ud$RQ!|Y$J6S3K!{]$g05L2O3!vV%!u;0XQ!u#%L!vb%>!#57$!{p&Q1WQ!t8%MO3Q11Q!tz$Q3GQ3M!v}0R!w5,Q1CQ!tD,MnO3!tA3!t9$!sS'?!s9$HO!tA'!w,&!tM%3J!wL,2nx!wy,2nxg05Oj!#S4%O2Q3AO2Q2S!u5'2pb!#Yy'5QgO!us$!sA6SQO2!#9H$!#Zr$5U<S3Np,1pQ1!t>$@O3!#:/$p,1p!tO,!sc$U\O2S3O!#3i$!tj,zcQ1qO2p,2s!sX+g05W!x7%MO1S3PO2S3Q!s_,!#XY>!s%=!|@$!s$>S3RO1S3S!uU'Q3N!t7&!uQ+2S!x?$Og05Y!xo$?Q3Q!ua%!v3,0W9!#5R&!#VK$!zB$O2!s;%!ym'!vB$!s7$!}B%!sW%!#31T1GQ3R!uOA!s$%S3TO2O2g05Z\g05\FS3Ug05]nS3V!#Xw+rfqg01]NS3W!#]Z+!u?$pO1O2S3XO3S3YO1Q3UQ!s_5`VS3ZO3!#ZD$O3!sM;b:S3[!sM%t!sM>ffS3\O3!#[-+!sQ=hJS3]O3Q1_!sJ=inS3^O3!#YP,!sO:kRS3_!uu&1!z#%u!ut%`!s[=m6S3aO3!|@$!sL%!sI4nZS3b!s~1!x5+!#Z?'n!x#22S3cO3!#8;$!s$/!#<@:rfqO2fpfoO6fnO3fjQ3Y!tW,sfrQ!wh/!s@,tfsQ!w[/!s@,uftQ!wN3!sD,vfuQ!wA+!s=,wfvQ!w41!sB,xfwQ!w#$3`!s=/yfxQ!va-!s?,zfyQ!vW$3cO3fJf|!s>$1!#R@&!#R>&Q2cQ11Q2ef1g02^HS3dQ11O1O4S3eQ!#Q}%!#LAR!#K{?sQ2}Q2x!#K{'fQ32O7S3g!#L%'3gO8Q34Q37!#JZ$!#JN$!#JE$pB012=!s+$>!uH'!#;;'f1!#=Q/f!xw$hQ1Af!#T`$3iO2S3j!#Hn4!#;v+f}fvO3!#G{$!#66&!#;}3|O2O1Q3JO2fR!sA2}O2S3k!th'1Q2UQ2VQ2W!#Wl$!#W#,]Q2^O1S3lO1S3mO2S3n!sJ'aQ2ZO3S3oO3Q2bO2!sk93lO2S3p!s:'_!s[$O3S3qQ!#Wq0O!#Ws'Q2g!xAD!x&>g02W_S3rQ!#Q2%{O3!x:$!#VN$vO2S3!#RkJ3f!#S5Z!yrF!#Ro+t!sVBwQ2tQ2{!sV+u!u0/!tO\!v@,wO3S3v!v2'!sa@3vQ2tQ!v_+O7!#TR$!{nG!s+$?S3w!z5,1?Q1V!#TP%1vO2Q3h!{},3O2Q1Af3f4O2S3x!|@-Q1V!s='y!sK$Q3y!sf$!#Bi,!#R?=S3z!|X-~!{~/OfPfwO6!|g,!#KT-Q3kO1S3{!tA&{!#H'%Q!~;0Q1x!#FK$|g05_V!#M}3+01Af1!#UC&!#5<2dQ11!~n%}!#5+Y3f!#YJ:3O6O7S3~!#4o+f!x#H@S4!#WC'>Q3<!tn$41Q3h!w#4@S42f0Q1Ap+01B!#IS+!s5$fz!#4`&!#X9+!#392_Q3oO3S43!~{2S44!vC+!#8?E!|\C!~l'3EO2S45!|g'46!#^\p4O6S47!#9/$48!t&,!#^lE!tm%@O2!|w'!|sO@!#\:,?f!u]'9Q1>f3Q3iO2S4:Q1Af2!t0$!|;@@f!#Ka$@!x1$O2!#U}'!x@$PfzO5!|;&6!}U-!#uO:+01AO3f!x?$;!#H3$4;!s<%2O2!#^@0!y013pQ43O!y,3!#9$N!|==!wUC!#7R-4<!#eeg!z2+!z/Z30Q!#8Td!#;W$eQ3>O1S4=O2!#A%/!zeM1W!si&>!zm,!#8fS!zw4!#6S'?!#Ah+?f3!{3$Q1>f5Q3xO2S4?!z6&4=!#9$'Q!tX$!#8ZG!{K5C!{K1C!{4@CO3f3O3f1fQf{O!u_%Ci2S1H!s1$Si2T2_H!uR$Ti2U1j!s1$U!{8$|!u/+Q!{s%AQ4;!u1312Ug02N@Q1lf|Q1iQ!$$,&!vB&!#5n,!#GI$!#G?%f!#GY'!#G_&2!sA'O4!s2/O4!#6L_!#?'%!xv'1G!#Z?,X!#Lr0!s%%L!#Qy8O1S4@O2!#5O&PO2O3S4A!zP$v!s9$CO2S4B!|EK!u&E4B!u,'qO2S4C!#DT%x!t04!#B$N!sw%h!u4%D!#7bQ!xA&1?Q1VQ4@!u|$S4Ef!#W5%1Vf2!t{$!s7+@!s:&hO2S4F!#7p<f0p,2zcp,2spfBfCO4!zg%g02[AS4G!#G[$[_S4HQ1^!tF&I!tZ&24!#~d$V1z!tu$V!s>$!#@G1!#@=E!#6dE!xj%SO2S4J!#6o'K!wPI!wJ223!wJ%LQ2}g02\<S4MQ!zh,^O2S4NQ1NO3S4O!wn+!wlA!v/%f0!tq$!wX&!t8%Q4I!}j0=!w8$spfAO2!w1%Q3Tg02\_S4PO6!v]5!}D%!vb,!#J]E!#L2'!u&:!y8'@O2f!#pe$CQ!xY$Q!xI%3<!x='!t[e!va+!t[B4I!t[-3TQ4PO6O:g02^fQ17Q!$6u$}f0!#5?-O!#r/$4!s:05g02`Q!sT$!s>06g02b<S4Q!su,~!su3i2W1X!sz$Wf}O2Q2>p+0!#F1$@O2!#qt'!vJ%1U!#FI$+01AQ1KO3!s;$CQ11f0Q3cO!#rm$VS4Rf6g02ccS4S!sx&!s[%O2Q1KO2S4Tg02eHS4!sw3O6!#X\%4T!sw$!tG0C!sS$Q3I!tG0!#Y<%!tI'Vf8Q!tD+!sX%O2Q3IO2S4WQ4!so3!t?,W!#Z,&!tA/D!sU$Q1G!#ig$4X!uj2`!tG,Yf:!tG,!s^%O2Q4XO2S4Z!tG&!su&4X!tG/Z!#[e$!tE/E!sS$Q21!u`2!#\Q&!tB'[f<!tB,!s[%O2Q21O2S4\!tB&!sr-!tB,\!#]E,!tG/F!sX$Q1n!u^11_!tB,]f>!tB,!sV%O2Q1nO2S4^!tB&!sm-!tB,^!#^x$!t=/G!sS$Q2:!t=2!#_f+!tD'_f@!tD,!s]%O2Q2:O2S4`!tD&!st-!tD,`!#`\/!tK/H!sZ$Q1Y!w'2!#aM$!tG'afB!tG,!sY%O2Q1YO2S4b!tG&!sp-!tG,b!#b?'!tC/I!sV$Q1!{&3!#c+$!tC'cfD!tC,!sY%O2Q1!{'$d!tC&!sp-!tC,d!#cv'!tC/J!sV$!#s-'!{%1X!tE,efF!tE,!s[%O2!$1w,4f!tJ&!sw3!tO,f!sw$!tL0K!sX$Q3D!xS2i!tG,gp+01!xO-!sY%O2Q3DO2S4h!tE&!sp-!t@,h!sp$!t@0L!sS$Q1f!t@2!#3,,ip!~a$!t@+!sY%O2Q1fO2S4j!t@&!sp-!t@,j!sp$!t@0M!sS$Q1m!t@2!$M%,+01OO2O2S4k!tU'p!}P$!tR+!sk%O2Q1mO2S4l!tR&!t&-!tR,l!t&3NO2O2O3g05aJ!#jH,f<Q1}!u@,p+01Jg02h[S4mQ1FQ1LO1S4n!#yC,!#q04!s>/!s/$!$G;2!#F<4og02i>S4pg02iZS4qQ4nQ4oO2dO3Q!tH&YO1S4r!tH$mO1S4sQ4pQ4qQ4rQ4s!sP$S4tQ4mQ!sK&!sV$u!sK-u!sK&v!sx'nO1S4wQ1@!sK'wQ1@!sK&x!$K%,!#}v1!w`%S4yg05c5g05dig05f]p!#3Z&A!#>j&k!xK+Q1Vf0!$2v%V!t%$]Q1^!t#5PO2S4z!xf%{!xf'!su5f0Q!sE-1!#O['!#^Q2g!#?oH!#D-$!s+/!#H^+[O2S4|O3S4}g05hQS4~!t[$N!#d%$50O3S51Q!s<,{O3O3S52Q2|!#JL&}!sE,!t,&w!sN$S53O3O3!#A6A!u\$!#RN/!uh-!v{&!s%%f0!t~%54!$W+%1O2S55O2S56!s8&2O2S57O2S58Q1VQ!sP'Q1V!#mW$!{}%!#RJ4f0!we$!$'n/1p!#_{&Q1V!we$@O2g05i4S59Q4kO1O6Q4Sf<!}X%5:f0O6Q3wQ!#dr-!s}3f`fap+01I!#dx&S5;fcQ4yQ5;O2g02g2S5<!$OF5!}#'2@O1S5=O1S5>!|p+5?f<Q2UQ15g00>]S5@Q14!x]$H!{I%4yO1S5AO4Q1}O3S5B!~c2!|g$!~V5!s/2!~n5XQ!$Z%&!s$?S5C!}:'nQ5C!}:$g02j=S5DQ4v!s%$m!}V$^!}b-^!sN&5j]g05lQg05nE!}<$!|@0!$Rr4VQ5!$+`$IO1S5EO2Q2>f=!v>%Q!v9+1m!yi&^!#Z9$!sD1!vW+zO1S5F!vW+GO3!#f2$!#7E%6!vb$!}b'g060!$TK8!ws,!wp'!tX2!uD$!tY%5BO3S5H!wiRG!s><3LO!wgBO1S5I!wi-I!wA&61eQ4t!s%$!#6R$mO1S5J!$0]&!sX&!s7,!s]'2Qg064Eg0669!wx$g067m!{<9XQ!{4%K!tY,Lf<Q3Hg014bQ5A!t',S5M!~-&5AO2S5NQ!vD6!#<v$]Q5AQ!#Tb$!se-OO2!#3],!sp%FO2S5Pf0!#6n/!#Tr=!#6h>!#5}+xO3Q2|!s7&2xQ!#Si$4N!vd$!#A\$!#5oH!t~2f0O2Q1]f0Q5O!#4y+f0Q5FO1!#4\%5Mg069Z!vY-!#S\g!#]_'!vk&Q!#SlI!sX'!#R<&O3O6g06:C!x~+!x_$!}74Q5NO4Q5HO3S5R!{sL!s28!z'-22O!{qBO1S5S!{s-S!#@6$5DQ!#?g/fO1S5T!#?g+5T!#@^%tg06;ig06=]g06?Q!#4a-1iQ!#4a:LQ!#4Y;3H!#4Y$5P!#4Y8Q5P!s=5!#3\$!#DF1P!#gS$!#3n%G!zD$!#5#AAE!#5#8!}f+!x&81VQ1iQ5NO2S5UO4Q5RO3S5V!x5I!#5#1!xA/o!w~AW!w~-W!#E6'4rQ3M!wp,3M!#D4$5X!x@$x!$gzB+01OO3S5YO2Q5Ag06Bog06Dcg06FWp!#DE&@!xQ&5U!}i+!#Ij%i!x#$S5Z!#CY2!}K3e!#CVN4DQ!#B|$[Q2|Q5[!#BEMS5\!tQ'!#B?+f0Q1hO2Q!#B/$]Q5]!#A_0S5^f0Q5F!$?Y%!#AP+5U!#Fx$59Q5UO1O6!#}X9!#d7D!#|o,!#dYcJO2S5_!#i$3!#uA\!#r1'x!#r%1!#~fG5`!v4&4!#yo&!to$a!$'Z+!}O$Af2!$%\%!#i#9@S5bf0Q1AQ5FQ3@O2S5cQ5FfAfB!#i1&S5df?Q5AQ5dO2Q!#D{<2<O1S5e!}}=1J!{z&5YQ5AO3S5fO4Q5VO3S5gp!#DoS!~@:!#@+Hh!~7-h!#77'5XQ5X!#Dj&!#?z/!s7,!#?z&HKg06J?g06L3p!#?z%Mg!#528!v3BVQ5f!t,,O4Q5gO3S5i!#54K!u~5!#CP94XO1S5jO1!s$GS5k!vD-k!#:,&!vA$xQ5Ug06OLg06Q@g06S4!u{$Q5iQ16!#4i&ZQ!#4i3!$}X%!#S-7QO2O1S5lO2O2S5m!#55'!$nT$5Z!#Rm$5Z!~~,ZO1O6i2X2zL!zk$Xg039UQ1l!vY$!$x\$Q5UQ2^p+01B!$/41g06ThS5nQ2Z!$/?,ZQ2_!$%5%O2S5o!$%:5!$@W[3tQ47!#uHKu!#32%4CO3S5pQ2}!#7>+!$,zY>Q3h!~y%?Q1<f!#w9$!#7W%!#vM$Q57!#{]1!$,{25c!#7]&fA!#u6+3<hS5q!#vQ%5UQ2K!$?v$5rO2S5s!t2$r!#xP$5tO2S5u!sR,1^O2S5vQ5tO2Q2J!t{'?Q!$tu,1!#Tv%g03>XQ1?!$e@$O1i2Y1y!sJ$Y!sP&5sQ5vg03?6!so'!s%/V!s{0!s19!#<@&!z7$g03?\!tJ+@!#t:$!tJ$4O2i2Z1m!s]$Zi2[1n!s1$[Q5U!uy$!zv%UO2Q5rQ1^Q2N!$wK,1!vA$K!tR;0!se&2Kf0!$V{$!$wt$^!so$!$wN$^O2O<OBQ5tQ5t!t='t!$wv$!$z=4!#?_$2S5wO1S5xQ2]!}'%!#{&%!$vv$5w!x~%2K!sC&!#4G,2S5yQ!$zQ,!u4$?Q2LQ5xQ2MQ5wO1Q!$z&DQ2OQ5wQ5w!u$'w!u$%!t]'!wm%f0!#J;-!#{W$9S5{!th,!t;&0!t;,2]!vr&5{g06UTS5|!sR$!uD-!vs'!uq+O<O<p+01IO4Q5yg06V8S5}p+01RO!zB%@!sU&R!vH$!${P2!#4g%S5~!$Zk%!$l{&!s7$!#AG$!vy&~O2S60Q5~!$l~,5~Q!${N,60Q!${N;!tQ%!${Q'Q!{</!$7%$!#4x43p!#4x'!$716!$-5-dQ11f4O2S61!$-3-S62f1Q2fO4S63!$=de!#Az'S64!$6PZ!#66B{Q2t!$xn&IO2S6!$>u'66O7S67!$$vN5[Q4NO3S68!$,V+5pQ4C!#Sw'!$6<Pi2\4__x!$nU$\!s+$!$6J11Q5aQ4?!#5u%1VQ4F!#T[%3O2S69!#N0%S6:!sF$<!$-&%!s'$!$>bA!$6C$\!#7q'!$6I'T!$6I0T!#=89TO2O1S6;!#8L$Fp+01M!$6J+]3z1!s3%]i2^3H!s3&^i2_4cstr!s4$_!s+$FO4Q5ueO9!#>o$g06V]Q1l!#Pe%M!#MYEPO3S6<O2S6=Q5ZQ5F!v'$!sW$6<Q5FO3!#3F,6!$#_$Q5\Q!#K=$l!#K=05`Q!#G-'lQ3@O2Q5l!$16-O<!%8C'g03AgS6?!tw$g03CMS6@Q5ZO1g03E1S6AQ1;Q1^O1Q6>!$fC$iQ1xg06XHQ6=Q5FQ6>!#W[%Ym!uk,N!#mZ-5mQ6AQ2^!uK,!u|9QO3Q5l!ub/O2S6Bp+01C!$zH21!$C12g06[ZS6C!s1%\!#Nz$!yp$D!$VV0]Q3mO1S6EO1S6FO1S6GO2S6HO3S6IQ3q!$VU?6EO2S6J!sM,S6K!sP&!s/+!sY+!t[$Q!tN+6FO2S6LO3!sE'J!$W;%!so&M!sf4I!$E\&n!$Ee+2ZO3S6!}{$O!ty16M!$W|-!s$'!#5w7!$=D&2!s6&61f4!$=2-!#5|%!#DG\31!$;sD!#62D!$7'-!#7KU!$=^-1ZO2S6P!#6:'Q!$=ae6PQ!$=V3S6R!t$f2{!$@j0!#M06!#Lh6S6SO2S6T!tc%!ue+!#V8`s!$[M/!$IrC!$[_[!#J,'S6U!sVA5[!$Qc,TO2S6V!#Vt'S6W!tRX!#;Y$!so+S6X!uXu!xK+4|O3S6Y!vq'!tgAYQ2t!tg,!%7mY!zp&Y!#z,,sO3O3S6Z!un0Q!%;e8Q33!ttBZ!#O80!s$,8!s$/!$NWQ!#?9&B012A!#8Q5!#Oi$4O2Q1?f2!#[~$6[!s3&!{q$\Q1?Q4Ef6!#P5%Vf7!$FK$4!s7-6SO2f8O2!#Fk$!s0%>!$a,-!s^&hO2!#@K%8!#::$]!sZ%6]!zE$!#G-'1VQ6]Q1^O2!s>$!ss2f9!#}A$6^!sd&^!sd5^!#}2&vO2S6_O2S6`!sr%2Sf<Q1?Q6`Q6]O!$qt,!$Q,7!s+;!#B$=!s+$A!#B-%!#jC$!#X8@R!#A~$a!v1%b!un%1\!uS&a!$[3$!$J#$1pQ6a!#BN$CfDfRfSfTfUfVO=!#T$&6\lQ5mQ2Kg03IUS6cQ1EQ1FQ1J!#56$dQ6BO2O1Q1\Q6_O4eO:!#@['Q!#@V$NQ6@Q5mO1Q6BO3!%RN/!$[1>!#=D'3nO3S6eQ6N!#=1'f!sS<6JO3!$[i,!#<x%f!#<x0!#<rG2ff3!#<r1!#L#,g!#<z]0O7S6h!#<}~!#<}&!#<ED!#;e-!u$96WQ6X!#3>-!$Zkch!#K2$iQ6[Q!~o+5!~^+6!#Zg$6j!~r%!~W45!~W/6!{L%k!{D&k!}q+!}n%k!~T,!}HF!$[[;A!|y:S!|y%l!|b,Q6!#It$fDfE!|\%O9!|Z'3H0Q6bQ2KQ6cQ6d!#HSHRO3Q6a!#HS0O2!#K?$meQ6mg03J5!#bt%P!~}/Q6!#cs$6n!t8ISO3Q6!#Ie3o!#_@$p+01F!%]b&!~7&PQ6@Q6nO1Q6oO!%]u'fCp+01Q!tX1;!ss%p!tXITO3Q6;!tX3qfB!%F^3!#WA9!~d$!#WA%!#We;n!#We5!~z-!~AE!}zg!}XQn!#3qN!#HZ@D!#>^/!#BjF4L!#A%+31!~p,!~nT!#>|7!~m%!~j%!#>J+5!#>[$3!#^=+!s=$4!$^'$6r!~C$r!~j&5O2S6sO2S6t!~`,t!#;F%Vf4!$[T$2!#?B$!~eS!#<u+!#4<-!#<x@U!~}%u!z~%v!tc,v!tc&!$y/%AQ6u!#3I-u!#XQ%fGfVfW!#3G&O5Q!$Ww,!~z$f!$Xq8!}U%Q!}U$pO1Q6qO3O2g06^Q!s`'!tR$!}<AUO3Q6u!#X90w!#=HHpO3S6x!$qa?!|mh!|KO6U!#:]e6i!za&3!za+4!za%!#9k&!#:D&3!#:D-4O2S6yO!$nKS!#9n:V!yo%z!yK/z!yK%GfWfX!#^u&!wnB2_O3S6{Q!%12+!#t=V!#@7O6XO!$i}P5a!$#j%!$eC%6:Q3T!$iZ>!v$+HfV!#_H'6g06`?!#:Y+R!|&$vO1!#:/%6wO2O3Q6vQ6wO!|O'SQ6!~D0Q6z!#<j$!#:dHVO3Q6z!#=P13Q1OQ1DQ6dO1!u4%g06af!%rQ%0!#bz&!sw8WO3S6|!y%:W!y%%}!td,6|Q6}!}u1~f!#|,&1x!s+$!%-V/!sz4X!sz$70!#4R$70f0!{%%012V!#c]-70!#c]$70fIfJ!#w]+6cU!tW%O2g06eH!uK:O6!#JS,!uz,!%xm$0giS71!uF+Q6~O4O2O6Q4Gg06g=S72Q!sF%!vS9XO3S73Q70!v7,!s5$!w^04Q72!tP,2!tP/!uj$6i2`1a!uo$`f0!t86Q1V!t;$!sz-3S74g06hl!td8Q40Q!%/K,Y!%/K0Y!zb$O!%/N3!%-}O!%-ED!%,cV1!%SB-!s%=3I!#^B'75!#^W576!%-Rc49Q!%->&76O!%->MY!#nN0Yfg!w5%!%-A&5O!%|t,1!#mE/7!z:$g06jb!xa&Y!|n-77!x5,g06kBS78!#v{%!sA-3S79g06kbS7:Q79O1O2Q!sN+!s{%Z!s{,!s]/;Q7:Q7;O1!%{c>GQ!%}3+S7<Q2>fH!$278!#4k>[O3!~s:[!~s%=O3S7>!|R0!t357>O!$CI6!#6R-7=O2S7?!$Cs97?O!$CsH[O!$Cs,!sn6=!$R4%!s$-2f4!#4/$6p!#7T$f0!wK0[!wK9@g06l;S7A!wB$g06mfS7BQ1lQ7<fI!w0U\!w0<\!w0%CO3S7D!w0CD!w0ECO2S7E!v@;E!w0J\!w0BC!w04S7Ff5p+01X!w6$!$8y?!s8+!$<E7!$9E9!#3h$S7G!#3o4!s$?S7H!$9:+7H!$GO$7Ig06nFS7J!$ZI&rQ1x!$Gw+1x!sN&K!$U~%2!sp$L!}8-XQ!tX,S7!$H[&7LQ7!$H[%7Ng06o8S7Og070lS7Pg072`S7Qp+01TQ7F!$:F+1!%sp$!%t7$0RmS7Rg00GYS7SQ3N!wf6^!wf+S7T!#c&$3Nf0!#XR%O1S7UQ7B!$eg1!sm5]!sm-V!tQ+Q7RQ7Sf0!tI$b!#l[$7!#?a$7X!s}6b!s`2Q7T!$5p$S7Y!sU/35Q1>!sO+f0O1!sD$!s8%f1Q36O3S7Z!#8+$!s<&0!s<$!s[,1!s[&!sK%S7[Q7Z!sD,2!sD0g074Tf0O1f0n20010!s#$12!s-%0i2a1b!ti$a!se$[pB112af0!u9%Q1bO2S7!$Jw'!u0+S!%va%7]!tj+11f2f1O3S7^!u4,11!sO$3S7_!sa,2f1O2S7`!sa$!u;'aQ7^!sI,3f2O2S7b!sI-g0756!tE%!uB9!u=$Z!s+$[!u#&7a!uF$Z!s+$[!$A5%!xm1_!xm-c!x6'!#O^05o!#YR;2`!#YRA!$1d`!#qn'5QO3S7dQ2|Q!$0V+7e!#@dH!$0=%2!$0Q$7f!$lT+!$ls-65O3!$0\'S7g!#pBT!vY0!$pQ'2!#>v-hf3O3S7iQ!$ls0!$A/%[!$A/%S7jQ!$0p'Q1VQ7jQ6y!$^X%!#PX<\!$kh0`!#9\-,1pf4!#A/'!#EF$E!$-8%EQ7Wg075VS7kQ1b!#rJ3!xy-!$&A:2]Q6GO1S7lO2S7mO3S7n!$%z26{!sb4aO3!$&i%O3S7!%[_:6H!s/'L!s/'J!s/'x!sf+O3S7p!#R;1O!$9]9!$9c,5O2S7q!$&d-!%A0/!sY76O2f6!sJ-!#mT/S7r!{Yf65!{Y$Q2|!%Zf,7s!#I^B!#a@@BQ2}Q!%;p+7t!su`!}R&!$'k$JO2S7u!$&t'!%BV'S7v!t3gxQ!$&9&7u!t$+w!t$`!$&<%!$+m'7x!su`5!tl$!%]~'S7y!suC3!wEE!$$~[!#5z,z!%Vk:8O6S7{!%aPg5!#OH&!vBB2!$&/1S7|!$$2-!#`CU\i2b4__x!&0$$bi2c4__x!&00$c!s+$@!#4}8!#7E'!#Y,-7}f2O3S7~Q1?f6!$$W$80Q1?Q6jf7O2S8!%ba&3!$$I$!s:$!$$L&4O2S83!sG&6f7O!%c&$S84!#QH$!sT%5!#Z&'f:O2S86f=O2!#uP1Q1Vf8!#8]$1`!#b:':O2O2S8!s~$AQ87!#Co%S8!&6d8!s+A!$#n<!&KO$c!#ST+Ap+0!&WV-S89!&1L%2zc!sB0!#9g22f^f`fafbfnfo!#NA$?!#9x%2O6Q3NQ7V!#E1$8:Q7kQ7V!#9rA7o!#8o77nQ7p!#c`3!#8K,!#7:D!#?2-!sH:!}fD!#5BD!#4bD!#45a!%-%'65O!#4@18;!#4@~!#4@B!#:d+8<Q!#3}i7f!#3}G7f!#3}28=!#3}b!#3u$!#3mD7iQ80Q81Q82Q!~z-8!~z+>Q!~p/9O2S8?!~p487!#Ho$8@!~Z&@!~Z+A!~Z~0Q!~H0!#E1,^!~HR4SfJ!%>u$8Bf?!%2D%X!#R]$p+01MQ2>fJ!#YIT]!#YI;]O2O1S8CO3S8!#YIB8!#YID8CO2S8!#YI:8!#YI87V!sT9!#Y/58FO2S8Gf6g077DS8H!#:?&UQ8GQ1}Q3WO3Q3XO3S8I!#Q>%!sE0!&'N,S8J!sH7!&'V,S8K!sH7!&'^1S8L!sL7!&'f&S8M!sE7!&'n/S8N!sJ7!&'v&S8O!sE7!&'~+S8P!sD4!&+'&S8QO2S8RO2S8SO2S8TO2S8UO2S8VO2S8WO2!%EV'fJQ8FQ1!%HZ&S8XQ4e!sD&3!s2$!$_x$3XO2!zk&!%IH'8YfA!%E''1D!s+$1g04kPS8Z!s}/2f0Q8Yi2d1en10112900021012d0!%Jc$e!sl&8X!s5&4S!uL$!t:,[Q4!t{3!tJ4Q8ZQ1}!tE1[!t@41!t1&8IeQ8HQ8JQ8W!v-3IO3S8\Q4c!s?%!yW%Q4c!v+%!yf&!v/'IO2S8]fB!t^8!st%!tY$]!us5!zX'!uv+\!s8,!uy&!t+$^!ut,I!uo>!t7&^!uj5!s},8J!um%KQ8V!um3YO3S8_Q4a!um,tpQ4a!um,t!um,YO2S8`fC!um<Y!t\%`!um9t!um/_!s8,!um&!t+$a!um,Y!um>!t7&a!um9!s}%8K!um%LQ8U!um22:O3S8bQ4_!s?'!~I'Q4_!$l:&!~\+!uu&2:O2S8cfD!uu;2:!td%c!{Y6!#3R,!uy+b!s<1!u}%!t4%d!u}+!%WE/!u}2!t?'d!{X6!t%08L!v%%MQ8T!xp3nO3S8eQ4]!s?'_Q4]!uz'_!xj+nO2S8ffE!xj<n!tZ%f!us7_!ul-e!s5&!xd&!s~$g!xd,n!xd>!t1&g!ue7!sz$8M!u^%NQ8S!xa31O3S8hQ4[!{P'!#7?$Q4[!{R'!#IK&!x]&1O2S8ifF!x]<!#3v%i!{T7!#8D&!um+h!s:/!xY&!t0$j!xY,!#58=!t;'j!{X7!t#,8N!uw%OQ8R!uw24XO3S8kQ4Y!#8;&`Q4Y!#8;&`!um'4XO2S8lfG!um;4X!tX%l!#8#6`!uh-k!s5&!uc%!s~%m!uc+!%c[/!uc2!t1'm!#7p6!sz$8O!u^%PQ8Q!u^23IO3S8nQ4!#5B%!&N&$4!%$C%!#<;$!ub&3IO2S8ofH!ub;3!#6]%o!xQ72pb!ud-n!s7+!uf%!t&%p!uf+3!#7l=!t5'p!xK7!s|&8Pe!}p3KO3S8qQ4!xX'3cQ4R!x?'c!}p+KO2S8rfI!}p<K!tL%r!x?7c!uY-q!s5&!}p&!s~$s!}p,K!}p>!t1&s!x?7!sz$8QeO4!s$1!'$F\!#AU$O:eS8t!y43DO3S8uQ4g!s?'iQ4g!#5E&i!y0+DO2S8vf@!y0<D!uH%v!#5E6i!vS-u!s5&!y+&!s~$w!y+,D!y+>!t1&w!#5E6!t1-!#D=+DO!'&g$S8xeQ8xeS8yf8!$A0+Zf6!$A00S8zeQ!s&2f9!'&Y%6!'&Y'8{eQ!s&2f;!$+[+6!'&l08|eQ!s&2g077!&w5$Vp+01]!#\U,8}!s>$!sr'7Q!$sn@f0!''?$i2e!xy&B012ef4!y1'f1O6O8!#Mj$ODi2f4Hend!sL$f!#v`$:Q7@O1Q!$$Y%Q36!$$T'!#}H17IQ!#{V$7KQ7NQ7OQ7PQ!#zLAQ7U!#tU%!#x_,!#yA/X!sF5!sf0Y!sF/!#xp5!#xM+f!#x&$S8~!#R+$!s<&0!#y;,!#xp&!#v[,90Q8~Q!#xp/!#vV/8;!#xp<!td$aQ35Q9!#SB$af0Q!#x`5]!tQ%7:Q7^O1S9!$=K%!s7$_O!ua+`!#zX-92Q9!s@+b!#zT08\!#x:C!%31&!tY%92!tm$Y!s+$9f0Q7c!#r'5!#pi2{Q!#x{$2\!$u&-!$HU6!#wpBg079=S93!#_E9O6S9!$RCD!#[]+!so;gO6!#ZO[!#ZC37iQ39!wS'5Q4?!#3e&!#w>,2!#e_$69O2S96Q6y!#w>,96Q6sO2O3!sm+!#YaK!$9_/`!$9_0!#w`4p+01Y!$H{&!#we5Q7k!#}R2!x^9!uU$!#w]-7l!$?k%97!#v[6!y<+!#wL&98!#wL97m!#wU<e!#wL-99!#f#^!y-;sO6!#f@~!#f@n!#rz}7z!#d:@65!$xb/!#e],!#qAd!s+$!#dB%Q!zH57~!|3+!#dB/84!#d1%86Q1Af:f9O2O2Q!#o<x!&5~%!#nyW>!#cW,!#nn&Q!}$>98!|6897Q99!#nk`!#6GD!{Q~!{QP!#n3}8<Q66!{#-!#lCp!xG695!zv1!#l%&8?Q1Af9!#wF$Q!#kXx!zv0!#kOQ!zv0!#kE7^Q8}!#Gv$f!s6$Yp+01XQ5q!%HL3Q8}O2S9:O1S9;p!$8M$Q!%HE'9:O2S9<!%E@%_O1!%Lw%!#<c$!%H8,9;Q9<!%H3I9:Q9:!#Ks%9:O2!%Fg$_!t3,!%G4/!tC$S9=!%J[<]O2S9>O1S9?!%H|%!tw%!u<,>O!%J[,_!%J[19@!uI:?Q2MQ9>O!%J[J9>Q9>!uN'>!%J[,_O1Q!%J@'_O1O!%J@>Q!%J;$!v,/9=!%J+&WO4Q9@Q!%J#$`!%J#1`O!%J#6!#Ku%_!uj1A!%J41!s7$!#Aa$!vR&AO2S9BQ9A!%J4,9A!%J4-9B!%J4<!tD&`!tD/O2!t,$!%Ko5aO2S9C!ta3C!ta3CO2S9DQ9C!ta/C!ta0D!%Ko@!$?~%!'HB+!%-H6!&b34!#Gw&6JO3Q!%=C+!%L%:!%Kb$!%#A/3!s625Q7q!#Uw%!$8jB!$rXO!%2;B!&Ri%IO2S9EQ2|!%Zl%65!&-I$9F!#?-+!#}]V9FQ!&Jx/7{!'DlG!$u3P!$4l89O6!uqBx!uf07dO3S9G!ufbG!uf1!tj::O6O!'Glb9E!%9n,wQ5Q!%|H+!s}B9!%R0Z!uD:;O6!#=?04<!#=9g!$xm&B012Bi2g4__p!%QF$gi2h4__p!$7{$h!}tCS!&`l$!~q$f4Q1<!$MT%9H!#3?-HQ1@O2!%+u$!sZ&!$_q%f1Q1<f4Q7}O2S9I!s[/I!s[%!#FP$1?f6!sK$!#Ps'f5!#5G+f6!#PT,Q1>f=Q1A!$8U$!sb%5f6!%,pY!#?0-!'GN/!s+$g!s+$h!#QE-d!tr'!'Hf$!'6F%!#7V4d!#7V13:!sP4!su&O2!'H>+!s`%!#9{$fO1f3f2f4f6f8p+01]!$+f&i2i3z1!#]l$ii2j3H!s3&j!s+$]!s+$^!s+$!%T;+!xC&!%y9=!{Z:3!|pU!$E1'5QO3S9JQ2|!&k~+!#QCD!''_,!$4p\9J!$4pG9J!'R0/!&aXT!zn$5zf1!zb/3jQ!$3k'7hO!$rY$h!'Nx$!zT;!$Pp0^f2!#@5%!xb%p+01UQ!#i631mO3S9K!tX+f!&Il/!zJ&^!zJ1O!&Cok!$UF:7dO3!&Bfh58!#\?'!&BR&!vo$!&B4>!#Io2O!&B4'!#ju3!v`%2f0!#p&%mO2!#l/6!vp-8}!#C}$L!#k7+9KQ!s5%!#oo%mO2S9M!#oo+m!#oo=!tK%9M!#lB5!t1/!#lB'1mO3!s@$S9NeQ9N!#rc3fO3S9OQ4i!#gs+4i!#o6&bO2!#LU%!v&:f!#my$B!u{7!#u4,9O!s5&!uh&fO2S9P!uh,f!uh>!t1%9P!#o+6b!uh7fO3!s@$S9QeQ9QeQ8yf9f;f4!'tB/!'sL2!#oc'!&bY%:!$z0$!'rp,25Q26Q27!|h$f7f6f5f4g079a!#p-%bf>!#p00f@f3O:f2f1f0O8pB!#h<%!s+A12!s+%1OA!zE$XODi2k5Hmore!s?$kf0O1n200112R01021112d1112[!sW$R!s+$!&ts$Hi2l2M!&:v$l!s+$Si2m3HAG!s3$m!s+$Ji2n3ZRs!s3$n!s+$I!sj-XODOBOI!&Jh$3DO2f2O6OBO=OBQ!&Jr$OBO!sW%M!s+$!%|h$Ki2o3LSP!s3$oi2p3LG!s3%pi2q3LT!s3%qi2r3LA!tq%ri2s3LA!&>f$si2t3LA!#eo$ti2u3LA!}P%ui2v3LA!#5@$vi2w3LA!$_5$wi2x1!uw%x!s+$mi2y3HST!s3$yi2z4HCr!t-%zi2{4Hl1!#Tq${i2|4Hl1!sn%|!'Be:{fzO2fyfxO6fwO3!wX%w!s+$v!s+$u!s+$!']G$!#sd$r!s+$q!s+$p!s+$oO4i2}5Hret!%'_$}i2~4Hre!s]%~i305HprompB0130i315Hspal!s5$1i324Hs!'b,$32i335Hz!sR'3i343Hs!t5$34i356Hpcei!s`%5i363Hp!yu$36i374H!s{'7i383Hpb!s3$8i395Hro!sz&9i3:3Hnx!s3$:i3;6Hbits!tN%;i3<5!s6$!s5$<i3=4HtyD!s4$=i3>4HtyC!s4$>i3?7Hlens15!s7$?i3@7Hcode!ss&@i3A6H!#w>'3Ai3B5Hof!sE&Bi3C4Hof!sC%Ci3D3Hwf!s3$Di3E3Hc!s3%Ei3F3Hl!s3%FfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!~&'f3!}a&Ii3G4C_lfi3H4C_cfi3I4C_wfi3J5C_ofsi3K6!s/$2i3L7C_!u&$i3M8!s1&2i3N8C_!uc%i3O5C_tyCi3P!s/$Di3Q6C_bitsi3R7!s0%2i3S4C_nxi3T6C_roomi3U4C_pbi3V5C_pali3W4C_p0i3X7C_!xH$i3Y4C_spi3Z6C_zromi3[5C_sp2i3\6C_s!s^$]6C_p!sC$^5C_reti3_6!s/$2n>0!s#01!s,&I113G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_i3`2C'pB213`pB012G!s+$!'&=$I!s+$J!s+$!'fw$L!s+$M!s+$N!s+$O!s+$!'f9$!'ejGi3a2I!t-$3!%2c$8f0O!sN%8o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_phase_s : forall Rb l M MD T,
  0 < codes -> m_halted MD = None -> PR Rb l ->
  mem_wr R_segs M (sp - 192) 192 ->
  mem_arr 2 R_segs M (p + 168) 320 lf ->
  mem_arr 2 R_segs M (sp + -136) 16 (fun _ => 0) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost R_segs M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf ->
     mem_arr 2 R_segs M' (sp + -136) 16 cA ->
     realizes R_segs (zcfg R_segs 95916 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs 95860 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T Hc0 Hh HP Wf Hlens Hcnt K.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (Hcnt0 : mem_arr 2 R_segs M (sp + -136) 16 (cnt 0)).
  { eapply mem_arr_ext; [exact Hcnt|]. intros j Hj. cbn beta. unfold cntK. rewrite itm_count_k_0 by lia.
    rewrite it_zero_count_spec. reflexivity. }
  clear Hcnt. zrebase.
  zbr Rfd false.                      (* [comment removed for export] *)
  zstep Rfd. zstep Rfd. zsetreg (2 * codes) ltac:(symmetry; apply zext32_x2; lia).   (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ =>
    eapply (count_loop_s (Z.to_nat codes) 0 Rx [] Mx MD T) end.
  all: try first [lia | assumption | close_pregs | zreg].
  all: intros; rewrite cntA_eq in K; eapply K; eassumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition Kmax (bitsv : Z) (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kA7 = bitsv -> zget_l R' [] kT0 = mx -> zget_l R' [] kT2 = cA 15 ->
    2 <= mx -> realizes R_segs (zcfg R_segs 96196 (zupd R' []) M MD) T.
Definition Klow (bitsv : Z) (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kA7 = bitsv -> (forall j, 2 <= j <= 15 -> cA j = 0) ->
    realizes R_segs (zcfg R_segs 97504 (zupd R' []) M MD) T.

Lemma max_stage_2 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 2 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96180 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 2) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 2) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KL Rx) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 2) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 2); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 2); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_3 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 3 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96160 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 3) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 3) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_2 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 3) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 3); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 3); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_4 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 4 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96140 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 4) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 4) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_3 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 4) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 4); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 4); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_5 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 5 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96120 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 5) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 5) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_4 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 5) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 5); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 5); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_6 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 6 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96100 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 6) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 6) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_5 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 6) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 6); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 6); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_7 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 7 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96080 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 7) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 7) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_6 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 7) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 7); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 7); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_8 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 8 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96060 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 8) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 8) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_7 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 8) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 8); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 8); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_9 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 9 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96040 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 9) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 9) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_8 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 9) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 9); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 9); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_10 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 10 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96020 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 10) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 10) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_9 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 10) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 10); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 10); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_11 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 11 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 96000 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 11) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 11) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_10 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 11) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 11); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 11); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_12 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 12 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 95980 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 12) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 12) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_11 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 12) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 12); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 12); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_13 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 13 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 95960 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 13) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 13) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_12 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 13) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 13); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 13); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_14 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 14 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes R_segs (zcfg R_segs 95940 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 14) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 14) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_13 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 14) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 14); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 14); [lia | lia | exact Hz | exact NZ].
Qed.

(* [comment removed for export] *)
Lemma max_entry_s : forall Rb l M MD T av,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = av ->
  mem_arr 2 R_segs M (sp + -136) 16 cA -> mem_u32 R_segs M pb bits ->
  Kmax bits M MD T -> Klow bits M MD T ->
  realizes R_segs (zcfg R_segs 95916 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T av Hh HP LA7 Hcnt HB32 KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 15) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd. zsetreg bits ltac:(symmetry; apply swrap32_small; lia).   (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 15) 0) as [Z0|NZ].
  - zbr Rfd true.
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_14 Rx [] M MD T bits) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. replace jj with 15 by lia. exact Z0.
  - zbr Rfd false. zstep Rfd. zstep Rfd.   (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 15); [lia | intros; lia | exact NZ].
    + unfold mxA. rewrite (mx_found _ 15); [lia | lia | intros; lia | exact NZ].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).

Definition Kleft (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kT0 = mx -> zget_l R' [] kT1 = mn -> zget_l R' [] kA7 = rt ->
    zget_l R' [] kT3 = (if mx =? 1 then 0 else 1) -> zget_l R' [] kT2 = cA 15 -> 1 <= mx ->
    realizes R_segs (zcfg R_segs 96256 (zupd R' []) M MD) T.
(* [comment removed for export] *)
Definition Kmax0 (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> mx = 0 -> realizes R_segs (zcfg R_segs 97540 (zupd R' []) M MD) T.

Lemma mxmn_facts : 1 <= mx -> 1 <= mn <= mx /\ mx <= 15 /\ 1 <= rt <= 15 /\ mn <= rt /\
  rt = (let r := (if bits <? mx then bits else mx) in if mn <? r then r else mn).
Proof using C zc ret sp pb p wf cf nx ty.
  intros H1. pose proof C as C'. open_itc C'. pose proof (mx_range (cntA lf lens_ofs codes)) as MR.
  pose proof (mn_range (cntA lf lens_ofs codes) mx ltac:(unfold mxA in *; lia)) as NR.
  unfold rootA, itm_root. unfold mnA in *. unfold mxA in *.
  set (mxv := itm_max (cntA lf lens_ofs codes)) in *. set (mnv := itm_min (cntA lf lens_ofs codes) mxv) in *.
  destruct (Z.ltb_spec mxv bits); destruct (Z.ltb_spec bits mxv); try lia_std;
    destruct (Z.ltb_spec mxv mnv); destruct (Z.ltb_spec bits mnv); destruct (Z.ltb_spec mnv mxv); destruct (Z.ltb_spec mnv bits); cbv zeta; lia_std.
Qed.

(* [comment removed for export] *)
Lemma min_loop_s : forall fuel m Rb l M MD T r7,
  (Z.to_nat (mx - m) <= fuel)%nat -> 1 <= m < mx -> 2 <= mx <= 15 ->
  (forall jj, 1 <= jj < m -> cA jj = 0) ->
  m_halted MD = None -> PR Rb l ->
  zget_l Rb l kT1 = m -> zget_l Rb l kA6 = sp + -136 + 2 * m -> zget_l Rb l kT4 = mx - m ->
  zget_l Rb l kT0 = mx -> zget_l Rb l kA7 = r7 -> zget_l Rb l kT3 = 1 -> zget_l Rb l kT2 = cA 15 ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  (forall R', PR R' [] -> zget_l R' [] kT1 = mn -> zget_l R' [] kT0 = mx -> zget_l R' [] kA7 = r7 ->
     zget_l R' [] kT3 = 1 -> zget_l R' [] kT2 = cA 15 ->
     realizes R_segs (zcfg R_segs 96248 (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs 96220 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#'rlp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g03AHS10g04o8Q10g002]S11g01S<S12Q11O!s3$iS13g00>=g01TIS14Q11O2S15O1S16g01TnS17g01VQS18g01WGS19Q11g04oYS1:g0503S1;g00C_S1<g07;Mp,2lfp,8lens_ofsp,5codesO3S1=f6O2O1S1>f7O2g03G9S1?g02?hS1@g006bS1Ag007@S1BO1!sL'TS1Cf7Q1=O2O2S1DQ1?Q1@Q!sQ$F1S1EQ1BO1O1S1F!sK$S1G!sF$=!sI&VS1HQ!s%&!sO&IO1S1JO1S1K!s{%LQ11!s~+!sM$f0O2S1MQ1Cf0f:O2O2g00;mS1N!uz$00jS1O!s1$7==!um?Pf1O3S1Qg00?=S1RO3S1SpB1000i202jjpB1120S1TQ1Ng01XkS1Ug01YMg01Z0S1VQ1E!s%4!u?&WO1S1XO1S1YO1S1ZO1S1[!sA%\!xV$ZNf6!s/$[ES1]Q1\O!t\$^g050SS1_p,1p!u/6p,2pbp,2spp,3vg!s+$tpg052ES1`p,2tyO1f:f9O:S1aQ!v3&1[gS1bf;f:g07>nS1cO3f<O3S1d!sI%Q1bf<f;g055kO3g000MS1eQ1e!t9$g02D<S1f!u]-HQ!uT%gO1!s$%S1hO2S1ig055NS1jQ1Ff!y/$O3S1k!t4,=f<g07@RO3Q1<Q1=f>!sI%l!sI,>f=g053jS1mO3Q1=O3S1n!sE,?f>g057OS1oO3f:O3S1p!sD,@f?g07B6S1qO3!yJ'O3S1r!sJ,Af@g07CZS1sO3Q!yD$Q1PQ1KO3S1tO3S1ug02GgQ1Fg02AjS1vf@Q1i!su$!x>$w!s\+O2S1xO6S1yQ!}{&Q!x'RQ!w~,0g02C\S1zQ!~M%{O:!u+,1Q1{Q1cO3g07E>!{@?|O3!s],2!s]$!vh'!s>,3!s>$oO3fB!s=/4!s=$!vZ0!sC,5!sC$!vS$tO3g02INS1}Q1vg02K6S1~p,2fxQ1v!sc$!yC/!s%8E!s21!|I%20O1S2!yl&!yt+22O1S23O1S24!s=/5g02L[S26f6Q1{O2fHfGO6fFO3!~$%!s+Ai212R'!~F$1S27Q!uB$Q!u=8!tw-22!tk38Q26fDfCO2fBfAO6f@O3S29!tQG!s+Yi222r7!u/$2i231T!s1$3i242MD!s2$4i251M!s1$5i261l!s1$6i272Rb!s2$7i281m!s1$8S2:i294fuelpB0129!x_$!{6'6Q17Q18Q1!s=%:Q1>g03;fS2;O2Q1DQ1LQ1TQ1^Q1aQ1dQ1kQ1lQ1nQ1pQ1rQ1uQ1yQ27g05:dQ29g05;CS2<!sp$;!~e&EO2S2=O1S2>Q!s}%@g05;jS2?Q1RQ2=O2Q1RO2S2@g03>3S2AQ10!t^%g03=SS2B!sZ%<GS2CQ2>Q11Q!sc$f0O2i2:1x!uQ$:S2DQ2=O1g03@cS2E!sj$!sp%1!t^$1f0!sP%Q2BQ2Dg05<iS2FQ2=Q2=g01EDS2G!t+$=O2O<Q2;!tp$!s9$1RO2O<f>O4Q2@g05=VS2HQ1R!u\&FO2S2IO2g03LiS2JQ1?Q1C!se$IO2!|w&!uh&IO2S2KQ2IO3O2!#;J%2I!t0$!sO'KQ1RO3O2O2!s[&!t4%G!s8$11p-0!s%%!uS'1g030ES2Lg02OmS2Mg05>8S2Ng05>dS2!#;~$5?MS2P!t/$;O2S2QQ!s?'@6S2R!s1&_!sx$f!}m%2S2SQ!sZ$g03;GS2TQ2TQ2;!|,%UO2S2VO3S2W!sK%!sC+2S2XO3O3g05A@S2YO2Q1zQ2M!#3}$3!s0$g05AlS2Z!t'$2PYS2[Q11f2O2S2\f1Q!s5%3O2S2]O4S2^g02Q7S2_!#B1%2QUS2`g02R9S2a!s;'RdS2bg02SCS2cQ2cg02ScS2dg03KaS2eQ!sQ&Q2bQ!sG$Q!sB$EnS2f!sB92TCS2g!sB;gS2h!u8%URS2i!yB'S2jg03FRS2kg03<ES2l!sL%V\S2m!sL$E!w%+nQ!s9&BO2S2oO3S2pO4g02W?S2qO7Q!tM9Q!tH$!sb'H!su+rg05BJS2sQ2pO4Q2qO7O7Q!uU9!t%Bpg02V5S2tQ2j!sq&g03LES2u!s]7f5O6S2v!t>$1]Q2cO1Q2`!tFVrQ!tA/!srD!uQ:!tr96O6!tLBoQ2kQ2n!tL&S2w!tQ/!s{97O6S2xO8O8O8g02XB!sL,dO2S2yg02Xdf0f2Q2Gg00;MS2zg02YVS2{!~W%!s6$Z6f0f!~V${O3dg02Zb!yi%f1O3O4S2|i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x2!s4$?i2@4__x3!s4$@i2A4__p!sP%Ai2B4__p!sP%Bi2C4__p!sP%C!#4-4Q!#5I-1<f!#ID$2}!#5%&f2Q2}!#5F-}!|4$f!#5:$1@f3!#5V%?f6Q1Cf!s@&f8!#;o712>!s+$?!s+$@!s+$A!s+$B!s+$Cf0g05C1S2~!#K#-!#70'f!}Z$3S30f1Q1=fIf2f3fAO9i2D7__arith!v\$Di2E2z8!s2$Ei2F2H!s2%Fi2G6Hfuel0!s6$GO2i2H1K!v=$Hi2I4Hcnt!s4$Ii2J3LT!vf%Ji2K3LT!ve%Ki2L3LA7!s3$Li2M3LT!#:?$Mi2N3LT4!s3$Ni2O3LA6!s3$Oi2P3LT!wj%Pi2Q2HP!s2$Qi2R2Hh!s2$Ri2S2Hz!s2$Si2T4Hm!x`&Ti2U2Hm!s2$Ui2V5H!#>X'V!s+$!sM%!tn%!tM%5!s+$!tL%!ty%8Q10Q2:!xg$!#?0=Q2Tf8O1!#?/Np,1Cg05CNS31p,2ty!#G3:p,2nxp,4bitsp,2cfp,2wf!#Hl$!#HY,ret!#F/0!#F8-!#El$32O1S33O1S3!#EV%S35O1S36p,2zcO>Q!tYm!sz&!#Ed4!#E>$FfEO2fDfCO6fBO3f!|l%!#S%$R!|^$37Q1!{B%E@S38!|J%!sG&!tn$f1!w7%C!s4+!uv:!s%/[!#Ft0!u|'9O1S3:O2O2!#Eq&W1i!|m$W!tg&!t],FgS3;!t]3c!t]0c!t]K!s%439!to7!ty/<O1S3=O1!t{,!tv:HO!ts3w!ts0!s4%Q!um/!sp'!sV%!xm+O2!s9$e!#Nh62Q38!sF&R!s;-1@!s3'!u|7HQ1WO1S3>O1S3?!uT/@O2!u?1!sz,O2S3A!t#$2lf!t\1f1O!{A$BQ1K!x1,X1s!uG$XQ1Ng05J6S3C!{E$g05L2O3!v9%!tv0HQ!tb%D!vE%?!#6A$!{X&!sH$IO1S3EO3Q11Q!t]$Q3BQ3E!v`0X!vp,Q1NQ!tD,MnO3!tA3ZO1!sS,!#7f'!tA&!vh&!tM&K!w/,2nx!w\,2nxg05Oj!#T0%O2Q3;O2Q2J!u5'2pb!sO$1pg05QgO2!#Rn&!sA2SQO2!#:W$N!#GG$U<S3Fp,1pQ1wO2Q1RO3!#;>$p,1p!tO,!sc$U\O2S3G!#3Q$!tj,zcQ36O2!~z$!s='g05WG!ua$[O1O2S3H!s\,!sO$!|IT!{x$!s$>S3I!xA%N!x#$F!t4&!uK+2J!x9$Gg05Y!sN$@Q3H!u[%!v,,0W9!#6g&!#\5$B!t'$2!s;%!yg'!v<$!s7$!|w%!#7@=!uLDI!uLA!s$%S3J!#ax$5Z\g05\FS3Kg05]nS3L!#XE+wfvg01]NS3MO3!#^S&Q1fQ35!wJ%NO3S3OO1Q3KQ!s_5`VS3PO3!#[:$O3!sM;b:S3Q!sM%t!sM>ffS3!yb$!#[|&!sQ=hJS3S!u$$!z%&!#Z53EQ20O1S3T!v3-2Q1jQ1F!#4s/O2S3U!t7=inS3VO3!#\r+!sO;kRS3W!vb&!t]3EQ!tU,S3X!vx%Y!sr=m6S3ZO3!}>$!sL%!sI4nZS3[!t=:!#\n&33!y'22S3\O3!#8t$!s$/!#<~:wfvO2fuftO6fsO3flQ3O!tW,xfwQ!xl/!s@,yfxQ!x_/!s@,zfyQ!xR3!sD,{fzQ!xE$3U!s=/|f{Q!wK1!sB,}f|Q!w>$3Y!s=/~f}Q!va-!s?+p+01@f~Q!vZ$3\O3!s=$!#9N'!~Z$O2S3]g07FnS3^!#=I$!}x&Q1QO2S3_!s4$Q!#9{-!sm$1Q2LQ2MQ2N!#VU$Q2V!s/'XQ2QO3S3`O3Q!#Ub0S3a!#Ue&Q!#U`&^HS3bQ11O1f!s;&Q2\f2Q!s;&O4O4S3cQ!#U^%!#OzR!#O_?jQ2tQ2o!#O_&3d!#P7Dt!#T-%20O2S3e!#Sv'S3f!#Ra_3e!t&$i!s2$@O2!tb+g!s},!uY9!u+Gk!t$':!t$+O7O8O8Q2yQ2|!#Pj$!#P^$!#PU$pB012>!s+$?!x]&!yO&@f0f!|b$Q1@f2!tz$!#F4+!ye$hQ1Cf2!#B42!#O11!#@e+!#kI'f3O3S3if1fOO4!#NN&Y1H!s1$Yi2Z2_H!t`$Zi2[1j!s1$[!uL$]!tk$_Q1CQ1Q!#CU4[Q3^p+01C!{D0!tD&!s?%3S3j!#;:%j!{Q026!sG$p+01BO2!#Lp&g02[AS3kQ!|v+D!sM$Q1Y!|t&NQ11f0!}+$i2\1!#N\$\S3lf3g02ccS3m!t&&!s`%O2Q1YO2S3ng02eHS3o!s|2O6!~6&3n!~&%!tL/E!sS$Q1J!tL0!~n&!tI'pf5Q!tD+!sX%O2Q1JO2S3qQ!t?%!so-!t?,q!#3_&!tA/F!sU$Q1E!#D?%r!uo2Y!tG,sf7!tG,!s^%O2Q3rO2S3t!tG&!su&3r!tG/t!#5?$!tE/G!sS$Q1HQ!#O1$u!uh2!#63&!tJ'vf9!tJ,!sc%O2Q3uO2S3w!tJ&!sz&3u!tJ/w!#7#,!tO/H!sX$Q33!uf2U!tB,xf;!tB,!sV%O2Q33O2S3y!tB&!sm-!tB,y!#8Z$!t=/I!sS$Q21!t=1!#9H,!tD'zf=!tD,!s]%O2Q21O2S3{!tD&!st-!tD,{!#:>/!tK/J!sZ$Q20!w'2!#;/$!tG'|f?!tG,!sY%O2!#5w%}!tG&!sp-!tG,}!#;y'!tC/K!sV$Q1W!tC4g!tC-~fA!tC,!sY%O2Q1WO2S40!tC&!sp-!tC+4!sp+!tC0L!sV$!#V#'!xI1N!tE+41fC!tE,!s[%O2!#ec,42!tJ&!sw3!tO,2!sw$!tL0M!sX$Q1X!xS2t!tG,3fz!tG,!sV%O2Q1XO2S44!tB&!sm-!t=,4!sm$!t=0N!sS$!|R$rO1S45!tE2!#y#&!tJ'6f|!tJ,!sc%O2Q45O2S47!tJ&!sz&45!tJ/7!sr,!tO0O!sX$Q3?!xQ1!vl$!tD&f~!tA,!sU%O2Q3?O2S48!tA&!sl-!tA,8p!xy$!t>1P!sU$Q32!u_2=!uZ,9p+01!yi-!sY%O2Q32O2S4:!tB&!sp-!tB,:!#}%$!t@/Q!sS$Q1EQ1JO1S4;!tH2<Q1=p+01SO2!tR'p+01!ys-!sh%O2Q4;O2S4<!tO&!t#&4;!tO/<!sw,RO2!tY2R!s]$Q1g!tQ2eQ1i!#JA%+01TO2!tY1E!tY,!sh%O2Q1gO2S4=!tY&!t#-!tY,=!t#3S!t#%!ta0S!se$Q1I!xn4U!tQ/G!tQ,!sX%O2Q1IO2S4>!tQ&!so-!tQ,>!uF%3g05aJ!#I[,f@Q1{!u/,p+01Pg02h[S4?Q1VQ1ZO1S4!#V~$!$$['!s%2!$%07Y!#K@1!s$4S4Ag02i>S4Bg02iZS4CQ4@Q4AO2dO3Q!tM%20O1S4DQ1AQ4;O1S4EQ4BQ4CQ4DQ4E!sP$S4FQ4?Q4DQ1w!sC,1w!sC&G!sp&33O1S4HQ1R!sK'HQ1R!sK&I!wd$wQ1x!w6$g07Hlg07J`g07LTp!#7R&A!ww'!x<1UO!{u$J!w}+Q1ef0!#uY$4K!sT3V!sT%L!xC'!sz&!se-f0Q!sE-1!#E?$!#JL$!#JG0Q2\f1!#J2+S4M!#J0+!#F|=g02W_S4!y/%!s+$2o!#G2%1hO2O3S4Og05hQS4!#zo$!sA%FO2S4QQ2nO3O3S4RQ2sQ4R!#tM&!#GZM!vA&!vD&hO2S4S!v>%!#Gk$S4TQ4TO3!#GA1+01V!#[u%!#G/$Q1e!vU$RO2g05i4S4UQ4JO1O6Q3mf@!}P$f1O6!#q[+!#N\2!#}F'UO1S4VO2S4WQ!#Na64X!w@+!w'/!#w1f4O6S4Y!#KuAn!#Lw+1KO2S4Z!#M{+4[!#xjZ!tA@!t;%A!#=['\!#O~04]Q2wO7S4^!#NJn1w!#NJU!s+$A!#w1,?f2Q1@f!vJ'_O2S4`Q!$A`0!uJ$aQ1Cf1f2!z4%bQ1?Q!#Nh&!#U^$!#vs?Af0Q1G!#9Z%Vp!#?S&NO5!z^%S4cfBp+01UQ4cO2g06jbS4d!#M|/UO3S4e!{&&6kBS4f!#7Y&!s<$3S4gg06kbS4hQ4gO1O2Q!sI+!so/VO3!sV&iQ4hQ4iO1!$7Y>!s%'23O1S4jO1S4k!#7@+lQ26fBQ2LQ15g00>]S4mQ14!t<$H!#=T%n!tM0WO3S4oO4Q1{O3O2p+01Tp+01SO!#;t$!#r&$!uO%o!tw&pg06l;S4q!tn$g06mfS4rQ1vQ4lfC!tL%Q!tG+!t?2XO3S4s!t?&S4t!vk$!tE,Q4?Q!#:U8!s58!s8'4;!#:Q>!v;%u!#97&@Q4u!#97%vg06nFS4wQ!#:++R!#:+,!#9_&x!#:+&uO1S4yQ1AQ34O1S4z!sS'yQ4z!sS&{g07NHS4|g07P<S4}g07R0S4~!z%$!#9-&s!v2$!$%q$0RmS50g00GYS51!#9z%O1S52Q4r!#C^'53Q2z!#o+%2zQ50f0O1!sG$!s8%f1Q2{O3S54!#nk+2zf0!s<$!s[,1!s[&!sK%S55Q54!sD,2!sD0g074Tf0O1f0n20010!s#$12!s-%0i2]1b!tl$]S56!sh$5!|q$]S57f0Q5!{R1YO3S58!#<O$59!~T+!tK'1!$&Y%5:!u$+11f2f1O3S5;!uJ,1!sO%3S5<!sa,2!~x$5=!sa$!uQ'>Q5;!sI,3f2O2S5?!sI-g0756!tE%!uX9!uS$8i2^1n!s1$^S5@!u/&5!#3Z$8!s+$^S5Af0!ud0ZO3S5BQ1R!#58&!#>I2[!u@$O2S5C!#:9C!#7/Bs!$38+S5D!#9OY3!#;3;3O6O7S5E!t#+5D!#84I!#8-'!#Hy&RO3S5F!#_M+!uw$G!wa%H!xb'!sM&I!#7n9!w1$@!w40[O3S5J!#zQ,5Jf3fGO4S5K!#7}$O3!#_c$!#?m%YQ3FQ4sQ3JO2S5Lg075VS5MQ4s!wv:!wlE!w?E!v`-!#d0f!u1$N!#?9+5O!w\R5FQ5H!#<,-!#t&$!w=A58!w,/8f1fE!#cj&O2O6g07Sd!$K47!#:I,5PfCQ!#8LG!#8U@!s%'3DO!#8OAO1S5Q!#8Q+5Q!#Kv'!#Kn$32O1S5!#8K,5!#8K%5SQ5!th%H!#?l&!#KQ,!#BG&dO3g07UOg07WCg07Y7!#8<,p+01X!yj$!#=p3eQ5P!sl$WO1S5TO2Q26fD!#<321Ig07ZkS5U!v>$e!#X$,2S5V!#B[$!#<f358!#<V&5W!#=t&V!w9$!#=t$T!#9Q&g067m!$RF:4jO1S5X!vd,YfCQ1IQ!tZ'!uS&!t],ZO2S5[Q5Z!xO5g07[RS5\!z:$[Q5Zg07[nQ5Z!#D4+!#I%O!#GjD!#FfD!#GuFfQ3<O1S5]O2Q2t!#N<+4\O3S5^!#Mc'!sq?5^!#GV,A!sw&_!#G^e4`Q!#G&$1@Q5]Q1ef2!wU/`O2Q1CQ5`Q!t<$!#GBMYp!#[l&Q!#GB&O2O4g02g2S5a!yG+!y$$!zp4Q5ZO4Q4tO3S5bp!#CmG!s/2H!~\7!#W_4!s%14n!zd%cO1S5d!zt,eO1!s$KS5f!#3/,f!~;&2j=S5g!#37+45O1S5h!#37,h!#37%iQ5i!#37+5eO1S5j!#3:+5j!#35&][g07_Og07aC!#35,!#^@+XO2S5k!#3@;YQ!#38;4;!#3,%!$R+&!#3$41I!}t&Y!yE/lO4Q5WO3S5m!#3:?Q!xo-!#83-!#30-n!#J,5;!u0$k!tg05bO3!y8RE!y+4EQ3XO!xFBo!xF-o!#8O$5gQ4G!s%$!ww%F!#8',F!wo'c7g07dkg07f_!wo0!#[j0X!$#8'!wt7n!wt=1g!wt&F!#7q7!vR$!y'+YO2!v\1mO3!wqA4dQ5ZQ1=!#Q;-!s7%3S5pQ4hQ5p!#QY05l!sD&q!sD$q!#QLE24O1S5r!w3,sQ26fE!ua8!vW3Z!vW%!utGZ!ut2!{;;Z!{;/t!#;f8B!#RW&3!v`,W!ve$!v`%U!#R],5t!v0&uQ!#RX%Q!#RS$5sfF!u[H[!u[M[O2S5v!$\y,5w!ua>[!ua/x!ua9J!ua0S5y!zn$!ug,!#T#B!#Bk1!#7PC!s%$5c!}E?!s$;S5z!}]-!#S\%5{Q4wQ5iQ!#T:$!#T2$!tp0EQ!#8=+!sm%|!#TK+5|!sm&}g07hSS5~g07jGS60g07l;S61p+01P!~5&5wQ53Q56Q!#Q|'!wb-\!z?/S6!$fA%63Q5@Q!#Ok$!sS-]!sS14!#Ou,!#c]4WQ2Q!#cJ465!#cJN!#?h>!#@E%n!#@E$66Q2s!#aP,6!$\ZZ!#d4Fk!t7/8O7S69!t<,!u&FlQ!#Lj%nO3!#Bs+!~c&3S6:!#Ra06;!#bc[!#i\%f!#ds-6<f0O3S6=Q1?f3!$ZC$!#ii$6>!sX+Q1<!$ZZ$!x_/?!#R$$6@!#BTD!$Ic++01^!#4;$^Q1=f3!#4@$5S6A!#R$<5w!#Ou$6BQ5MQ5w!uH,!yVP!xsE!x#/!$9^[6:!#GYG6:Q2kQ!#R@-6C!xG[6=Q6>!$5I+6?!#G=$6?!#RR@!wg;\!wg%\Q1=f!s7$T!#GI,6!#AS;!#;e+6DfFQ!#7,J!#763!#@y:S6!#vh'@Q6E!#@q'!#Qx%DQ1A!#wC$6!#@v'DQ6!#@v$Q4Ig07mog07ocg08!ta%!#5j&1=Q!#@g96D!#@g'G!#:B54K!#:Y5!#;f6\!#;f@6!#>+>\!}d/G!#;I7!#[t-\O3!#;V06H!#>>&Y!wX$!#>>$W!#x;1!uz:25!ur:f0O4Q!t%Bp+01FQ26!#?'5IQ1=O4Q5yO3S6IO2S6Jg077DS6K!#3|&bQ6JQ1{Q3MO3Q3NO3S6L!$WO'!sE-!$H|,S6M!sH7!$I+,S6N!sH7!$I41S6O!sL7!$I<&S6P!sE7!$ID/S6Q!sJ7!$IL&S6R!sE7!$IT+S6S!sD4!$IV&S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2!$'N'fFQ6I!|h$B!uP%[Q41!sD&3NQ41!${P%3NO2S6\Q3mfF!sU+2S6]f=O6S6^!t['U!s+$1g04kPS6_!t'/2f0Q6]i2_1en10112:00021012_0!$6]$e!sl&6[!s5&3m!uR$!t=,`Q3o!u%2!$+`'!tJ'Q6_Q1{!s\/af0Q6`!tC41!t4&6LeQ6KQ6MQ6Z!v73WO3S6bQ3~!#]e%!y`$Q3~!v5%!yo&2S6c!v8&!w1$df>O6S6e!tg6!sz%!v%$d!u|5!zg'!v#+b!s8,!v&&!t/$f!u},W!ux>!sR$gf0Q6f!us5!t$,6M!uv%NQ6Y!uv220O3S6hQ3|!uv,tpQ3|!uv,t!uv$i!uv%20O2S6jf?O6S6k!uv920!uv%j!uv9t!uv/h!s8,!uv%!t/%l!uv+!$?1/!uv2!sR%mf0Q6l!uv9!t$%6N!uv%OQ6X!uv3!{z$nQ3z!s?'!~d'Q3z!%+S&!~w+2S6o!u~&!s3$pf@O6S6q!u~:!{y&p!{t6!#3s,!v&+n!s<1!v-&!t7$r!v-,!{x>!sR%sf0Q6r!{s6!t+06O!v2%PQ6W!v2233O3S6tQ3x!#3-&UQ3x!#3-&UO2S6u!u|%33O2S6vfAO6S6w!u|933!u|%v!~r7U!uu-t!s5&!un%!t%%x!un+!$Gh/!un2!sR%yf0Q6x!~c7!s}$6P!ug%QQ6V!ug3uO3S6zQ3v!{k'!$Qi%3v!{m'!#m'&S6{!uq&uO2S6|fBO6S6}!uq:u!uq%|!{o7!#8w&!uv+z!s:/!u{&!t3$~!u{,u!u{>uO2S70f0Q6~!{s7!t&,6Q!v$%RQ6U!v$3rO3S71Q3s!xi'YQ3s!xi'YO2S72!uv&rO2S73fCO6S74!uv:r!uv$73!xi7Y!uq,71!s5&!ul&!t%$5!ul,r!ul>!sR$6f0Q75!xi7!s}$6R!ug%SQ6T!#8N2JO3S77Q3p!xi'2pbQ3p!xf'2pbO2S78!#8L%JO2S79fDO6S7:!uk91J!uk%9!xc72pb!um-7!s7+!#8J%!t,$;!#8J+J!#8J=!sR$<f0Q7;!x]7!t#&6Se!uh3YO3S7=Q3l!xQ'\Q3l!xQ'\O2S7>!ud&!x^$?fEO6S7@!ud:Y!ud%?!xQ7\!ub-=!s5&!u`&!t%$A!u`,Y!u`>!sR$Bf0Q7A!xQ7!s}$6TeO4!s$1!%Hg\!#BN$O:!vY4IO3S7C!s9$N!#~2%|!$-B'7DQ!#r\$1|Q1=g083KQ1P!#H#&!#|`S!#Q8V4Q!$:p/!#|]DtQ!$<e'S7EO7S7F!#RaB4]Q7EO7!#Q`BS7!#<&$!#QK$Ff0O2Q1@f0Q!%UA%7HQ1?Q4aQ4_!$`S/>S7If0!$MM+S7J!#Q2$!st'!%Ua$!%W,&7KQ4d!#Q\$]O2S7L!#ff'!s;'3S7MQ4hQ7MO1O2S7N!sH,!#W-$O3S7O!sH$OO1S7P!zD&3i!#X-$7Q!#dV&!#WT$_O3S7R!#34%+01`!{E$KQ1Si2`3H!%VF%`!u|$0Q!$=8/!sU$O2S7SQ!$bI$`!u=&f9!sU$`f4f0f3O!%0_$_!$4r$hQ7RO1S7Tp+01Vf!#MU$!s%$!$D%:4VO1S7UO2S7V!$k{,R!s/$SQ!%Ba$!#_s3!$13+^!zYBg079=S7W!#XpU!$1E$!%<1&O6S7X!#`$Z]!$+{Gr!#YV'!$k}_!#b/%!st'S7Y!su+4^!%=u$!#ZWK@!x0,!#3L%f1O3Q2~!$7A%7Z!|$&1Cf1!%;Q&!#5o$ef!%TV+2S7[f4O3S7\!y|1f3O2S7]Q1Cf3f4!#[F5!#[L6@!}&+af5f1f4f6O6!#[;&!u,$^f0O1n200112X00021112_1112^!sN$X!{%%!{^%O!#>P'|Q1=O3eO!#>a91IO2f0!#9f%IO2S7^!#GT6|!#9@,C!s5&!#9@%!s[$_!#9@+I!#9@=!sR$`f0Q7_!#GF6!t4-!#S{'!$Wc$!t?%!#Aa02O3S7aQ49!s?'=Q49!#JQ&=O2S7b!#Aa%2O2S7cf9O6S7d!u~932!#<6$c!ut7=!ut-a!s5&!#Aa%!t%$e!#Aa+2!#Aa=!sR$ff0Q7e!ut7=!ut6!$_1$=O3S7geQ7g!u{4?O3S7!|1$!{2&p!$I/$!#;Z&i!#6#+UQ7i!#B5%!$V`$!v<&?O2S7jf:O6S7!#P`93?!v<%!#P`6!#tz$!v>+h!s7+!v@&!t,$!#P^+!$a}/!v@3!sR$mf0Q7!#P^6!t81!vB,?!#}x%O3S7neQ7n!vD345O3S7oQ46!s?'!$6&&6!yF'!~3,p!v5%45O2S7qf;O6S7r!v5945!v5%q!yK7!sx&!v8,o!s:/!v;%!t3%s!v;+!$fU/!v;2!sR%tf0Q7s!yU7!t>3!v>+!$hF$!sE'S7ueQ7u!#B93XO3S7vQ4!$ax'tQ43!v<'tO2S7w!#3+%XO2S7xf<O6S7y!v791X!v7%x!v77t!v2-v!s5&!#3R%!t%$z!#3R+X!#3R=!sR${f0Q7z!v,7t!#3R6XO!%dy$S7|eQ7|eO7Q1eQ1=Q1RO2Q4UQ1=O1O6Q!#33$OBODi2a5Hlas!%JT$a!#>Q&5uO1!#}B'2{!#}B'!#k;4!#yS-5}Q5~Q60Q!#xa31!$N-%Q5!%Pq$!}u'}!$Mm6!$MJ+f!$M#$S7!#:Z%!s<&0!$N8,!$Mm&!$KB,80Q7~Q!$Mm/!$K=/8;!$Mm<!tg$]S81Q2zQ8!#:f$]S82f0Q6!$h3$!$MM-:!tW%4hQ5;O1S8!t2&!s7$<O!uj+=!$O[-84Q8!u2+?!$OW08\!$M#>i2b1y!to$!$O_$:S85!ta&84!tx$!%e`$:S86f0Q!#{x1!#J@2!#u#D!#B`967O6S8!#uCN!so;;O6!#tA]!#@_'88Q6>Q6@!s8+!#t>@Q!#xZ;!#xO4!#G%14W!#Fn,Q!#Fc>!v|E8!#~r]7E!%]4\!#OF?!$c8$!#Gf&Q68!t6-!#y6$!wuY88!#~=$4_O2Q1?Q!#Dm&!%;P%!%/s'eQ1<!#E+$!#~H,89!#yf$89!#yf8!$B'<p!#y]/Sp+01T!#EM+!#sT$\Q5x!#sJ$5yO2S8:!$r<%!#5;,p+01Ug03<h!%mz-Q5xO2S8!~W$<p!$-/&@!%jY%8;O2S8=Q2B!sA%1O2Q!%mz,Q2B!sR$CQ8<Q8=Q!%mNDQ2FQ8;Q8;!#:S%8;O2O!tF%!t3,!sB&!tC-S8>O<Q!%p+'5vO1S8?Q2T!te,!u&+5vO2Q1e!su-!#>v'O2S8@!u7:?Q2D!t#$!u<J5vQ5!#d#%!tA$O<!t],!s:$V!#55&A!u@-!t+%0!t+,2T!sy$BQ8Ag06UT!v%38>O<!v?%TO4Q8@g06V8p+01^O1!z-&!sS%^!wc%!%pf+!#{_%]!uu1B!%O/%!%bN&!s7$!#<p$!xa&BO2S8CQ8B!%bQ,8BQ!%pq,8CQ!%pq6!t?&^!t?/O2!t$$!td,p+01_O2S8D!tW3D!tW3DO2S8EQ8D!tW/D!tW0E!tW8p!#V@$O!%rM/!%eK2!#5q7!#UU+!#U}&7U!u?$3!sG&!#V&'4!$6j$!#Uy?!$wQ$!s+5[Q11f5O2f5!$wj+f4!s2-!%C6,f1Q2]O4!#^FCe!#6=Ox!#UmA!%o|$YO2S8FQ2s!$6=&!s=%WO2S8GQ2rO3S8H!#V9+!#7RV8H!%nk0!$au98O6!#WDG!u|Q!t:99!%oIF!v1'8G!$9W&r!$;[$8IO3S8J!v4bJ!v4H:!v4J!t9@FQ2tQ66!t9'!srB!#]fV8IQ2sQ8G!#]f'!#>3Z!u|9;!wvDrQ2k!tN-7!$>wH!%Kg%!#_m'8!s$'!#]ZLi2c4__x!%l{$ci2d4__x!%m'$d!#?C%B012B!s+$Ci2e4__p!sT%ei2f4__p!sT%f!#4uBJQ1?f5!#5m$f4!#?f$2O2S8K!#6;-KQ1RO2f6!#6/$!sZ$8!sZ&1Q1<f4Q7[O2S8L!s[/L!s[%9!#6O$@f6!sK$!#Nt&ef5!#8>+f6!#`1,Q1?f=Q1Cf6f7!sb'5f6!#A/9!#_[=!s+$c!s+$d!#AM$!s+$!%t]%!s+$e!s+$f!$<S3b!tw'!%uz$3!%vc'!#:M+b!#:M130!sK/!sk&O2f1!s4'!#<^%dO1f3f2f4f6f7p+01ZO?!#Br$i2g2z9!s2$gi2h2H!s2%!%ul$E!s+$Fi2i4cstr!s4$i!s+$GO!#i+'!#LSj!{F@5^!#h51!}MC!$d8a!#He$!$crP!tk+!%SfS!z\$5V!#g[/!$cl+!#\I&!$cb+!#gi$!zG;!#fv'\!$C2&!$nn%!wu7!#tdD!#sF,7F!uNCQ11Q!#rf$!#s&$1O2!#rm3Q!#r^96!&4d$7LQ!#r0$7OQ7PQ7Qf0Q!#qT3!#s=-!|$$a!#CO2S!t;$!#qk,!#qY-e!s-&!sY/!#qh=!#q`'!#4|0!${%2!#ptBQ!#p%~2k!#;_+!#;a[7Y!#;7\v!tqBn!#qt:!#p}&!#:KN!#:/%!wU/!#ps/!|;$O2Q7\!#81/6Q1Cf4f5O2S8M!#9+'!#pt&4O2Q8M!#8B?!#8<6!$ME4aO2!#q12p+01YO!&,'$!#q6Wp+01PQ!$G2-8:Q!$G2/8!$FF0!sE&!$G2-8O!sH7!$G2-8P!sH7!$G228Q!sL7!$G2'8R!sE7!$G208S!sJ7!$G2'8T!sE7!$G2,8U!sD4!$G2'8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\!$G205y!$G2,8]Q41Q!$FZ3Q6_!sN/!$FU$!$/F6!$FP,8]!$FP+8:!$Er,8^!#h]$!tG/!#hb5af0Q8^!$/E6!s|$8!$@P$8OQ8\!uE3WO3S8_Q3~Q!$Eg7!sI%!$EgJ8_!$Eg/8:!#Mk%`!u<,!$Eg8gf0Q8!$HQ5!su,8!$?X$8PQ8[!u:220O3S8aQ3|Q!$E'7!sI%!$E'J8a!$E'/8:!$DW$8b!u:+!$E'9mf0Q8b!u:9!su%8!$?'$8QQ8Z!u:3!yh$cQ3zQ!$D?7!sI%!$D?N8c!$D?38:!$Ck$8d!uB,!yg9sf0Q8d!#o@6!sy/8!$>I$8RQ8Y!uF233O3S8eQ3xQ!$Ca7!sI%!$CaG8e!$Ca+8:!$C5$8f!u8+!$Ca9yf0Q8!$LF5!sr&8!$=k$8SQ8X!u13uO3S8gQ3vQ!$By7!sI%!$ByL8g!$By18:!$BM$8h!u;,!$By770f0Q8h!yi7!sw,8S!u@%TQ8W!u@3rO3S8iQ3sQ!$BC7!sI%!$BCG8i!$BC+8:!$Ao$8j!u6,!$BC776f0Q8j!wK7!sr$8T!u1%UQ8V!#4F2JO3S8kQ3pQ!$Aa7!sI%!$AaI8k!$Aa-8:!$A5$8l!#4D+!$Aa77<f0Q8!$P&7!st&8Ue!u-3YO3S8mQ3lQ!$A'7!sI%!$A'G8m!$A'+8:!#]L%n!u&,!$A'77Bf0Q8n!w97!sr$8V!$@xn8:!$@x45y!$@x$8o!s9$N!$@x$6G!$ah'!#h%%x!#Sr+!v>2!$23$!$2%75x!v>-o!s5&!v>&IO2S8p!v>,!$2%77`f0Q8!#6A41!t%0!#>g'1IO3!s@$S8qeQ8q!u`4gO3S8r!u`/!$f:,!#Km%O!%]P@!%];I!#_v%4RQ4QO3Q2s!s7'OQ!%]+$4QQ66O3O3!#Q?'!%\pT4TQ1FO2!s1$!%\q%Q6<!u;'!%\l2\!%\l1!x<8g!$7I,gO2!#:[6!vP-5xO2O2S8!#6>-rQ8!#69,1gO2S8t!xV,g!$',=!tK%8t!x^6!t1/!x^,gO3!s@$S8ueQ8u!x^34;O3S8vQ!x^/<Q1=!xX%!xVi!$wY%!$x#&!xB$!x@]1<!&&i$!#wX+!s9$!xD%!xB7Q1=!x@A4;!x@,4;!x@88;!x,-v!s5&!x,%4;O2S8w!x,+!%nb/!x,2!t8&8w!x,7;!x,64;O3!s@$S8xeQ8x!x,332O3S8yQ49Q!$<97!sI%2!$<9F8y!$<9+8:!$;e$8z!#;W+!$<977ff0Q8!$2P7=!uE6!$<-+8{eQ8{!uE4?O3S8|Q7iQ7!#Fw9!$;BL8|p!$;B,8:!$:n$8}!uI,!$;B77mf0Q8}!#;k5!$;73!uK&!$;7,8~eQ8~!|s45O3S90Q46Q!$:Z7!sI%2!$:ZK90!$:Z18:!$:-$91!zE,!$:Z77tf0Q91!wv7!$:O5!zB&!$:O092eQ92!#9-3XO3S93Q43Q!$9|7!sI%2!$9|F93!$9|+8:!$9P$94!#5u+!$9|77{f0Q94!uO7t!#5m6!$9q'95eQ95ep!&/N+FODi2j5HmorepB012j!#WQ/1!#WQ4Q3mfC!#7B$4O6OB!s6%!~K$5O6OBO=!sH&IO2S96f3O6OAODi2k2Z!$$=$k!$:h&4p!$:h34l!%R_8vQ!%bk%xQ4{Q4|Q4}Q!%ap37}Q81Q82f0Q59Q85Q86f0Q!%\[>!#dCE!#^~85DO6S9!#_dC!%X#,9!#gSJ!%W',!$6E'98Q5HQ5I!$6EBAQ!%Zu;5LQ5M!%e6&1Q!&BD,!&ApD!u_E!&@iD!&@4,!%Z-$!#jXO98Q1?Q5GQ1@!%oH&!&gJ$!&?C03O2Q1Cf3!$4;G!&?F,!%ZM$fb!%-k-p+01CQ26!zO$O2S99!#_{/99Q!#_{/9:!#]_/!sE&!#_{-9;!sH7!#_{-9<!sH7!#_{29=!sL7!#_{'9>!sE7!#_{09?!sJ7!#_{'9@!sE7!#_{,9A!sD4!#_{'9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9H!#_{-CQ4t!#_{,9I!%$/2!%#|$C!#_;,9Jf:!#?Y7!sp-2f0Q9J!#N`6!#`E,9I!#`E+99!t0/KQ3o!ti2!t@6af0Q9K!t3<9:eQ6KQ9;Q9H!ug3WO3S9L!%#_5!%#Q$C!#__$9Mf;!u`<!#`e$9M!#>X5!#`e19L!#`e/99!t+&N!u\,!#`e<9N!t/?9;!uZ%<Q9G!uZ220O3S9O!%#C5!%#5$C!#`#$9Pf<!uZ;!#a,%9P!tQ9!#a,-9O!#a,/99!t+&Q!uZ+!#a,=9Q!t/?9<!uZ%=Q9F!uZ3!zr$R!%##9!$~m$C!#`C$9Sf=!u^<!zo&S!#>j6!#aQ49R!#aQ399!t4&T!uf,!#aQ<9T!t7C9=!uj%>Q9E!uj233O3S9U!$~_2!$~T$C!#`n$9Vf>!uc;!#an%9V!|G7!#EH,9U!#an+99!s~&W!uU+!#an=9W!t%<9>!uN%?Q9D!uN3uO3S9X!$~F7!$~6$C!#a-$9Yf?!uS<!#b8$9Y!yg7!#b829X!#b8199!t0&Z!u],!#b8<9Z!t3A9?!ub%@Q9C!ub3rO3S9[!$~$2!$}u$C!#aU$9\f@!u]<!#bU$9\!w/7!#bU,9[!#bU+99!s~&]!uS,!#bU<9]!t%<9@!uN%AQ9B!#6V2JO3S9^!$}g4!$}Z$C!#ap$9_fA!#6U;!#bt$9_!vz7!#bt/9^!#bt-99!t&&`!#6S+!#bt<9`!t,>9Ae!uM3YO3S9a!$}L2!$}A$C!#b9$9bfB!uK<!#c9$9b!vr7!#c9,9a!#c9+99!s~&c!uG,!#c9<9c!t%<9B!#c9n99!#c92!ti%IO3S9dQ7!~4&p+01XQ!$}',!s7$g085>!$},$!sG&GQ!$yg,P!#Y/+!uP$!$4^T!$3Q,4^!$27P!$-d'!&^w%4b!$1e=Yp+01Q!#IX%Dp+01Nf0O7!wa'!ud%!$q/$!#N?$!y-:!#f%$96!#8]6!$ov,9d!$q++99!#O?%e!y-,!#f%<9e!t%B!#Dm'!$py6!#3'$2O3S9f!$py2!$pn$C!#ZX$9gf6!#4Z;!#[X$9g!tX7!#ZU,9f!#[X+99!s~&h!#4Z+!#[X<9h!t%B!#GJ+!#[X'9ieQ9i!ub4?O3S9j!s9$N!$p`'S!$ei'9k!{E,RQ9k!$p`+RO!#7b&?O2S9lf7!v-<!#\A$9!#p#4!t;$R!v0-j!s7+!v2&!t&$m!v2,!#\A<9m!t,D!v4,!#\A%RO3S9neQ9n!v63!#\A$!$pR8!$pB$C!#[Y%pf8!uo;!#\c%9!#|o7!#\c3!$p?299!t0&q!uu+!#\c>!#]pG!ux+!#\c2reQ9r!#5:3XO3S9s!$p42!$p%$C!#\$%tf9!~L<!#]$$9t!ti7!#]$-s!#]$+99!s~&u!~L,!#]$=u!t%B!~L,!#]$+veQ9veO7ODi2l2NZ!{Q$l!#\sBOI!s-$P!s+$O!s+$N!s+$M!s+$L!s+$!#XX$Ji2m3LS!sQ%mi2n3LG!s3%ni2o3LT!s3%oi2p3LA!'<k$pi2q3LA1!s3$qi2r3LA!#8k$ri2s3LA!#6y$si2t3LA!$Ak$ti2u3LA!#V?$ui2v1R!s1$vi2w3HRm!s3$wi2x3HC!$GG$x!&y]9p+01Ap+01@O2f~f}O6f|O3!#`,$u!s+$!$rp$s!s+$r!s+$q!s+$p!s+$o!s+$!&<G$mO4i2y5Hret!$9A$yi2z4Hre!si%zi2{5Hpro!'=W${i2|5Hspa!'=W$|i2}4Hs!'C8%}i2~5Hz!sR'~i303Hs!tA$30i316Hpcei!s`$31i323Hp0!s3$2i334H!s{&33i343Hpb!s3$4i355Hro!sz%35i363Hnx!s3$6i376Hbits!tN$37i385!s6$!s5$8i394HtyD!s4$9i3:4HtyC!s4$:i3;7Hlens15!s7$;i3<7Hcode!ss&<i3=6!s7%!s6$=i3>5Hof!sE&>i3?4Hof!sC%?i3@3Hwf!s3$@i3A3Hc!s3%Ai3B3Hl!s3%BfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OIi3C4C_lfi3D4C_cfi3E4C_wfi3F5C_ofsi3G6!s/$2i3H7C_!u&$i3I8!s1&2i3J8C_!uc%i3K5C_tyCi3L!s/$Di3M6C_bitsi3N7!s0%2i3O4C_nxi3P6C_roomi3Q4C_pbi3R5C_pali3S4C_p0i3T7C_!xH$i3U4C_spi3V6C_zromi3W5C_sp2i3X6C_s!s^$Y6C_p!sC$Z5C_reti3[6!s/$2n>0!s#01!s,&I113C13D13E13F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[i3\2C'pB213\pB012!&x`$I!s+$J!s+$!'G|$L!s+$M!s+$N!s+$O!s+$!'F}%!s+$R!s+$S!s+$T!s+$U!s+$!'FZMi3]2I!tR$3]!s8$9f0O!sT%9o").
Qed.

(* [comment removed for export] *)
Lemma rootmin_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits -> zget_l Rb l kT0 = mx -> zget_l Rb l kT2 = cA 15 ->
  2 <= mx ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kleft M MD T ->
  realizes R_segs (zcfg R_segs 96196 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#+%Yp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01S<S10g002]S11O1g01SiS12g00>=g01TIS13Q11O2S14O1S15g01Tng01VQg01WGg00;mS16g01XkS17g01YMg01Z0S18g00F1S19Q!s%1g007@S1:O1O1S1;O1S1<O1S1=O1S1>O1S1?!sA%@O1S1Ag01ZNS1Bf!tn%[ES1CQ!sB%DO3g050SS1Ep,1pp,8lens_ofsp,5codesp,2pbp,2spp,3vg!s+$tpg052ES1Fp,2tyO1f5f4O:Q16Q1!t0$gS1Gf6f5g057OS1HO3p,4bitsO3!sK%Q1Gf7f6g053jS1IO3g07;Mp,2lf!tR6O3S1J!sa/8f7g07CZS1KO3g000jS1L!tJ$7==!sl?Mg006bS1Ng00FVS1OQ!s%&!vj&PO1S1QO1S1RO3S1SO3g02?hS1TQ1N!wC$!sO&UQ1JO2g02GgQ1Ug02AjS1Vf8g000MS1W!vP$g02D<S1X!x&-OQ!wq%Y!sm%Z!s,%[O2S1\!t1$!x2$]Q!uE$Q1MO2O6g0873f9f8f7O3p,1Cg05CNS1^!wD$!ue;p,2nx!w=&p,2cfp,2wf!xT%!xA-ret!uQ'!s%2!v4,_O1S1`!s2%a!s,%bO1S1cp,2zcO>Q!tYn!sz%g02INS1dQ1Vg02K6S1ep,2fxQ1V!t|-O!t|1!s%/9!s21!u?&fO1S1gO1S1hO1!s$,S1iO1S1jO1S1k!s=/lg02L[S1mf>f=O2f<f;O6f:O3f0!z+$3G9S1nQ1Tg00?=S1of0O2S1pg03GTS1qf0g05E@S1rO2O2Q!sQ$Q1o!vF$f1O1O2Q1q!s4+!wN:!s%/!~6&s!s,%t!u;1uO1S1vO2O2pB1000i201ipB1120!yc$nQ1pQ!tc&FgS1w!tc3c!tc0c!tcK!s%5u!tg/!s$7S1xO1!tx,!ts:HO!tp3w!tp0!s4%Q!uj/!sp'!sV%!zH+O2!s9$W!~u72Q1r!sF&o!s;/T!s3'!uy7OQ!#6v$yO1S1z!uQ-2!u<1!sw,O2S1{!s|$2lf!tY1f1O2O1S1|Q1R!x',11s!uD$1Q16g05J6S1}!|u$g05L2O3!v6%!ts0OQ1y!tT'n!#6,$!},&!sE$PO1S1~O3!tq${!uh$|Q1~!vZ0!w\-!sg$!tA+MnO3!t>3>O1!sS,!#5y$:O!tA'!vb&!tM&R!w%,2nx!wV,2nxg05Oj!#9@%O2Q1wO2g03LiS20!u:'2pb!sT$1pg05QgO2!#8\&!sA2SQO2O3O2!#:%&5U<S21p,1pQ1]O2Q1oO3Q1q!tU$1p!tT,!sc$U\O2S22!#5'$!to,zcQ1cO2p,2s!sX+g05WG!uf$?O1O2S23!s\,!sO$!|EUx!|:;!s$%S24!v<%6Q11Q21!t4&!uK+!{[%22g05Y!sN$TQ23!u[%!v,,0W9!#6f&!#:3$:!yD%!s;%!yi'!v<$!s7$!|v%!#8r=!s%C!u'$!s$DS25O2O2g088n!tv$2C\S26g02OmS27O1Q12Q27O1g02PYS28Q11f!w=$9g02Q7S2:Q!#B[$2QUS2;g02R9S2<!s;'RdS2=g02SCS2>Q2>g02ScS2?g02TCS2@Q!sQ&Q2=Q!sG$Q!sB%gS2A!t^%URS2B!|E$UO2S2Cg02V5S2Dg02V\S2E!sA$:O2S2FO4g02W?S2GO7S2HQ1CQ2>O1Q!t59Q!t0$Q!t'&!|N%O2S2IQ2DQ2FO4Q!sn%JO8g02XB!sj,?O2S2Kg02Xdf0f2g01EDS2Lg00;MS2Mg02YVS2N!xk%!s6$Z6f0f2O2Q2NO3dg02Zb!tD$of1O3O4S2Oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125S2P!su$TQ1Uf0O2S2Q!~s-!wv%R!#3p,5S2Sf0Q1JffO2i267__arith!t&$6O!#6D$n!si-g07E>!#Cd=2T!{^&TQ1JO2S2!wr$V!sk'JQ1RO2S2W!t#68:n!#@K<!#4|$4S2X!t-&X!sp$O2S2Y!so&2TQ2XO2S2Z!}W'XQ2M!}&%00S2[!#5^'!tg$\!s5,n010!s#$2!sP%]!sd$M!s+$[Q2T!vh%^f0Q2T!sR1i271r!vK$7O3S2_O2S2`O2S2aO2S2bO2Q1nQ2VQ2bQ1dQ1VQ!#Az-lQ1mfqfpO2fofnO6fmO3f0!sU'nQ2WQ2a!s^;uftO2fsfrO6fq!s^%!sU%nQ2YQ2`!s^;yfxO2fwfvO6fu!s^%!sU%nQ2ZQ2_!s^;}f|O2f{fzO6fy!s^%!sU%1!w4%f0Q2]O3S2c!sq$RQ1Tf1!x\&dO2S2eQ10!|E%15!sY$AQ1Bp+01CO1Q1DO3S2fQ!#LqQQ!#Ll+2f1O:S2g!#Kg+3f2Q1HO3f6O3S2h!s?,4f3Q1IO3Q1JO3S2i!s@,5f4Q1KO3Q1SO3S2jg05Z\S2kg05\FS2lg05]nS2m!sX,6f5g01]NS2nO3!#:J$spQ1XQ1bO1S2oO2S2pO3S2qO1Q2lQ!sb5`VS2rO3!uM%O3!sM;b:S2s!sM%t!sM>ffS2tO3!v7,!sQ=hJS2u!u'$!#<m%!#9V0!#I'$fO1S2v!#8w,2g055NS2wQ1U!#Cc/O2S2x!t<=inS2yO3!#31+!sO;kRS2z!vj&!tb39Q!tZ%S2{!t]'S2|!sr=m6S2}O3!yS$!sL%!sI4nZS2~!t=:!#L2'`!#;t12S30O3!#Gd$!s$/!|K6!#M?-OQ1kO1S3!#<c+32Q1mf6f5O2S33p+01Ip+01HO6p+01GO3S34f3Q2q!u,,7f6Q!yG/!s@,8f7Q!y:/!s@,9f8Q!y,3!sD,:f9Q!xx$2x!s=/;f:Q!wy1!sB,<f;Q!wl$2|!s=/=f<Q!w7-!s?,>f=Q!w,$30O3Q1mf?f>O2S35!~s'g02[AS3!sV'@f?Q1=O!#GL$6!#3e$30O3i281zpB0128S37f1g02ccS38Q1mf@f?O2Q1=O2S39g02eHS3:!sp+O6!t\&39!tS%!t:+Af@Q1Q!t:0!u6&!t7';f3Q!t2%Af@O2Q1QO2S3<Q3:!sc+!t,,<!us'!t/+BfA!xp$PO1S3!uK22|!t5,>f5!t5&BfAO2Q3!uA$?Q3:!si$3!u<0?!wA%!t3+CfB!yw$_O1S3@!uD2!x/'!t8'Af7!t8&CfBO2Q3@O2S3BQ3:!sn$3@!t8/B!xo-!t=+DfCQ1`!uB2x!t0,Cf9!t0&DfCO2Q1`O2S3DQ3:!sa+!t0,D!z8%!t'+EfDQ1g!t'1!zx-!t2'Ef;!t2&EfDO2Q1gO2S3FQ3:!sh+!t2,F!{b0!t9+FfEQ1f!vM2!|M%!t5'Gf=!t5&FfEO2Q1fO2S3HQ3:!sd+!t5,H!}3+!t1+GfFQ1;!t14g!t1-If?!t1&GfFO2Q1;O2S3JQ3:!sd+!t1,J!~X+!t1+HfG!xk$:!~7%!wY-!t3-KfA!t3&HfGO2!sW+2S3LQ3:!sk1!t=,L!sk$!t:,IfHQ1<!wc2S!t5,MfC!t5&IfHO2Q1<O2S3NQ3:!sa+!t',N!sa$!t',JfIQ1_!t'2JO3S3O!t-'PfE!t-&JfIO2Q1_O2S3QQ3:!sd+!t-,Q!sd$!t-,KfJQ1z!t-0fO!u2'fG!t#&KfJO2Q1zO2S3RQ3:!s]+!t#,RfNO3g02g2S3S!#8<'32f<Q26Q14O1S3Tp+01_p+01^p+01]g02h[S3UQ18Q1>O1S3V!#V0&O!#9i0!s%2O!s5B3=O1S3WO1S3X!#:H1!s$>S3Yg02i>S3Zg02iZS3[Q3VQ3YO2d!uR$j=S3\Q!t~&fO1S3]Q1]Q3ZQ3[Q!s2$!sP$Q3U!s4$U!s@-U!s@+18Q1`O1S3^Q1NQ3XO1S3_!sP'^Q3_!t<&8<`g08>Tg08@HfJ!wy&2p!wp$!#<D3WQ32!vZ$;O1S3`O2Q1mf=g030ES3aQ14g00>]S3bQ1!xZ%YQ1Wf0!t=$O4Q3TO3O2p+01`!wj$!#<]$^!xw'!yF'!#CT,!#=W'=!v],cO2S3d!to9N!wy4jO1S3eO1S3f!si,g!u-$Q!u%$Q!t|-f0!ttG!z7-gf<!sl5Q3d!sm&S3h!zK2!w|$!z>>!#f>4!s>29!sG1!s%2Q!z+5i!s93!s$=S3j!y9'VQ3j!yc&\!z$'NQ!{S%k!z0,3k!zJ0N!zo&l!sH-l!sH$S3m!sK$!zM%iO1S3n!zM-n!zM'B<g08D0g08Ed!zM+1J!zM<gQ!zE+!wO49!v-$S3o!zC%1X!#6w%O4Q3h!xRL!#Dy-!yZ,!xf5!t5$!ty$!t62S3p!xsR!xR2s!wx?q!wx-q!wx519Q3!|J$S3r!w[-r!w}0o!#3I,o!wu&s!wu,1:O1!wr,!s7&!sM&tg08GXg08ILg08K@fJ!vZ9!v]%e!u0,!v_6W!t&+4Q3pO3S3u!vWU!s>%t!vM;v!vM-v!vM6_O1S3w!vH-w!u_&xQ3sQ!ue$M4g08Nhg08P\fJg08RPg0503S3yQ1JO1S3z!vT+1m!#3#5P!u^/uO3S3{O2S3|Q!#:Y3fOg03<hg04oYS3}Q3yg00C_S3~!z#$!#^r'40O1S41Q3zO2Q1Tg05;jS42Q1oQ40O2S43Q!s4%1JO2S44O2g03>3g03AHS45!wD$}g03=SS46!sg%<GQ41Q43g03@cS47Q11Q!sP%11Q3yQ11f0i291x!|@$9Q4!}`$!t4$f0O2!s<%S48g05<iS49Q40Q40Q2L!sM$!tc$:O<Q3zQ44Q!t,9!t$,48Q49!ui$J!sh&!u?%;O<O<g05=VS4<!uV'Q20Q1n!#ia$!sN&=!#>~%44Q1J!#jC$!#^W'oO2!sD-oO3O2O2!s2$1Q!s{%40!s{2!u5%>!s]'3Q40!s{-40!s{03!s{-3Q11p-0!s%+!uf&11Q3aQ27g05>8S4?g05>dS4@!#l6$?MS4!#eb$3;GS4BQ!s%$g03;fS4C!{=$4D!xu%EQ!s['@6!s-&!#[q$!#4A&Q!sp$Q4DO2S4FO3!s6'CO2S4GO3O3g05A@S4HO2Q26Q27!#FY$!#hR&5AlS4IQ11Q!#hX$2O2S4Jf!s5'3O2O4Q!#ha%Q2;!#h+83KaS4K!sB:EnS4L!sB:LES4M!sB7f5O6S4N!#h7AFg05BJS4!|c$E!s9$!#i4$!#H`'4PQ2IO3S4Q!#hL%O7Q!t\9!t9A4QQ2D!#iP&oO2S4R!sw&Q!u7:6O6!t<$!#jQ'!vZ8Q!vU9!tr;!t::7O6!vHB!v5%9!v5+SQ4OQ4P!v3bPQ2DQ!v$D8!v$I!u7AC!t9$!u#'!#nGIF!s[$S!#n7&4TO8O8O8Q2KQ2O!#m-$!#lz$!#lq$pB0125i2:4__x!#5G$:i2;4__x!#?,$;i2<4__p!#m;$<i2=4__p!sP%=i2>4__p!sP%>i2?4__p!sz%?!#3%820Q1nf3!#N_'3~f2!#8R-U!#42-U!z6$f4O2!#4j&f!#M[%f2f3O3S4V!sS'f3!sR%7!#_1$TQ1Uf4!s0$f3f4!#{h,!s+/125!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f!#ze%!t2%3Q!#70&f1!s6&>Q1Jf3f1f2f4p+01\O:!#ok$i2@3z17!s3$@i2A3H!s3&Ai2B3z16!s3$Bi2C3H!s3&CO4!vF$!#4e$!#4c&Q29!#4@AQ!#tY,!{?W!#t`%I!z+'!sSBg03FRS4W!#u:+O7!y|C!s`$Q!#qq0!xj,Q1q!s3'f!$,125f0Q1Jp+01XO!t#%6!vCZ!|JE!#5G%RO2S4X!|U+Y!~%D!wEEHQ4YO7!}DE!tN$Tf0!tS&Z!{5&!|-$[!v]'Uf!{O%f2!sM&\!{K4!vV'fZ!vX%3!vX,!wJ0f0O2S4]Q1qf0!wV,O2S4^!}r&!w/3!#<+$!s+529f1g02^HS4_!uw$O4f1Q!s2D!w|C!{6^!#8S$=O2S4`!{AH4`Q4W!{n,!#6v,!#8993O6!x?C!#69$!vj&4^f2!#403<!#3j&!$>7'f2O!#3u$f2f1!x%'pB!#y/$D2jj!s{$DfJg077DS4a!sf'GQ3|Q3TQ2nO3Q2pO3S4b!x^$!sE2!#lu,S4c!sH7!#l},S4d!sH7!#m,1S4e!sL7!#m5&S4f!sE7!#m=/S4g!sJ7!#mE&S4h!sE7!#mM+S4i!sD4!#mR&S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2!#`|+<Q3{!#B3'3S4qQ3K!#\G+3K!#I9%2pO2S4rQ38f<!#Bb-sf!#a#+17!s+$1g04kPS4t!t$/2f0Q4si2E1en10112900021012E0!#eY$e!#HR&q!s5&38Q3|!t:/uQ3:!t~2!tJ4Q4tQ3T!s\/vf0Q4u!tC41!t4&4beQ4aQ4cQ4p!v43;O3S4wQ3I!s?%!y]%Q3I!v2%!yl&2S4x!v5&;O2S4yf4!td9!sw$!u~$y!uy5!za'!u|+w!s8,!v#&!t+$z!uz,;!uu>!sR${f0Q4z!up5!t$,4c!us%dQ4o!us3fO3S4|Q3G!us,tpQ3G!us,t!us$}!us&fO2S4~f5!us<f!us%~!us9t!us/|!s8,!us&fO2S50!us,f!us>!sR$1f0Q50!us9!t$%4d!us%eQ4n!us3gO3S52Q3E!s?'!~['Q3E!#R3&!~n+2S53!u{&gO2S54f6!u{<g!u{$54!{k6!#3g,!v#'52!s<1!v'&!t4$5!v',g!v'>!sR$6f0Q55!{j6!t+04e!v/%fQ4m!v/3`O3S57Q3C!~z'xQ3C!~z'xO2S58!uy&`O2S59f7!uy<`!uy%9!~f7x!ur-7!s5&!uk&!s~$:!uk,`!uk>!sR$;f0Q5:!~W7!s}$4f!ud%gQ4l!ud23@O3S5<Q3A!{b'!$D:%3A!{d'!$Fl&S5=!un%3@O2S5>f8!un;3@!un%>!{f7!#8e&!us+<!s:/!ux%!t0%?!ux+!#yx/!ux2!sR%@f0Q5?!{j7!t&,4g!u}%hQ4k!u}3=O3S5AQ3>!xc'|Q3>!xc'|O2S5B!us&=O2S5Cf9!us<=!us%C!xc7|!un-A!s5&!ui&!s~$D!ui,=!ui>!sR$Ef0Q5D!xc7!s}$4h!ud%iQ4j!{I3QO3S5FQ3;!xc'2pbQ3;!x`'2pbO2S5G!{M&QO2S5Hf:!{M<Q!uh%H!x]72pb!uj-F!s7+!{Q&!t&$I!{Q,Q!{Q>!sR$Jf0Q5I!xW7!t#&4ie!ue3!xK$KQ37!s?&30Q37!xK&30O2S5L!ua&!vw$Mf;!ua<!xK&M!xK630!u_-K!s5&!u]&!s~$N!u],!xK>!sR%Of0Q5N!xK6!s}%4jeO4!s$1!$;3\!#B3$O:!vV4PO3S5!$D0$6!#|k%!#Ji%3S5Q!#nQ$S5R!#8t&!#UI'5S!v\:P!v\$!w1%PO2!#8h6!t/'!vh+P!s:/!vm&PO2S5T!vm,P!vm>!sR$Uf0Q5T!#8d6!t>3!#E:&g07>nS5VO3!uk/WeQ5W!vF4YO3S5X!vF0WQ1\Q2wQ1U!v6/YO2S5Z!#r+'!#RNA!#LB=g02W_S5[Q!#RB%BQ11Q3cO2O3Q4OQ!s?%!sE21[O2O3g05hQ!s>$CQ2IO3O3!#MZ'!#QwC!ul%Wf0!t9$!$>$$f0!t#$Q5YO2O3!#QY&!$S`$1!#QT&!x{8Y!x{-Y!x{85Z!xv-X!s5&!xq&!vi$\!xq,Y!xq>!t8%5\!xn6!t1/!xi,55kO3!sB$S5]eQ5]!xa33oO3S5^Q!xa-40!xF+4:!ui93o!ui,3o!ui84!#3K-^!s5&!#8p%oO2S5_!#8p+o!#8p=!t8%5_!ui6!t1/!{T-@RO!#mG$S5`eQ5`!{L4_O3S5aQ3P!s?'JQ3PQ4;!x1&_O2S5bf1!#69;_!ta%b!~T7J!ul-a!s5&!xW&!s~$c!xW,_!xW>!sR$df0Q5c!~J7J!uo5!$I0,5eeQ5e!um4zO3S5fQ!xX,fP!$4L'5g!sT%fOQ5g!#5]$fOO2!v0&zO2S5hf0!v0<z!v0%h!v05fO!v/-f!s4%!v-&!s|$i!v-,z!v->!sR$jf0Q5i!v-5!t2/!v,,HO3fOO3S5keQ5k!{^4WO3S5lQ5RQ!#83:3W!{K-W!#83Il!#8343WO2S5m!{U,W!{U>!sR$nf0Q5m!#83QB6S5o!#830peQ5p!xv4<O3S5qQ3M!s?'SQ3M!#;A&SO2S5!#V1&<O2S5sf2!xf<<!xf%s!v97S!v4-q!s5&!xh&!s~$t!xh,<!xh>!sR$uf0Q5t!v/7S!xi7!$Q`'5veQ5vep+01V!$Sm+!$SR[0Q3T!$yA&Q1Gf1Q3TQ5VO3Q2TO!$IL,2!}F0!s>,3!zW+S!s=/4!sm$!x&0!sC,5!uH0Q2k!$O83Q!#_7/5wO1!sI9!$SS@Q!#_<1!sI;!$SKDQ!#_>-!sF;!$RQBQ!#_@-!sF;!$Qy<Q!#_B-O!$QFO!$27-!$7A%S5!$iw'S5yQ1m!t/$!$4M$fp+01e!$4M$dO3f5Q5w!tW,7!w@3!sA,8!w83!sA,9!w07!sE,:!w$0!s>,;!vx5!sC,<!vp0!s>,=!vh2!s@,>!vc0Q1mf?!ul$S5z!|Z+!#3a'@Q!#Ih$3Q37f1Q!$Q0%!sV$!#J#%{Q3:!sM,!~N+5{!$Q,2!sI$QO3Q!$Pn-!sp&QO2S5|Q3:!sM,!sp,|!$Pp4Q!#Ps$3S5}Q!$PV-!u?&~!#Q8$60Q3:!sS-6!#>:+60!$P^2!sL$@O3Q!$P<-!tm%3@O2S62Q3:!sM,!sp,2!$P>7!u=$`O3Q!$P%-!ud&`O2S63Q3:!sM,!su,3!$P'2!sI$gO3Q!$Og-!sp&gO2S64Q3:!sM,!sp,4!$Oi9!sP$fO3Q!$OQ-!sw&fO2S65Q3:!sM,!sw,5p!$OS4!sL$;O3Q!$O;-!ss&;O2S66Q3:!sM,!ss,6p!$O=4!sL$!$O>'!$O$-!sx&!#gq'67Q3:!sW2!t&,7!$O&2!sN$<O3Q!$Nm-!sz&<O2S68Q3:!sM,!sp,8!$No2!xn$WO3Q5R!$NW+!y=&WO2S69Q3:!sM,!sp,9!#8T,!su+K!t@$!$N_1l!$N_4!ty&zO2S6:Q3:!s_,!t/,:fk!t%/L!sH$_O3Q3PfI!so&L!so&_O2S6;Q3:!sM,!so,;!$PS1M!sI$P!ts0Q2T!#E;'6<fK!t-&M!t-&PO2S6=Q3:!sc,!t-,=!sc$g08TPS6>Q2TfnO2g08U2S6?Q1q!s8&Q1TfnQ2TO2!$nT%nO2O3!s2&oO2Q2MQ!sV+!${l$fp!sV%!#8U35yQ5~p+02Bp+02AO6p+02@O3f1!sf&qO2g06l;S6@!s[%2N!s^%fB!$>\$!s`&!s^$!$AD99!s57!s>2!s/%Z!$A\8!s$3S6A!$Al+6A!$AG$6Bg08UVS6CQ3x!$Aw,YO1S6D!$Aw+6D!sV&E!$QM%3@O1S6F!sS$<O1S6G!sS&6FQ6G!sS&Hg08VHS6Ig08X<S6Jg08Z0S6Kf!#hU&2T!xu&2M!wR$!x{$5O2S6LQ21Q38fC!zg$!s;$O2S6MQ2N!$Px0fr!si2Q2T!sj&NQ6LO2S6O!s[4!tG2f0Q21fs!t4+P!t4A^!sE/11!s%$n!ss,!$#v$6Q!sL$Q1qf2f1O2S6!$y2%Q1q!sI%!sX,!sG&S!s~&1000S6TQ6R!sI,3f!th$U!sI-g08[d!sq%f0n20!$v[&12!s-%0i2F1m!tu$Fi2G1n!s1$GS6V!u'&6TpB112F!s+$GS6W!}A$fs!sE&!$%k9J!$%0-S6X!$-1b4W!$7U,6!$,~+6Y!$#}G:S6Z!wK'qf0!vh%[!w'%!$0S1!$5B$S6\f0ftQ2Tf2!$#~&O3i2H2H0!s4$HQ21fr!yZ&]g075VS6^!xp%!$1$T!$+&:JQ4YO7S6_!$4d_4R!%&F/!w3G!#^^$!{Q$!$+Q&S6`!$1JGnQ4]Q4ZO2S6a!$0Q&of!$4j$f!sz&!$4e1fsfq!$4a&O2S6bO6Q6NQ6^Q2T!$;b/3aQ27Q4?!$F{$Q!$G+&Q4FQ!$FR$Q!$FM8!$1<0!zV%f2!s65JO4!$1'P!viGE!u0$=O2S6c!$@53!x~P!$0k94!$ClB6cQ2DQ!$7O'!tN\2JQ4N!sd-6`!$AnF!}8%!s+$<!s+$=!xB06[!$@{$4\O2!$6q12O2S6df5!s?,of3!y_%3!y_3!$@A<!$@;%f0Q2U!t+/sO2fsQ2Tf1fqp+01BO7!zA'O6Q38fB!#A6%ef6!s7+PO2S6ff4!#=g$8Q5~Q!$3\-5~Q3!#SK-6!$1_0!sE&!$3\-6h!sH7!$3\-6i!sH7!$3\26j!sL7!$3\'6k!sE7!$3\06l!sJ7!$3\'6m!sE7!$3\,6!sD5!$3\'6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6u!$3\-BQ!#H3-S6v!$3\2!$3Q$B!#Hl-wf9O6S6x!tP'!#[C'vf0Q6w!#\F5!$3=-6v!$3=+5~!s~/y!#O7'1!$3==!t3$y!t3<6!#|U$6hQ6u!u]3;O3S6z!$3,5!$2w$B!#LC%{f:O6S6|!tI4{f0Q6{!tI5p!$2r16zp!$2r-5~!t#&}!uW,!$2r8!t/$}!t/?6!#|F$6iQ6t!uU3fO3S6~!$2g5!$2Y$B!#Og$70f;O6S71!tL351f0Q70!tL9!$2T-6~p!$2T-5~!t#&2!uU,!$2T7!t/%2!t/?6i!uU%jQ6s!uU3gO3S73!$2I9!$27$B!#S;$74f<O6S75!tP46f0Q7!$22I73!$2235~!t/&6!ua,!$227!t7%6!t7C6j!ue%kQ6r!ue3`O3S7!$2#3!$1t$B!#Ve$78f=O6S79!tM4;f0Q78!|37!$1o,7!$1o,5~!sy&:!uP,!$1o7!t%%:!t%<6k!uI%lQ6q!uI23@O3S7;!$1d7!$1T$B!#Z+$7<f>O6S7=!tK4@f0Q7<!yX7!$1O27;!$1O15~!t'&>!uX+!$1O8!t3%!$2\A6l!u]%mQ6!$?t&5}!$172!$1+$B!#?w$7?f?O6S7@!t>4Ef0Q7?!vp7!$1#-}!s5&60Q6!#u=5!sl$60!sl<6m!u#%nQ6o!z%3QO3S7A!$0_4!$0R$B!#`P$7Bf@O6S7C!tH4Jf0Q7B!vN7!$0M/7A!$0M-5~!s}&D!z/,!$0M7!t,%D!t,>6ne!uH3=O3S7E!$0B2!$07$B!#cb$7FfAO6S7G!t?4Of0Q7F!vh6!$02-7E!$02+5~!sy&H!uB,!$027!t%%H!t%<6o!$0#n5~Q3TO:eS7If5f4!vB3zO3S7!$xR$6!#[=%X!#[='7!#>D%frQ!s1'!%I{-Q2]O2S7LQ2]!%I}3S7M!s{,sf0!#U@2]Q11Q6!#CO&38fa!#z&$1O3S7N!s=,E!s=%2O3S7O!#Zh%!%Y@'f4Q7MO3i2I1HpB112Ii2J3YA7!s3$Ji2K3X!s3&Ki2L4Hr7b!s4$Li2M2r7!ta$M!#G&0!uK$Q1T!tq$!%Mf$7P!t^,`!#XH%]O3S7Q!s>,D!s>/R!tw%!v>&SQ6>!s4,TQ6?Q7S!t0&2TO2S7UQ7LO3S7VQ7L!#^2%7SQ7U!t,&!%Nt&f1!w07O3S7W!sP']!sP&2!wZ9XO3i2N4RTEQ!u~$Nf1!tZ$!t5+!u5$YQ1!$24[Q2FQ4O!#RZ-!#Kp>S7Z!z9-!y<%1!s>$[!%MT$!$15%!sT$N!s+$Hf0O1!v:1TO3S7\!so$!u-5!#XYD4T!$j/_4SQ!$bO-!$j/K4O!#YX,7]!#O=J!u]&1T!#YL%7^Q6RQ4V!#NP:f0!z:%f2f6O4!vm9i2O1bn200212O000010211000!s'$fyO1i2P2b!#Z#$P!s+$!%9s$I!s+$J!s+$K!s+$LfrfqfpfSf6f0!#|`&fr!}^$eQ2XfsO6Q!#OG%!#5n2jf0Q6!$Vo7X!#6q,J!s5&!#6q%zO2S7_!#6q+!$,b7!t%$7_!t%B!#M\'1HO3!t4'!s@&!#>j%WO3S7`Q!#6,-!%YF%GY!$~v07aQ1o!s6'!}>3!%Gp+7c!t1'!#4,%7cg08\D!ss0g08\fS7d!tv'!sA,3S7eQ7aO2Q7aQ2MQ7dQ7!uE+!#5#&!#3B%!t];O3f1!s\$!$i1v4O!$l+,!$h{L!$dsB4O!$uD+!$i1H5QQ4[!v821o!#f4&!$hl41p+02?O!$ci+12Ef0O1g06kbQ7eO!#ea5!#][$!#5~II!v:1!u7:!u$3!xf'f0!tg-Gf0O1n1!}u$127!{F$112E1112G!}e'2127!#E`%WO2S7ff7O6S7g!|:4nf0Q7f!|:67!#CN-`!s5&!#G{%!sy$h!#G{+!$5@7!t%%h!t%B!}=+5oO3!s@%f8Q2PQ!%eo%p+02;!$q#+!$qk,JO2S7ieQ!s&2S7jO8OD!#4`$f0O1Q1Tfq!#sN$!#rk%g06mfS7k!#rp=6BQ!#qG$6EQ6HQ6IQ6JQ!#pD96MQ7k!#nj<6O!sE4!se1P!se@2^!sE/!vy%!#oQ'6Q!sC$Q1T!#k1$S7l!#oH%7^!sI'S!sf&1000S7mQ7l!s@'U!s@-g08]I!#o0@Q1y!tT$!$M_$9S7n!t]&7m!|Z$!#?L$9S7o!#o'@!#=;O4T!#nAI7p!t\'^Q!u|'!#;a-S7q!te%t!#n2-!s-$HQ6]Q!#j5/!sq&!#j/;!#>J$BQ4CO1O2!#j<A!#qVa4S!#h,/!#h']T!#h'3!#?jM2dQ!%iO$7l!#gW-2!#gW$!#xm'7r!#@&=1JQ2Tf}!#g5$!#@,%O2!#>b+!#fy$!%C{:!$7D,7s!}l8!%IJG!s2+a!#}@=7t!#}@+7t!%@-'6E!#};&^!%C4,^!%C4'7ug08]ig08_]g08aQ!#372!%Ga57s!%Ga'C!%@13z!$Qh%o!%Nv,S7vp+02C!ut$!#jH$A!#3f8!%NUB!s%8OQ!&3`0!s$1!tu:!%No,S7w!tm<!#lD$!$7@$!u`42T!%Nl&7xO2S7y!#lj/7yQ!#lj/7z!#jN/!sE&!#lj-7{!sH7!#lj-7|!sH7!#lj27}!sL7!#lj'7~!sE7!#lj080!sJ7!#lj'81!sE7!#lj,82!sD4!#lj'83O2S84O2S85O2S86O2S87O2S88O2S89!#lj07x!#lj,8:Q3KQ!#lE5t!sN/2!#lRF8:!#lR+7y!#lR,8;!#>f$!tG/!#lR98;!t3<7zeQ4aQ7{Q89!uE3;O3S8<Q3IQ!#l/5!u@%!$x'$!#l7F8<!#l7/7y!#l7$8=!u<,!#l7<8=!t/?7{!u:%|Q88!u:3fO3S8>Q3GQ!#kl4!u:&!$wJ$!#ktF8>!#kt/7y!#kt$8?!u:,!#kt<8?!t/?7|!u:%}Q87!u:3gO3S8@Q3EQ!#kM4!u:&!$va$!#kUJ8@!#kU37y!#kU$8A!uB,!#kU<8A!t7C7}!uF%~Q86!uF3`O3S8BQ3CQ!#k54!uF&!$v-$!#k=C8B!#k=+7y!#k=$8C!u8,!#k=<8C!t%<7~!u1$80Q85!u123@O3S8DQ3AQ!#jp4!u1%!$uI%!#jxH8D!#jx17y!#jx$8E!u;+!#jx=8E!t3A80!u@%1Q84!u@3=O3S8FQ3>Q!#je4!u@&!$oI$!#jmC8F!$tn+7y!#kh$8G!u6,!#f=8Ef0Q8G!t%<81!u1%2Q83!yV3QO3S8HQ3;Q!#j`4!yV&!$t7$!#jhE8H!#jh-7y!#jh$8I!yZ,!#jh<8I!t,>82e!u-3!w9$JQ37Q!#jH4!u-&!w9&!#jPB8J!#jP+7y!#jP$8K!u&,!#jP<8K!t%<83!#jPn7yQ!$sQ1!ti%_O3S8L!$gc8B!$GW$8M!%/x9!sf%2f0Q8!$vv6!$fU-8L!$gc+7y!s~&N!v@,!$gc75df0Q8N!t%B!#>i'!$gX+8OeQ8O!ub4PO3S8PQ6<!#Dl+6<!%#2&TO2!#Hf&!u`9!$uz$6!#VB62T!u`-P!s5&!u`&PO2S8Q!u`,!$ui75Uf0Q8Q!t%B!u`+!$`2'S8ReQ8R!u`4zO3S8S!#oF+!#nv,!&:F$!#nw97NQ7O!%Na$!$Jo$!vF'7MO3S8!$Bc$I!#nG$!#n@$!#n8$!st$MQ7PQ7QQ7RQ7UQ7TQ!#li4!#lB+TQ7X!#j7%!#kv%!#kh$!#SNW6Y!#icb!$@$/!sr'!#i6S6[Q1T!$GI$!#i3A]Q2T!#i3>!vK$\Q7ZQ!#mK$T!#mK:!#iW?!sY$!#iQP8T!#iG'!{m9!$p&$!#iHC8S!#iH+7y!#iH$8U!{m,!#iH<8U!t%B!~O,!#iH77x!#iH$8VQ7cQ!#aA4!#<<%!$ot$!#aIC8V!#aI+7y!#aI$8W!#<<+!#aI<8W!t%B!~,,!#aI'!}~3<O3S8X!$oB25!$9o&<O2S8Yf8O6S8Z!wv:!$o:$8Y!#6D6!$n+,8X!$o:+7y!t%&[!wv,!$o:75uf0Q8[!t%B!wv,!$o/'8\eQ8\eQ7jO8Q1WQ2TQ1oO2g05i4S8]!{V$!#Xv'OB!#cm-!{W/0!{W/!{S/i2R3YT!{f%Ri2S3YT!sF%S!s+$Ji2T3YT!~#%Ti2U3YT!~:%Ui2V4LSP!sT%Vi2W4LG!s4&Wi2X4LT!s4&Xi2Y3LA!%[P$Yi2Z3LA8!s3$Zi2[3LA9!s3$[i2\4LA1!s[%\i2]4LA1!th%]i2^4LA1!tI%^i2_2R!sN%_!$Zi8zp+01op+01n!$kh$mO3e!v9$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$X!s+$W!s+$VO!#4n$U!s+$T!~u-S!s+$Ri2`3HP!%ar$`i2a2R'!s2$aOGOBOBQ!%#8$OB!x+$pQ3_O2g037f!&&%$2oQ3_Q3c!$w,&W!s8%O2O2O5O6Q!%N2$OB!uc$Ki2b3X!wg&bi2c3X!wT&ci2d3LS!xC%di2e3LG!s3%ei2f3LT!s3%fi2g3LA!sg%gi2h3LA!w$%hi2i3LA!st%ii2j3LA!xd%ji2k3LA!#6}$ki2l3LA5!s3$li2m1R!s1$m!wM532Q35p+01Rp+01Q!wM%P!wM'l!s+$k!s+$!%UL$i!s+$h!s+$g!s+$f!s+$!sV%d!wM&c!s+$b!s+$Ki2n3HP!w5%ni2o3Hh!s3%oi2p2l!%uW$pi2q2R!s2%q!s+$Li2r3H!$+-%r!s+$!$-T$cQ!&Mk02fQ2gQ2hQ2iQ2jQ34!$L+7!#:Y0p!s+$q!s>4M!$wh4p+0!&No$A!#]\,8^O1!sN>!$wr>!sN/!$ww>!sN/!$w|B!sR/!$x%;!sK/!$x-@!sP/!$x3;!sK/!$x8:!sJ/!$x=OlQ1m!sc,!$wq$@f~O6f}O3f{Q8^!t20C!sR$!$wp8p+01D!sK$!$wu8p+01E!sK$!$wz<p+01F!sO$!$x#5p+0!sH&!$x+:p+01H!sM$!$x15p!&Ll'!$x67p+0!%hM$I!$x;/p+01K!sB$O2S8_!$x@3p+01L!sK$!$xE2!s@,O!$xJ%8`Q3:!sW2!#;c'8`!$xO0p+01M!sS$!$xT2!s@,O!$xY%8a!t#&!sW-!t#,a!$x^2p+01N!sU$Q3!u&$!$x`'!s@,!&J>&8b!t%&!sW-!t%,b!$xd0p+01O!sS$!$xi2!s@,!$xn&8c!t#&!sW-!t#,c!$xs5p+01P!sX$!$xx2!s@,O!$x}%8d!t+&!sW-!t+,d!$y&0p+01Q!sS$!$y/2!s@,O!$y4%8e!t#&!sW-!t#,e!$y97p!#8E'!$y>2!s@,O!$yC%8f!t-&!sW-!t-,fp!$yH2p+01S!sV$!$yM2!s@,O!$yR%8g!t&&!sW-!t&,gp!$yW2p+01T!sV$!#hi+!$y\,!sE,O!$ya-8h!t4&!sa3!t9,h!$yf0p+01U!sX$!$yk&p!{,$!t4+!sC%O!$ys%8i!t/&!sZ-!t&,i!$yx0p+01V!sS$!$x'&p!z,%!t&'!sC%O!$x3%8j!t&&!sZ-!t&,j!$x80p+01W!sS$!$z22!'/1'S8!#=k$8p!yD$!tD+!s]%O!$zB%8l!tD&!st-!tD,l!'0#+6>!&h3-!$wu$!&hE/8mQ1TQ1J!&wF'S8nQ2\O3Q2\!#SX%8mQ8!#p[&!$AC&!$EY&!$53$!&i0;8oO2Q8o!$Al5!ur-!sl&3!sl;O3Q!&f'<_O!&f'$Q!&e@3z!&e@$!s<,4f3!xA%!%8k05f4!y\%!xu$!#Bf73p+01ep+01d!#Bf$c!$4h3!#@ZCS8p!#@]/!#<I65~p+01\p+01[!t7%ZO3i2s4STEP!s^$s!#Wo'8m!wY8!x6+!vl'!wA98kQ!t^2!$}-01l!#~N&!t]&!t[$!$}-Z!sA/g!#{Q<!s$1S8!&CH,8!&CH$S8rQ6CQ6EQ3mQ6Hg08cES8sg08e9S8tg08fmS8up+01Y!}+%!yk+!${V,!$|7-_!$|7+8v!${Z4!&H/%!$|8+!vu+5O2S8w!$|<$8x!s`4!tF6f0Q2!sx$!sb%yO2S8z!tAC!sn&f0O2S8{!sT/6VQ6W!#3@'Q1JQ6ZQ6\!$7K$!s\&4!$0g38yQ6^!t2&!$w_U!&%%N!$/8FQ11Q4ZQ4[Q!$-f6!$>J$Wp+01UO3S8|!uC&2S8}O6Q8wQ6^!w/-!uFxJ!uFW2R!uF:!w_'lfmO3S8~!uG+90O6Q8Mf7!$13'!xI,!#`'%!~9'!%Xc'!uh~!uh&_!uhO1nQ6dQ4\O2S91!us5Q!ud'!$?F$!}Z%7If6f7f8O:!#Yq%s!s+$!#bV$!$>l$!#9r:1JO2!$4o$!#5763O!#57:!$?M$!#579!#3f0Q8sQ8tQ!#3W@8v!$?54!}z/8x!sF4!sj5z!sjB{!sF/7nQ7o!~X07pQ7q!s8/!~X9!|D'!z'5!&QR:!&ry,92!#8aM!$819!&u}'!#8>693!#8>+93!$81/mQ7ug08hag08jUg08lI!wY-Q!&XU<92!$7r$7vp+01]!u3$!#<H$[!w59!#>=57w!sb<!$<1$!#j[&1J!}R~!}R%H!}RW4[Q!}G9!#6N%!$8N:1J!$8N&94O2S95!}m+!$8V-!s=$!#Yx,96!$6:/!sE&!$8V-97!sH7!$8V-98!sH7!$8V299!sL7!$8V'9:!sE7!$8V09;!sJ7!$8V'9<!sE7!$8V,9=!sD4!$8V'9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9D!$8V094!#Lg+S9E!$8V;!sN-!$8VG9E!$8V+95!sb,S9F!#k;$!tG/!#qC5vf0Q9F!t3<96eQ4aQ97Q9D!uE3;O3S9G!$8V;!sI%!$8VJ9G!$8V/95!#QY$9H!u<,!$8V<9H!t/?97!u:%8Q9C!u:3fO3S9I!$8V;!sI%!$8VJ9I!$8V/95!#Tq$9J!u:,!$8V<9J!t/?98!u:%9Q9B!u:3gO3S9K!$8V;!sI%!$8VN9K!$8V395!#X=$9L!uB,!$8V<9L!t7C99!uF%:Q9A!uF3`O3S9M!$8V;!sI%!$8VG9M!$8V+95!#[P$9N!u8,!$8V<9N!t%<9:!u1%;Q9@!u123@O3S9O!$8V;!sI%!$8VL9O!$8V195!#^k$9P!u;+!$8V=9P!t3A9;!u@%<Q9?!u@3=O3S9Q!$8V;!sI%!$8VG9Q!$8V+95!#a|$9R!u6,!$8V<9R!t%<9<!u1%=Q9>!yV3QO3S9S!$8V;!sI%!$8VI9S!$8V-95!#e6$9T!yZ,!$8V<9T!t,>9=e!u-3!w9$U!$8V;!sI%!$8VG9U!$8V+95!#h;$9V!u&,!$8V<9V!t%<9>!$8Vn95!$8V494!$38$9W!$8J%!u{9!$+h=!$76-9W!$89+95!#_?$9X!u{,!$+h<9X!t%B!#>L'!#`u$JO3S9YeQ9Y!uE4_O3S9Z!$:u5!#Hm%!uX9!$:kI9Z!uX1_O2S9[!uX,!$:k<9[!uXL!#_8&S9\eQ9\!uX4<O3S9]Q3MQ!$+i7!sI%!$+iG9]!$+i+95!#fZ$9^!uE,!$+i<9^!t%B!uE,!#a@&S9_eQ9_eO:!&z\&oO2Q8]Q1JO1!#MU'!$+a'!#Qn3!$5F<IfH!$j^%!$+s't3LA!%Gt$ti2u3L!$$2%ui2v3L!$$2%v!s+$d!s+$e!s+$!'SY$g!s+$!'R@$i!s+$j!s+$k!s+$l!s+$m!#bM78_p!'C#4!$#F]2!u}+i2w4MNR!$'u$w!$i<$!$i:/!s/&!vM%i2x2!sR&x!sREy4MX1!$:m$y!sT+1!sT;z3MN!&h5$z!sS?2!sS${5Hret!$,b${i2|4Hret!s4$|i2}5Hpro!%[B$}i2~5Hspa!vF%~i304Hs!&i8$30i315Hz!sR&31i323Hsp!s3$2i336Hpcei!s`$33i343Hp!t}$34i354H!s{&35i363Hpb!s3$6i375Hro!sz&7i383Hnx!s3$8i396Hbits!tN%9i3:5!s6$!s5$:i3;4Hty!zf$3;i3<4HtyC!s4$<i3=7Hlens!vp%3=i3>7Hcode!ss&>i3?6!s7%!s6$?i3@5Hof!sE&@i3A4Hof!sC%Ai3B3Hw!y/$3Bi3C3Hc!s3%Ci3D3Hl!s3%DfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:!'tD$f6f5f4f3f2!w~$Ii3E4C_lfi3F4C_cfi3G4C_wfi3H5C_ofsi3I6!s/$2i3J7C_!u&$i3K8!s1&2i3L8C_!uc%i3M5C_tyCi3N!s/$Di3O6C_bitsi3P7!s0%2i3Q4C_nxi3R6C_roomi3S4C_pbi3T5C_pali3U4C_p0i3V7C_!xH$i3W4C_spi3X6C_zromi3Y5C_sp2i3Z6C_s!s^$[6C_p!sC$\5C_reti3]6!s/$2n>0!s#0!zo'I113E13F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]i3^2C'pB213^i3_2KL!wd$_i3`4Hcn!{_$3`i3a4Hm!&q}$3apB012v!s+$u!s+$ti3b2HP!sD$bi3c2Hh!s2$ci3d1!~2$3di3e2M!z=%ei3f1M!s1$fi3g1!{Q%gi3h2R!{P%ho").
Qed.

(* [comment removed for export] *)
Lemma maxlow_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits ->
  (forall jj, 2 <= jj <= 15 -> cA jj = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kleft M MD T -> Kmax0 M MD T ->
  realizes R_segs (zcfg R_segs 97504 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T Hh HP LA7 Hz Hcnt KL K0.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 1) as HR1. pose proof (Hz 15 ltac:(lia)) as Z15.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 1) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K0 Rx) end.
    all: try first [assumption | close_pregs | zreg].
    unfold mxA. apply mx_zero. intros jj Hjj. destruct (Z.eq_dec jj 1) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.                    (* [comment removed for export] *)
    assert (MX1 : mx = 1) by (unfold mxA; apply (mx_found _ 1); [lia | intros jj Hjj; apply Hz; lia | exact NZ]).
    pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ).
    zstep Rfd. zstep Rfd.             (* [comment removed for export] *)
    zstep Rfd. zbool.                 (* [comment removed for export] *)
    zstep Rfd. zstep Rfd.             (* [comment removed for export] *)
    zbr Rfd true.                     (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KL Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. rewrite RTEQ, MX1. cbv zeta. destruct (Z.ltb_spec bits 1); destruct (Z.ltb_spec mn 1); destruct (Z.ltb_spec mn bits); lia.
    + zregv. rewrite MX1. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma count_phase0_s : forall Rb l M MD T av,
  codes = 0 -> m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = av ->
  mem_arr 2 R_segs M (sp + -136) 16 (fun _ => 0) -> mem_u32 R_segs M pb bits ->
  Kmax0 M MD T ->
  realizes R_segs (zcfg R_segs 95860 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T av Hc0 Hh HP LA7 Hcnt HB32 K0.
  pose proof C as C'. open_itc C'.
  assert (ZALL : forall jj, cA jj = 0).
  { intros jj. rewrite cntA_eq, Hc0. unfold cntK. rewrite itm_count_k_0 by lia. apply it_zero_count_spec. }
  assert (MX0 : mx = 0) by (unfold mxA; apply mx_zero; intros; apply ZALL).
  assert (Hcnt' : mem_arr 2 R_segs M (sp + -136) 16 cA).
  { eapply mem_arr_ext; [exact Hcnt|]. intros jj Hjj. cbn beta. symmetry. apply ZALL. }
  open_pregs HP. zkeys. zrebase.
  zbr Rfd true.                       (* [comment removed for export] *)
  zstep Rfd. zsetreg bits ltac:(symmetry; apply swrap32_small; lia).   (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_14 Rx [] M MD T bits) end.
  all: try first [assumption | close_pregs | zreg].
  - intros; apply ZALL.
  - intros R' _ _ _ _ Hmx. exfalso. lia.
  - intros R' HP' XA7 _. eapply maxlow_s; try eassumption.
    + intros; apply ZALL.
    + intros R'' _ _ _ _ _ _ Hmx. exfalso. lia.
Qed.
End S7IT.
End FXG.
End S_It1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.I9S Require Import Base.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require Import ZTac ZArr ZArr4 IDefs ISpecs ITac.
Import S_It0. Import S_It1.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition lowS (z : Z) : Z := if z =? 4294967295 then -1 else z.

(* [comment removed for export] *)
Definition EXA (ty : codetype) (p : Z) : Z := match ty with CODES => p + 808 | LENS => 67232 | DISTS => 67358 end.
Definition BSA (ty : codetype) (p : Z) : Z := match ty with CODES => p + 808 | LENS => 67170 | DISTS => 67294 end.
Definition EXAn (ty : codetype) (p : Z) : Z := match ty with CODES => 0 | _ => EXA ty p end.
Definition BSAn (ty : codetype) (p : Z) : Z := match ty with CODES => 0 | _ => BSA ty p end.
Lemma EXAn_ne : forall ty p, ty <> CODES -> EXAn ty p = EXA ty p. Proof. intros [] p H; [congruence|reflexivity|reflexivity]. Qed.
Lemma BSAn_ne : forall ty p, ty <> CODES -> BSAn ty p = BSA ty p. Proof. intros [] p H; [congruence|reflexivity|reflexivity]. Qed.
Definition NE (ty : codetype) : Z := match ty with CODES => 288 | LENS => 31 | DISTS => 32 end.
Definition isL (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.
Definition isD (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.

Lemma NE_ext_len : forall ty, NE ty = it_ext_len ty 288.
Proof. destruct ty; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma pow2_le15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof.
  intros k Hk. split. - change 1 with (2 ^ 0). apply Z.pow_le_mono_r; lia. - change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.
Lemma sllw_1 : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl 1 (k mod 32)) = 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. pose proof (pow2_le15 k Hk). apply swrap32_small. lia.
Qed.
Lemma sllw_m1 : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl (-1) (k mod 32)) = - 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. pose proof (pow2_le15 k Hk).
  rewrite swrap32_small by lia. lia.
Qed.
Lemma srlw_small : forall a b, 0 <= a < 2147483648 -> 0 <= b < 32 ->
  bv_swrap 32 (Z.shiftr (a mod 4294967296) (b mod 32)) = Z.shiftr a b.
Proof.
  intros a b Ha Hb. rewrite !Z.mod_small by lia.
  assert (0 <= Z.shiftr a b <= a).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]. }
  apply swrap32_small. lia.
Qed.
Lemma mul_S_sub : forall a m, a * Z.of_nat (S m) - a = a * Z.of_nat m.
Proof. intros. rewrite Nat2Z.inj_succ. ring. Qed.
Lemma mul_S_ge : forall a m, 0 <= a -> a <= a * Z.of_nat (S m).
Proof. intros. rewrite Nat2Z.inj_succ. nia. Qed.

Lemma wrap8_mod : forall z, wrap8 z = z mod 256.
Proof. intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Section S7IT3.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).

(* [comment removed for export] *)
Definition pregs6 (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp /\
  zget_l R l kA1 = p + 168 + 2 * lens_ofs /\
  zget_l R l kA3 = p + 160 /\ zget_l R l kA4 = pb /\ zget_l R l kA5 = p + 808.
Ltac open_pregs6 H := unfold pregs6 in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in
  let e := fresh "LA1" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in dand H as (a & b & c & e & g & h & i).
Ltac close_pregs6 := unfold pregs6; split_conj; zreg.

(* [comment removed for export] *)
Definition cregs (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\ zget_l R l kA2 = it_match ty /\
  zget_l R l kT3 = EXA ty p /\ zget_l R l kT4 = BSA ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
Definition cregsN (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\ zget_l R l kA0 = it_match ty /\
  zget_l R l kT3 = EXAn ty p /\ zget_l R l kT2 = BSAn ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
Definition cregsB (R : tree Z) (l : list (positive * Z)) : Prop :=
  pregs6 R l /\ zget_l R l kA7 = rt /\ zget_l R l kT0 = mx /\
  zget_l R l kT3 = EXAn ty p /\ zget_l R l kT2 = BSAn ty p /\ zget_l R l kS2 = 1 /\ zget_l R l kS3 = -1 /\
  zget_l R l kS4 = 2 ^ rt - 1 /\ zget_l R l kS5 = sp + -136.
(* [comment removed for export] *)
Definition sregs (st : ItSt) (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kT6 = t_sym st /\ zget_l R l kT1 = t_len st /\ zget_l R l kA6 = t_drop st /\ zget_l R l kT5 = t_used st /\
  zget_l R l kS1 = t_huff st /\ zget_l R l kS0 = p + 1384 + 4 * t_next st /\ zget_l R l kA2 = 2 ^ t_curr st /\
  zget_l R l kS7 = lowS (t_low st).
(* [comment removed for export] *)
Definition cmem (M : mem) : Prop :=
  mem_wr R_segs M (sp - 192) 192 /\ mem_wr R_segs M p 7176 /\
  mem_arr 2 R_segs M (p + 168) 320 lf /\
  mem_arr 2 R_segs M (p + 808) 288 (arr_get work1Ar) /\
  mem_u64 R_segs M (p + 160) (p + 1384 + 4 * nx) /\
  mem_u64 R_segs M (sp + -184) (isD ty) /\ mem_u64 R_segs M (sp + -176) (isL ty) /\
  mem_arr 2 R_segs M (EXA ty p) (NE ty) (it_extra ty work1Ar) /\ mem_arr 2 R_segs M (BSA ty p) (NE ty) (it_base ty work1Ar).
(* [comment removed for export] *)
Definition smem (st : ItSt) (M : mem) : Prop :=
  mem_arr 2 R_segs M (sp + -136) 16 (arr_get (t_count st)) /\
  mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (t_tbl st)).
(* [comment removed for export] *)
Definition spure (st : ItSt) : Prop :=
  t_work st = work1Ar /\ ZSEP (t_low st = 4294967295 \/ 0 <= t_low st < 32768) /\ ZSEP (t_drop st = 0 \/ t_drop st = rt) /\
  0 <= t_next st /\ nx <= t_next st /\
  (forall j, 0 <= j < 16 -> 0 <= arr_get (t_count st) j < 65536) /\
  (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) /\
  arr_len (t_count st) = 16 /\ arr_len (t_tbl st) = 1444.

Ltac open_cregs H :=
  unfold cregsN in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in let c := fresh "LA2" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  dand H as (hp & a & b & c & d & e & f & g & h & i); open_pregs6 hp.
Ltac open_sregs H :=
  unfold sregs in H;
  let a := fresh "LT6" in let b := fresh "LT1" in let c := fresh "LA6" in let d := fresh "LT5" in
  let e := fresh "LS1" in let f := fresh "LS0" in let g := fresh "LT2" in let h := fresh "LS7" in
  dand H as (a & b & c & d & e & f & g & h).
Ltac open_cmem H :=
  unfold cmem in H;
  let a := fresh "Wf" in let b := fresh "Wp" in let c := fresh "Hlens" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "HslD" in let g := fresh "HslL" in let h := fresh "Hext" in let i := fresh "Hbase" in
  dand H as (a & b & c & d & e & f & g & h & i).
Ltac open_smem H :=
  unfold smem in H; let a := fresh "Hcnt" in let b := fresh "Htbl" in dand H as (a & b).
Ltac open_spure H :=
  unfold spure in H;
  let a := fresh "WK" in let b := fresh "LOWR" in let b2 := fresh "DROPR" in let c := fresh "NX0" in let d := fresh "NX1" in
  let e := fresh "HCr" in let f := fresh "HTr" in let g := fresh "CL" in let h := fresh "TL" in
  dand H as (a & b & b2 & c & d & e & f & g & h).
Ltac close_cregs := unfold cregsN; split_conj; try close_pregs6; zreg.
Ltac close_sregs := unfold sregs; split_conj; zreg.
(* [comment removed for export] *)
Ltac kauto := first
  [ assumption
  | lazymatch goal with
    | |- cregsN _ _ => close_cregs
    | |- sregs (tr_st1 _ _) _ _ => fail
    | |- sregs _ _ _ => close_sregs
    | |- pregs6 _ _ => close_pregs6
    | |- pregs _ _ _ _ _ _ _ _ _ _ => close_pregs
    | |- zget_l _ _ _ = _ => zreg
    | |- zget _ _ = _ => zreg
    | |- m_halted _ = _ => assumption
    end ].

Lemma work1_range : forall j, 0 <= j < 288 -> 0 <= arr_get work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx ty.
  intros j Hj. pose proof C as C'. open_itc C'. unfold work1A. rewrite itm_work_eq.
  apply (sort_k_work_range _ _ _ _ _ 288); [|exact Hj]. intros i Hi. rewrite workA_get. apply Hwf. exact Hi.
Qed.

Lemma rt_facts : 1 <= mx -> 1 <= rt <= 15 /\ mn <= rt <= mx /\ 1 <= mn.
Proof using C zc ret sp pb p wf cf nx ty.
  intros H. pose proof (mxmn_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C H) as (A & B & D & E & F). cbv zeta in F.
  destruct (Z.ltb_spec bits mx); [destruct (Z.ltb_spec mn bits) | destruct (Z.ltb_spec mn mx)]; lia_std.
Qed.

Lemma mx15 : 0 <= mx <= 15.
Proof using. unfold mxA. apply mx_range. Qed.

Lemma xaddr_facts :
  ZSEP (p + 7160 <= EXA ty p \/ EXA ty p + 2 * NE ty <= p + 1384) /\
  ZSEP (p + 7160 <= BSA ty p \/ BSA ty p + 2 * NE ty <= p + 1384) /\
  0 <= EXA ty p /\ EXA ty p + 2 * NE ty <= zc /\   (* [comment removed for export] *)
  0 <= BSA ty p /\ BSA ty p + 2 * NE ty <= zc /\ 0 < NE ty <= 288.
Proof using C ret sp pb wf cf bits nx codes lens_ofs lf.
  pose proof C as C'. open_itc C'. unfold ZSEP in *. destruct ty; cbn [EXA BSA NE]; lia_std.
Qed.
Ltac xaddr := pose proof xaddr_facts as (XS1 & XS2 & XA1 & XA2 & XB1 & XB2 & XN).

Lemma base_range : forall j, 0 <= j < NE ty -> 0 <= it_base ty work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx.
  intros j Hj. pose proof (work1_range j) as W.
  destruct ty; cbn [it_base NE] in *; [apply W; lia_std | apply lbase_range; lia_std | apply dbase_range; lia_std].
Qed.
Lemma ext_range : forall j, 0 <= j < NE ty -> 0 <= it_extra ty work1Ar j < 65536.
Proof using C zc ret sp pb p cf bits nx.
  intros j Hj. pose proof (work1_range j) as W.
  destruct ty; cbn [it_extra NE] in *; [apply W; lia_std | apply lext_range; lia_std | apply dext_range; lia_std].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma here_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> cmem M -> spure st ->
  0 <= t_sym st < 288 -> 0 <= tr_w st < 65536 ->
  (it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty) ->
  (ty = CODES -> tr_w st < it_match ty) ->
  (forall R', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS10 = tr_op X st -> zget_l R' [] kS9 = tr_val X st ->
     realizes R_segs (zcfg R_segs 97000 (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs 96924 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#/GOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g08n=g01S<S10g002]S11O1g01SiS12g00>=S13g01TIS14Q11O2S15O1S16g01Tng01VQg01WGg00;mS17g01XkS18g01YMg01Z0S19g00F1S1:Q!s%1g007@S1;O1O1S1<O1S1=O1S1>O1S1?O1S1@!sA%A!tb$ZNf!tk%[ES1BQ1AO1O3g0901S1Cf5f4O2g091hS1Df7f6f5!sD$3^f5O1g095Sf9O1g03G9S1Eg02?hS1Fg00?=S1Gg004oS1Hf:O1O2g03GTS1IQ!s7%g006bS1J!u65FVS1KQ!u2%LO1S1MO1!s$'S1NO2O2Q1EQ1FQ1Gg097IS1Of;O1O2Q1IQ!s2%Q!t#4!s%4@O1S1PO1S1Q!t-,!t2%RO1S1SO1S1T!t<%Fg007eS1Up,2tyO1Q1Of<!t@&g00C_S1VQ1Of=O1Q!sK+!vY$9:S1W!s7+pB1000Q17g05J6S1X!s@$g05L2S1YO3S1Z!u:&>!sp1!s_'0Q11O1Q1Cf0g02C\S1[Q!yS%\O2Q1Df@f1Q1\O3Q17Q1!xG$gS1]f2Q1\g02<^!x-$:gS1^g09<Y!tN&9>Qp,2lfO1p,8lens_ofsp,2nxg08:n!sB$!s@05codesp,4bitsO4S1_g07;M!sO;O3S1`O6S1afAO2!tl'Q1]f3!tg%;:!tg$@CS1bQ1afBO2O3g02INS1cg02AjS1dg02K6S1ep,2fxQ1d!xS1K!s+'K!s2-!s8/!s5%!|$&fO1S1gO1S1h!xh/iO1S1j!s2%k!s?,g02L[S1lf4Q1\O2f@f?O6f>O3!w^%!s+5i202R'pB1120p,1Cg05CNS1m!w6$!vm=2nx!vr&p,2cfp,2wfp,1pp,2pbp,2spp,3ret!{E:K!uU+nO1S1oO1S1pO1S1qO1S1rO1S1sO1S1tp,2zcO>Q!t_n!sz%Q1c!w_$!wj7!wL/:Q!w1%uO!}12vQ1l!v}$2f>f=O6f<O3f0!yC$!~Q&f0O2S1wQ1If0g05E@S1x!~r0!uD$f1!}U&!s4+Q!~'%!wf'11i!we$1!t&'!sx+FgS1y!sx3c!sx0!s4%!#3kE!s%5S!u^%z!uo1!u{1{O1S1|O1S1}!u%,!t|:HO!ty3w!ty0w!us5!sp'!sV%!xd+!#5?&0MS1~!}{72Q1x!sK$!s^$!s;,F!s3'Q1NO2!tp1!sN,O2S20!sS$2lfQ!t00f1O2O1S2!vp%!y>+!{2%2!sA$3O1S24!x,,21s!u=$2Q1Z!us%!tS,!sj%LO1S25!v#%E!#3w$!{1&Q1JQ!s|%6O3Q11Q!tf$Q21Q26!vB02!vR,!sg$!#7U'MnS27O3!tD3?O1S28!sY,F!s<$;O!tG'!vK&!tS%24!vj,2n!vw'~!#6t%5Oj!#8K'Q1yO2g03LiS29!u@'2pb!sT$1pg05Qg!#6T+!sA2SQO2O3O2!#8_&5U<S2:p,1p!tk$>O1S2;O2Q1GO3Q1I!t]$1p!t\,!sk$U\O2S2<!#3=$!tw,zcQ1tO2!~f$!s='g05WG!t%$@O1S2=O2S2>!s_,!sR$!|GU|!|==!y;%?!vG%7!x=$:!t4%!uN,29!xO$<g05Y!sN$FQ2>!u^%!v8,0W9!#4{$g02D<S2@!tH$!zC$O2!s@%O3!|w-!s7$!|t%!#7:=!s%C!u0$!s$DS2AO2O2g05Z\S2Bg05\FS2Cg05]nS2Dg09B6S2EfqfpO2S2FO1Q2CQ2D!#<W+qfpg057OS2!xW$_O3!sJ;3jS2HO3Q1`!sJ<1ffS2IO3!#@1,!sQ;7B6S2JO3g09C!#9d&1!ts$K!sZ=CZS2L!sZ$E\!sZ0M!sZ<20>S2NO3!}%'!sO=1bS2OO3Q2@!sOB3FS2PO3Q1Vg02[_S2Q!xR'!#4H%RQ1_O2!t@+2S2S!st%!sq44jS2TO3!|E%spQ!ys&!s%%KQ1=O1S2U!x^+2S2VO3O1O2!s$3!#<O5vQ1l!xg%fofnO6fmO3fkQ2F!tS,rfqQ!xf+!s=,sfrQ!xY+!s=,tfsQ!xL3!sD,uftQ2JO3Q2K!s=/vfuQ2LO3Q2M!s=/wfvQ!w]1!sB,xfwQ!wP1!sB,yfxQ!wC$2S!s=/zfyQ!vg$2VO3Q2B!x#3{fzg01]NS2W!w42s!vu%XO3S2Y!x`5!s_%`VS2ZO3p,3vgp!y/7!sM%b:S2[!sM%t!sM>hJS2\!tU$!#6H%Q!#F/5fO1S2]O1S2^O1S2_!xp,`g055NS2aQ2R!#==/O2S2b!tE=kRS2c!ut&!tB3:Q!t:%d!#3]&e!t:%f!su=m6S2gO3p,2pb!{D4!sI%nZS2h!t@:!#HS'oO1S2iO1S2j!#5--kO2S2l!{S3!{M;{fzO2fyfxO6fwO3f9Q2Y!t\,|f{Q!x-/!s@,}f|Q!wy/!s@,~f}Q!wl$2b!s=-p+01@f~Q!vg$2f!s@2A!sE$Q!v5-!sE0B!sJ$Q!v1$2l!zf7p+01C!sQ$g09GKS2mO3Q1Hp+01DO1O3S2n!wU4!sZ/7>nS2oO3g00K]S2p!s_+!s\@55kS2q!s\$`]S2r!s\I9HoS2s!s\$dDS2t!s\I1eBS2u!s\$UES2v!s\Jc^S2w!|ACKQ2^!yS%x!y`,O2S2yQ2a!sW$<O1S2zg00]5S2{!tJ'2O2!tNCinS2|O3Q2QQ2Rg00^iS2}!sf,!{e2!sa/282S2~O3g09JSS30g00bQS31!sc'1!#7v4!{K:!s|,O2p!z++O6f~O3f{Q2n!tN0D!sU$Q2oO3Q!xw%E!#6H/!s8$!sO$Q2qO3Q!xe%F!sJ4F!sO$Q2sO3Q!xS%G!sJ4G!sO$Q2uO3Q!xA%H!sJ4!{'$GQ!x4'!wZ%2zQ!wM%I!wM'!sZ0I!s_$Q!w@,Q!w;%J!w;%!sR0J!sW$Q2~O3Q30Q!w#%K!w#%!|w+g02@DS32Q1d!sU%1V!#EO%tO2Q1tO4S3!xx,!sN,!z0;!s%122O1S34O1S35!z?-!#5%&36O4!t&'g02GgS37Q2R!tZ+2`!t1&2e!sV%8!#Yr$6!t_,!sV1lQ1Ng000jS39Q11g09LB!#Ta=wfO4S3:O2S3;!s{,g02F@S3<!s},f!wf/!#KJ%O2S3=!u5,Q!sV-!#@I7!#Y3+2S3>g09N5S3?!#>t&!snM:Q1gO1S3@O1S3AO1S3B!s|'Cg09OcS3D!s|6!vF/g09QQ!#D[-3EQ!#_a'g00AiS3F!s5$Q!v;%G!v;%!sm5S?!sm0H!sm0D<S3I!sm/JO6!#C/4!~9>K!{@%!~9$!{_%O6p!|}$3p!~%$33!zP,J!zP$36O4!tt0KQ2`Q!yN+!sA0L!yF%Q3;O6!w=,MQ2fQ3=O4!s9,NQ3>Q!wr-!s@,OQ3CQ!w6-!t-0PQ!vv/Q3G!tN2QQ!vO/Q3JO6!#;F-g06g=S3Kg003;S3Lp+01UO1Q3:O3S3M!zl,9TmS3NQ!#RO&!~G&UO!#Uz1!s%m23O1S3OO1S3P!~45!s$GS3QO!#P/+!u$,O2Q1I!u72RO1S3R!yE&1!{8,!uh-!#7P$!sW$G!#5['!s;-_O3!sb0!tD%!#6f$!tD$!s@-!~=$!sB9!#ZL-Q2;!~b%S!u=-!#3z$0IhS3Tp+01WO1f1O3S3U!uO&U!#_A131jpB1123!t3:1J!#6\3KQ!~Y%VO1S3W!vq/X!t_%Y!t_5mLS3Z!t_0[!t_&[Q!#^w3!#>61g06cUS3\!yp$T!wn,2;!#=z0!sH&Z!sH,3X!#NW6!~N>!t+$S!~N%R!|0$!~N%P!~N%KQ3MQ!{O5VO1Q!ye7V!ye1!sM$!y]+!yU6W!yU7W!yU-!yM0X!t+%!yE0Y!s:%1Q!y'4!vX&\!wE']!th&]!#bL43!sU$!x33!vw&]!sg'^!sg&^!x-6!wW1!tG'!wy&!wt6]!wt+g09VRQ1E!v<'F!#E1:!s%5nO1S3_O1S3`!~O62S3aQ3EO!#^8%Q3EQ2aQ2R!#5U+O2S3bO2S3cQ2y!wj%S3d!tZ03aQ3H!si,HQ!sW%e!sW-f!vU-EO2S3g!s7&3c!#_?%S3h!sJ-HO2S3i!sJ'e!sJ+j!s9$IQ1G!tp1k!s_$!#7Y'!#va$S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2!u9$dQ3q!{_>_p+01^!{_%]!wv%!{_$[O3f0!sd'EQ3fQ3p!sm>cp+01b!sm%ap+01`!sm%_!sm%!sd%EQ3gQ3o!sm>gp+01f!sm%ep+01d!sm%c!sm%!sd%EQ3hQ3n!sm>kp+01j!sm%ip+01h!sm%g!sm%!sd%EQ3iQ3m!sm>op+01n!sm%mp+01l!sm%k!sm%!sd%EQ3jQ3l!sm=23p+022!sm$21p+020!sm%o!sm%jQ3lg09XN!#7#2!xP&r!}F4:!}?%s!}?&s!~$6g09ZJ!sw3!ye,O2S3t!s~-!#Ab'!t$%u!t$&u!t$9\E!tU$!sg/F!sg1v!sg&v!sg6!sP%1X!s%$!sg'1Uf0!#5,%!s2&!#?$&P!#9X$wO2O2f0Q1[g02OmS3xO1Q12Q3xO1g02^HS3yQ!$'J$2Q7S3z!s3&3EnS3{g02R9S3|!sH'RdS3}g02SCS3~Q3~g02ScS40g02TCS41Q!sQ&Q3}Q!sG$Q!sB%gS42Q11g02URS43!w#$GO2S44g02V5S45Q!s<&JQ2dO1S46O2S47O4g02W?S48O7Q!t,9Q!t$$Q47Q!sk+3wO2S49O4Q48O7O7g02XB!sb+40O2S4:g02Xdf0f2g01EDS4;g00;MS4<g02YVS4=O2Q17Q!s6$Z6f0f2O2Q4=O3dg02Zb!u9%f1O3O4S4>i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!x/,46!x'%46Q!wr'i277__arith!sT$7!x]/Q!#:Q&F!s3'!s^&eQ1[Q!xL/Q!xG&Q!xB&Q3{!v^9!vu@4!vu$!vj'S4?!sVB9!sV0O7Q4:Q4>!v5%!v%%!ux3!wt%@Q1FQ3w!u{+!up5g09^?S4A!uu-4A!uu~!uu-4!uE&Q4?!uHG1GO2Q4@!u=9Q27!u8-27!u8,i281cn011280003010101!sg$8!sg/!#4;'!si%!#KR'!sk$g077_S4BQ3KQ3Lp+02;O1Q3K!#5b1f0!#_w$2<O1O3S4C!#3~$4C!#3~%i291apB0129p+01oQ3:fUO6!#6P4!sm&;!sm%D!sm&D!sm&Q!tW/<!tW&!u'0!t[0=O1!#ws$IQ1V!sB&1!sB&>!#Z&$!ut/!$3@2!t~2VO6!t;6!u&,<!t<5!sC,=!t=E!#:D%<!uv%2!$4,&g02[AS4EQ!#Zs&2=!sM$Q1pO!#59$7!uj%!#Z~&!#uz%3i2:1z!u:$:fbg02ccS4F!t3&!si%O2Q1pO2S4Gg02eHS4H!t,2O6!#DZ%4G!t,,>!t,%Q!ta/>!s_$Q3_!ta1!#]5,2@O1O2O3!t_&dQ!tZ+!sb%O2Q3_O2S4IQ!tU%!sy-!tU,I!sy0?!sy%!tX0?!sb$Q1L!tX1!#_C32!~V$!t`-f!t`,!sj%O2Q1LO2S4J!t`&!t%-!t`,J!t%6@!t%'!th0@!sj$Q2]!vB2vp+02BO1!tX+h!tX,!sZ%O2Q2]O2S4K!tX&!sq-!tX,K!sq&A!wd4A!sZ$Q3O!tH2tp+02C!tH-j!tH,!sZ%O2Q3OO2S4L!tH&!sq-!tH,L!sq&B!tH4B!sZ$Q2U!tH2rp+02D!tH-l!tH,!sZ%O2Q2UO2S4M!tH&!sq-!tH,M!sq&C!tH4C!sZ$Q22!tH2pp+02E!tH-n!tH,!sZ%O2Q22O2S4N!tH&!sq-!tH,N!sq&D!tH4D!sZ$Q1?!z@2!sr$F!tH-p!tH,!sZ%O2Q1?O2S4O!tH&!sq-!tH,O!sq&E!tH4E!sZ$Q1>!uj2l!tA'S4Pfr!tD,!sV%O2Q1>O2S4Q!tD&!sm-!tD,Q!#qS$!t=/F!sS$Q23!t=0!#rB%!t?'Rft!t?,!sX%O2Q23O2S4S!t?&!so-!t?,S!#s3&!tA/G!sU$Q34!uX2f!t?,Tfv!t?,!sV%O2Q34O2S4U!t?&!sm-!t?,U!#ti$!t=/!sS%Q1o!t=2!uV-Vfx!t=,!sV%O2Q1oO2S4W!t=&!sm-!t=,W!#vB$!t=/I!sS$Q1f!vo2!#w+$!t@'Xfz!t@,!sY%O2Q1fO2S4Y!t@&!sp-!t@,Y!#wv'!tC/J!sV$Q1<!tC4g!tC-Zf|!tC,!sY%O2Q1<O2S4[!tC&!sp-!tC,[!#yU'!tC/K!sV$Q1K!$$Y'!v|-X!tE,\f~!tE,!s[%O2!s]+2S4]!tJ&!sw3!tO,]!sw$!tL0L!sX$Q3@!tG2V!tG,^p+01A!tJ,!sY%O2Q3@O2S4_!tE&!sp-!t@,_!$&N$!t@/M!sS$Q2^!t@2S!t@,`p+01C!t@,!sY%O2Q2^O2S4a!t@&!sp-!t@,a!$+#$!t@/N!sS$Q2d!t@2!$+k&!tE'bp+01E!tE,!s^%O2Q2dO2S4c!tE&!su-!tE,c!$,b,!tJ/O!sX$Q25!#5X1J!tJ2dp+01G!tJ,!s^%O2Q25O2S4e!tJ&!su-!tJ,e!$/J,!tJ/P!sX$Q1=!un2M!tE,fp+01I!tE,!sY%O2Q1=O2S4g!tE&!sp-!tE,g!$1$$!t@/Q!sS$Q1KQ34O1S4h!tH2K!tH,ip+01K!tH,!sa%O2Q4hO2S4j!tH&!sx&4h!tH/j!$2a$!tH/R!sS$Q1g!w-2!$3O+!tG'kp+01M!tG,!s`%O2Q1gO2S4l!tG&!sw-!tG,l!$4H/!tN/S!sZ$Q1n!tN2`!tG,mp+01O!tG,!sY%O2Q1nO2S4n!tG&!sp-!tG,n!$6$$!t@/T!sS$Q1M!t@2_!t@,op+01Q!t@,!sY%O2Q1MO2S4p!t@&!sp-!t@,p!sp$g0609S4q!#\0,fHQ1\!tw,!vE$g02h[S4rQ19!$Ec$4s!#p|,!#{W4!s>+!sG2!s%/!sm$t!#dl5!s$8S4ug02i>S4vg02iZS4wQ4sQ4uO2d!u=$1eS4xQ!tq&fO1S4yQ1J!#mT$4zQ4vQ4wQ4yQ4z!sX$S4{Q4rQ!sK&OO1S4|!sK-|!sK$!su'nO1S4}Q28!sH'}Q28!sm&~g09`;g09aog09ccp!{6%!x7%!wE$VO!$Ms$!#`;3~Q1vQ2zO2Q1lfIg030ES50Q15g00>]S51Q14!s`$hg014bS52f0Q2:Q28Q2=O2O2O4Q1\O3!#`u$!xk&6!z4%!y:&Q!xI/!$Du4KQ1uO1S53O1S54O1S5!$$F'fHQ!tZ$Q!tU-Q52!uJ-28O2S56!tS&S57!yK2!v~$!y>S!s51!#voLS5!wc+sQ5!wc&59g09eWS5:Q4{Q!x`&}Q!xX,}!xX'S5;g09fCg09h7g09ik!x6$g067mS5<!$Vs7!vJ,S5=fH!wm$9k_S5>Q2:Q56Q2AO2!t/$S5?!#lo&!v\'O2S5@Q!vR4g07[RS5AQ11Q5?Q5@g09l?S5B!yb2!#ZN0g02PYS5CQ11f!t$$D!#ZX&g02QUS5E!#ZF7!#Zt[g02V\S5F!tY$;O2S5G!#]{&5H!sfA5Gg03FRS5I!#c<&NO2S5J!#^3'S5KQ1BQ3~!#\e<!t2EQ!t,,JQ1{O1S5LO2S5M!t5+O8!#\z:i2;4__x1!|O$;Q11Q!#j,,!v}%NQ1If1Q5L!#h61;!#Lj'WO1p!#@b$S5O!#]_$O2O4g06:CS5P!yf+!yO$!|v6@O4Q57O3S5Q!|dLK!|d7!#tu63AO1!s$IS5R!|d-R!#6j%2j=S5S!|^'yQ24!#68+24!#68%{g09n5g09oig0:!#@?%!#5n%2l!#5g:5=!#5g+!v661~f0!|X0W!|X%TO2O4!vf7T!s=92!se,Q28!#6G+3!#6K?g05aJS5U!#6P8KQ!#6@$V!v['!xH81~Q2lQ5@O2S5WO4Q5QO3S5X!xSI!x;/!xD1!$%Q-!x57Y!x5-Y!#5H%Z!#;G+2iO1S5[!x5,5[!sK&\!xU&19!$H7$5]Q1G!sN&!s2$!sN&^!$2|'!#4X+g0:3Qg0:5Eg0:79!xp$fv!xr&5WQ!#@d-!v5%T!#];+!sD$!#5@55AlS5_!sh$CQ11f2O2S5`f!#i&'O4S5a!#i/'!#3->g02W_S5b!sr$!s+%G!#3<%2k!$m=$5hQS5cQ11!s>'RO2S5dQ!#5Q%!$T_%2S5eO3O3S5fg05BJS5gQ5f!#in'!#3m8!#3e$i2<4__x2!s4$<!uj'7!s+$~!{U&kO2!{Z%f!#vD$5hQ5hO3!#3x$!s+$<!#3~/,1pO2!#j[&~!w/$GO2g05i4S5iQ5WO1O6!vz6Q!#9,+Q!#9$9!#7B,5K!#6A<!#692!#6/&!#yU$!#6/-Q!#5t&S5jfN!#;',5jO2g02g2S5k!#<l8!|v?:Q3_O1S5l!#hj2VO1O3S5mO4Q5XO3p!#@@_!s;-!$C66!s$3S5n!}<-n!#5~$!#6F$5\Q4r!|^$!#OO$!|o-!$[I&dO3g0:8mg0::ag0:<U!|^$g08TPS5o!xX$m!sU,S5p!$y#08U2S5qQ1IQ!s@1!#lV05pO2g0000S5r!sO2O3Q5rQ1~!vq3W!#W{$!tG'!t&04<Q!tB%!s]5X!s]1S5s!td>sO2!$r_>!y&+3O1S5tO1S5!$r^'S5vQ1lfL!#728!tc2Z!y5%w!tf/x!#9945lQ5w!#9P7!#4v$!#:@-Z!sl%y!#:@:y!#:@@Z!#:@53O3S5z!#:G$W!{<%6p+02UO3f1!w49Y!w43{!y416l;S5|!vy$g06mfS5}Q1dQ5vfLQ5z!t7,!t5$!#:<<!#?l:!s21!$\z'!s$BS5~!|?-~!#9`$60g0:>IS61Q!#O%-2]O1S62!#:`+62!sV&!#O+&!~p$64!u,$oO1S65!sS&64Q65!sS&6g0:?;S67g0:@oS68g0:BcS69p+02T!#O=&!zW+!#7S$4<g00RmS6:Q5rQ2:!wF6[!yo$6;!wI-6<!#J?$2:f0!s0$S6=O2O1S6>Q5}!#O#+!#;t$x!t:+Q!t5$!#Op$!tX,!sg%?!sg%@!sg-S6A!u,<!sq%Q6<f0!s_%B!tH0<Q1E!sO+f0O1!sD$!s8%f1Q4=O3S6C!$tu+4<f0!s<$!s[,1!s[&!sK%S6DQ6C!sD,2!sD0g074Tf0O1f0n20010!s#$12!s-%0i2=1b!ti$=S6E!sh$DpB1!s5$Ff0!u?%!{</S6GQ1!$zv'!tB$5rf1f0O2S6H!tw&If2f!sR$I!u>'I!sI%!sX,!sG&J!sX$!u?'KQ6I!sI,3f2O2S6L!sI-g08[d!sq%!uF;>1m!uF$>i2?1n!s1$?S6M!u'&6K!uT$>!s+$?S6N!#A]$!yo2\!yo%O!yo/P!xY2!#>$5a!#>$B!#Mw@!#Ad0!tI-QO3S6RQ5IQ5e!#Oy&6S!#>s'6S!#>sB!#A?0I!#A9$!t/-T!wS%U!sB&!tK0V!wL%W!#?G-!#AV+!v1+!v`2]!v`%Xf3O3!#Nh%3i2@1H!s3$@!#B%%@Q6?g075VS6Y!v}2!#A|S!#R5\!$2>1!#S-m!#3F$Z!#T5+6[!wqCS6\!|k'wQ1Ff0!$/n%!#Cx-!$yT$S6]!wZ/S6^!wW/fP!#F,&O2S6_O6Q2:Q5x!ta&`Q6Y!#5U&!w0~!w03!#V?+!#Pj$!v4'a!w;C!$5&E6R!#J:'!sS?!|V%!wZ-!#H?F1!$Ar,T!wB%b!$3A+6VO2Q1IQ6V!w`&!#Wc16;fO!wS/cO6Q4FfL!#jZ$6df6O6Q!#H_:!#BQ'!#>rM!s/'5l!#>;36e!#>;+6e!#GT+!#>0&5lO1S6f!#>0,f!#=[%g!sK'G!sC,!#Q_&6hQ5^g0:DWg0:FKg0:H?p+02Tg0:J3S6i!#U3;tO1S6j!uZ/!#C<03`Q1GO4S6kQ5zO3S6l!uyC!#AX1:!s%Cs!v@3m!vS3!sA,!#K1,6!#K1%6h!#A@%2^O1S6o!tX$qO1S6p!#A@&oQ6p!#K1&KZg0:MNg0:OB!#A4$6lQ16p+02LQ1lfM!uw&6k!#F>56<!#G\76;!#G\I[!#7x$q!#G\96q!#G\@[!#G\8O3S6rO2S6sg077DS6tQ2EQ6sQ1\O2S6u!#>g%11Q1]!s=%!%$k+S6v!sE7!%$s&S6w!sE7!%${1S6x!sL7!%%'&S6y!sE7!%%3&S6z!sE7!%%;/S6{!sJ7!%%C/S6|!sJ7!%%K&S6}!sB4!%%P&S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q6t!sj4WO3Q2XO3S77!tM7!$|M,S78!sH7!$|U,S79!sH7!$|]&S7:!sE7!$|b&S7;!sE7!$|d+S7<!sD4!$|c&S7=O2S7>O2S7?O2S7@O2S7AO2!#wd'fMQ6r!~1$!w5%7BQ4\!#d%&X!s2$;!s2%O2S7CQ4FfM!sU+2S7Df>!#wN'18!s+$1g04kPS7E!t$/2f0Q7Di2A1xi2B1en10112A00021012B0!$,7$e!sq&7B!s5&4F!uJ$!t?,FQ4H!u'2!tO4Q7EQ1\!s\/Gf0Q7F!tC41!t4&77eQ6tQ78Q7A!v93<O3S7HQ4Z!s?%!xf%!s5$;!s5+O2S7I!v:&<O2S7Jf?!td8!sw%!v'$J!uy5!yj'!u|+H!s8,!v#&!t+$K!uz,<!uu>!sR$Lf0Q7K!up5!t$,78!us%9Q7@!us3!z?$MQ4X!us,tp!s5$!us't!us$N!us&fO2S7Of@!us<f!us%O!us9t!us/M!s8,!us&!t+$P!us,f!us>!sR$Qf0Q7P!us9!t$%79!us%:Q7?!us3oO3S7RQ4V!{v'b!s2$!{v%bO2S7S!um&oO2S7TfA!um<o!um%T!{]7b!uj-R!s5&!ug&!s~$U!ug,o!ug>!sR$Vf0Q7U!{N7!s}$7:!ud%;Q7>!ud234O3S7WQ4!#V8&2f!s2$!ud%!vl$X!ud%34O2S7YfB!ud;34!ud%Y!ud7f!ud-W!s5&!ud%!s~%Z!ud+!$=]/!ud2!sR%[f0Q7Z!ud7!s}$7;!ud%<Q7=!ud223O3S7\Q4R!{?'2pb!s4$;!s4'O2S7]!uh%23O2S7^fC!uh;23!uh%^!{=72p!xP/\!s7+!ul%!t&%_!ul+!$Ad/!ul2!sR%`f0Q7_!{;7!t#&7<e!{13>O3S7aQ4!#u+,4P!xK'lO2S7b!{1&>O2S7cfD!{1<>!ua%c!xK7l!u_-a!s5&!{1&!s~$d!{1,>!{1>!sR$ef0Q7d!xK7!s}$7=eO4!s$,Q6u!x[$6vQ76!ut3MO3S7fQ4o!s?'_!s2$!#KK$_O2S7g!ut&MO2S7hf5!ut<M!ut%h!ut61_!ut-f!s5&!ut&!s~$i!ut,M!ut>!sR$jf0Q7i!ut6!s}%6v!s&&tQ6wQ75!uh3nO3S7kQ4m!s?'`!s2$!uh%`O2S7l!uh&nO2S7mf6!uh<n!uh%m!uh7`!uh-k!s5&!uh&!s~$n!uh,n!uh>!sR$of0Q7n!uh7!s}$6w!s&&tQ6xQ74!uh3gO3S7pQ4k!s?'!#XF'4k!uo'!#_V,7q!uv&gO2S7rf7!uv<g!uv%r!uv7!#GT+!u}+p!s<1!v+&!t4$s!v+,g!v+>!sR$tf0Q7s!v+7!t+/6x!s&&tQ6yQ73!v324hO3S7uQ4i!~U'K!s2$!~U%KO2S7v!u}%4hO2S7wf8!u};4h!u}%w!~U7K!uv-u!s5&!uo%!s~%x!uo+!$A2/!uo2!sR%yf0Q7x!~U7!s}$6y!s&&tQ6zQ7!#FG3=O3S7zQ4f!uh'M!s2$!uh%!|h${!xg&=O2S7|f9!xg<=!uh%|!uh7M!uh-z!s5&!xY&!s~$}!xY,=!xY>!sR$~f0Q7}!uh7!s}$6z!s&&tQ6{Q71!#:h25O3S80Q4d!s?'!#w=&d!{]'!#bT'81!#:n%5O2S82f:!#:n;5!ur$82!{[7!#N}&!uw'8!s:0!#:t%!t0$3!#:t+5!#:t=!sR$4f0Q83!{W7!t&,6{!s&&tQ6|Q70!v%3dO3S85Q4b!xk'!#PT$!s7$;!s7-O2S86!v%&dO2S87f;!v%<d!v%%7!xu7@!v%35!s:/!v%&!t0$8!v%,d!v%>!sR$9f0Q88!y#7!t&,6|!s&&tQ6}Q6~!v%3^O3S8:Q4`!v%'S!s2$!u|%SO2S8;!uw&^O2S8<f<!uw<^!uw%<!uw7S!ur-:!s5&!um&!s~$=!um,^!um>!sR$>f0Q8=!um7!s}$6}!s&%!u_13@O3S8?Q4^!u_'V!s2$!u_%VO2S8@!#F5%@O2S8Af=!u_;3@!u_%A!u_7V!u_-?!s5&!#F5%!s~$B!#F5+@!#F5=!sR$Cf0Q8B!u_7!s}$6~!s&$!#@l-!#@r%1CQ6sQ1\O2e!#W[6!%R^'!#wi%8D!#V86!%LR'!sL'E!sL7!%LT'!sL'F!sL7!%LV'!sL'G!sL7!%LX'!sL'H!sL7!%LZ7!#_C$O2S8IO3S8J!s_7!%L_1!#_v%8KO3S8L!sT4!%La-!sQ$1S8MO3S8NO2S8OO2S8PO2S8QO2S8RO2S8S!#X}4?O3S8T!s9$7!$7{%!#u8+!#zj%8U!s\'!#`u'8U!#79&!#ao+!#:+%?O2S8VfE!#:+;?!z[%V!#786!xb,!zb+T!s<1!#::%!t4$W!#::+?!#::=!sR$Xf0Q8W!#7<6!t+/8D!zN$8EQ8S!#4722O3S8Y!vI/!z;%!vI0!#YR%!zV,Q8!#YV%!zi-!vI&2!x}$[fF!#4_;!%-H$8[!}~7p!vI5Y!s<1!#4m%!t4$\!#4m+2!#4m=!sR$]f0Q8\!~47!t+/8E!vI%FQ8R!vI3UO3S8^!vI0r!vI4_!vI'!}S'Q8_!vI'r!vI3UO2S8`fG!vI<U!vI%`!vI7r!vI5^!s<1!vI&!t4$a!vI,U!vI>!sR$bf0Q8a!vI7!t+/8F!vI%GQ8Q!#8D2OO3S8c!vI0t!vI4!#AH&!#4P'Q8!#AJ&!#4c+!vI&3!~X$efH!#8l;O!vI%!#c@7t!vI5c!s<1!#8z%!t4$f!#8z+O!#8z=!sR$gf0Q8f!vI7!t+/8G!vI%HQ8P!yl3]O3S8h!vI0v!vI4!#J?'!#7M&Q8!#JF'v!yl3]O2S8jfI!yl<]!vI%j!vI7v!vI5h!s<1!yl&!t4$k!yl,]!yl>!sR$lf0Q8k!vI7!t+/8H!vI%JQ8O!#7}2LO3S8m!vI/!#:/4\O!%#F/S8n!sl&8IQ8n!vR&8I!#8#'LO2S8ofJ!#8#;L!vK%o!vK68I!vD-m!s5&!#7q%!s~$p!#7q+L!#7q=!sR$qf0Q8p!v=6!s}%8J!v6%LQ8N!||3_O3S8r!v6/!#<^-!v0%!v-+s!v-'KQ8s!v-'K!|v+_O2S8tfK!|v<_!v-%t!v-7!#Pw,8r!s5&!|h&!s~$u!|h,_!|h>!sR$vf0Q8u!v-7!s}$8L!#_'3pO3S8w!u}/!#?/'\O1!|]/x!uz'MQ8x!uz'M!y&+pO2S8yfL!y&<p!uz%y!uz7!#Q1,8w!s5&!y&&!s~$z!y&,p!y&>!sR${f0Q8z!uz7!s}$8N!#E\1Q1D!|Y$!#B'$!tH$!y@1`O3S8|!vA/1^Q1a!vA%2!$>#-3KQ3:Q3K!tm'Gg01>TS8}!tu&4<Q1!$-S$1O2S8~!$H_-!#BN0S9!$64,!#['-Q51!ss&1GQ90O4Q4<Q8~g00?[S9!#[i-90!sT-g00@8S92!%G\&f0Q1VQ9!#[5-2S93O3O1!%Hh&f0Q!s7$4!tA-JQ1rO1S94!$&I$95n!$;]&20000!s401S96O3!v=&9Q5o!$=u297!$J{%!s>1!$JY06<O2Q6GO3S98Q5rQ!$;c-O2S99!$Kj/6X!#Up,9:!sQ1;!t$19:O2S9!#y^'GQ!wm/8~f1!w10!$9k1_!wk%=O4S9>!sW%Q!wD1=!wr/!w?,!si$VQ9=!tj1?!w@/Q3:Q!s8$4Q!w$C@O3!$JS<^!ts%A!v2/B!tF1C!~#'!ur'9>O3O!$Wu$@!%M%$!vR0BO2S9Dp-0!v8'!$7y2!$Zx$!s+-!$Zu%f2!s<'`f2!$[2,9EO4!s71Ff2Q5DO4S9G!$@s`FQ11!#V|$9HQ45!$A+&!$[A$!#|5'9IQ6QO3S9!$i9&S9!$Xs,!tFV9JQ5IQ9H!su+L!su'g03LES9M!sc7f4O6S9NO8!$B?Hi2C4__p!$i[$C!wV-Ff1Q6TO2S9OQ6Wf4!$8o'!$B01!s+$CS9Pf0!{h;!{71!yr2`!yr%Q!{LAQ!z+1R!{L4R!{L8S9SO3!$10-Q9Qf1f6O!v$%7!z],n200212=0000102!sk$11000i2D2b!%Ja$D!s+$=!%Gq%[O1fu!#98+!uk4!$Xr/!sX'!#W%/9T!#7A/g009[Q1aO1S9UO1S9V!#7L2T!#7L&Q91Q9VQ9T!vT4Q9U!t</VQ9TQ9VO2S9W!vR&!sH1!s=$!vW21!~}5XO3!#<H+1G!#:W+[O2S9Y!sB-!#@?1`O2f0!#@l%`O!#da6!sd/8|!s5&!#@F%`O2S9!#{;,`!#@F=!sR$[f0Q9!#{;6!tr0!#X>&3`O3!t?'!#=A/5lO3S9!$FT$!#=A&b!#=AG6Og01?1S9]!w\'!#:Z-97Q98Q!#9b'9;Q!#9-'9=Q!sZ,!#74&!#6U'!sA,!#6U2!#6CD9F!$j3-!#5a_!#5V$!$F5+!#55^!$FT$!#55'!sr+!#4jL!#4b$Q!#4%,9Q!vH-!~Yd!~SD6;!t=-!|106;!yG,!|1$^!|1<5l!|1,5l!|19!sd-9\!s5&!|1%5lO2S9!$%X+5l!|1=!sR%`f0Q9!$%X5!t40!|1+5lO3!s@%O5i2E2zL!v-$EO@OBODi2F3Cw!#93$F!#=|45{O2Q!$b+%Q4=!$b#=60Q!$`V$63Q66Q67Q68Q!$_SBQ6>!$Y^%!$^_:@!sF-S9a!sp>B!sp0!$^/4!$]d+f!$]A$S9b!$^/1!$^R+!$^/&!$[n,9cQ9bQ!$^//!$[i-78;!$^/<!td$=S9dQ4<Q9c!$^&%9ef0Q!$]p46H!tW&Ff!$uj$9f!tv'Ff0f1O2S9g!sR'J!$_z-9hQ9f!s@'L!$_v/8]I!$]X@G1y!tt$G!s+$AS9i!tf&9h!t}$G!s+$AS9jf0Q!$]-~!$]-%G!#C-,eQ6QO3!#A|'k!#3p+k!$\sPFf0!$S?%Ff1Q1~f!&Mo,!$SH0!$\['6X!ua,!$\F-!s-$!$\A-Q6_O6Q6`Q6cO6Q!$Sg$g0:Q6S9!%?2,Q5wO2Q5q!|u2w!$T{$5w!#A\-!#BT05wO2O3!s:16;!$qP+!#MA/O!$Us%O!sv0!&dg?!$Ro+S9mQ1lfP!$NU59B!$Os79A!$OsI^!#D+$n!$Os99n!$Os@^!$pQ99o!$pQ$[p+02Z!$pQ$Y!#L|$!v50X!#4|39mfPQ9o!sc,!sa$!$o}H!s8/!$UZ,!&D`/!s$<S9p!$U-+9!$TY$S9qQ61Q5\Q!$oQ$64Q2;!$oA+2;!sL&rg0:QXS9sg0:SLS9tg0:U@S9up+02X!#5z=!$o<&9=!$no$!$ne%9v!#7+49AQ!#6m?!sq$9=!$n,%9w!sh/9dQ9e!$l6$!#R<2xQ9iQ9jf0!#J0/!#3J~!$i4+9y!#3?+y!#3?O9gQ!#7'&!~}2!#Lz1a!#J5$z!#3:K!$hP-6\Q!$d}1T!$`P,9{!$d}$9A!$d}$9|Q6YQ9A!vW8!$d}C!$d+,!$gEDQ11Q6bQ!$fy0f0Q9=fS!tp/}!$bB$P!$7K$9~f:O6fQ!#?<$IQ1V!t|$!#4>-!%l{+Q1!}0$R!sS+Op!#Pi$!sW0!%oo-aO!%oo$I!#^s1bO!%n21!u:$9f0Q3:f{O6Q1IQ!wg/O2!#WjCDf2Q5`!#HHbI!zL0!#HH_5eQ5IQ9I!#HHb!#V+0f0O2S:!$v6%2O2S:1!#V4C:2f0g05C!#Uv=c!{z$:3f5f1!#I2&i2H3HcB!s3$!$qT$Hi2I2HH!tf$Ig06kbQ1ZO1S:4eQ:4Q4BQ11Q2K!tz$7Q11Q4FfS!$<f%!#4#&f=Q3Eg0:W4S:5!t\$p,1pf0!#Gw,4FfR!s\$Q3EO3!s}'M!s}0T!$9p$:6!t$-?Q3Hg0:XfS:7!t$,!%_Y/FfS!s_$Q3HO3g0:ZX!#<V7!#96+jO1S:8O1S:9O1S::!#8i':;fT!#<=8!vy2!{R$S:<!#`e,:=!#=87:<!#=8Ib!sl%>!#=89:>!#=8@b!#=89:?p+02_p+02^p+02]!#<Q6K!v>1!s>/!#<]-!sD8KQ!'3<$!s$QS:@!#<t+:@!$jO&\@!%71%6!s4$lg0:^`g0:`Tp+02\!#;]7!%FA5:;!%FA'U!vS5g07ZkS:A!u}$VQ:3f0!%Tx%!wn8:!%1k-:!#Bf8:3!xTJc!sl%C!xT;C!xTAc!xT;D!%G\&`!x]$!#Bh$^!#>W'!%SE7!x='!{q%EO1S:F!wf,GfT!t`$!vE+!#mP0:HO2S:IQ:HQ!yy5!%SC$!sD$g07[nQ:H!#5H,1Q50Q3xg05>8g05>dS:J!&z]$?MS:K!s1$3;GS:LQ:Lg03;fS:!'85$2Q!sP$Q!sK$Q:LQ!s>$2!s6'MO2O3O3g05A@O2!#9K&O3S:N!#j<8CQ11f3O2S:O!#iw-!%FH/:P!#AB`e!#[>O!${X9!#i#95O6!#kGF1<O2S:QQ45Q!%U<-:R!#;R^g03<ES:S!t5$GQ5eO3S:TQ5IQ:Q!#D#&:U!$~%`!%&5$@!%V=$:VO2Q45Q:T!$~9G!tZ%!%Vm'S:WO7O8!#lKLJ4__x!|N%J!#=K31Q9OQ1Ef4Q1Ff3!&BR&:X!#BM$f2!yk%Yf4O2S:!'-B%Q:VQ1Vf3!s;%!&R,%:[Q5LO2S:\!#Re,!#>6<J!#><$f0Q3k!&IL-!#5g':3f9f\f4O7!#DL&O4!%b_-!~5$!#3~5HO4Q:?O3S:]!#8~E!#8i4!$|s7!s5'!%h1M:^!#8e,^!$|c$4x!%aq&~g0:bHg0:d<g0:f0!#8c$:]Q16!#6|6VQ:!#Eg/O4Q:DO3Q16!%ej8KQ!#5W+fV!#7-9!&6&3d!#3i$_!#5u0`!#7N&!w36`!#9a;_!#9a-a!#9a8_!#9aId!sl%b!tT;b!#9a@d!$~>:O3S:cp+02a!#9f+Q59Q!%f`'5;g0:gdg0:iXg0:kL!yc$Q:c!wm9!vs8e!vs%d!vs1e!vs>e!vs<d!vs/f!vs9d!vsJ!&|A$:g!tT;g!vsAe!vs=!v;$!#==9KQ!#=5$!&kX'S:ifX!t$$!%i_$!va7f!va%j!va1k!%mJ$:l!%j9,:m!uZ&:kO2S:n!uO7l!uf9k!w<<j!#`p,!w98j!w9Jf!u/%o!w9;o!w9Af!{-?pp+02!{3$b!{8$!#@H&mQ:nQ5BQ:k!#8C/!#?-,!#>Ug!%kz+:q!#<zB!#=DD!#<\b4!#<L/S:rQ!#;zP!#;r;:0Q:XQ!#;N'1GQ:[O2Q!#;:j!{^2g!{^%sf9f`f8!#;O/!%ld,!|O$!yd6nO4Q:pO3S:t!y23!%ldD!s8;!s;'3VO1!s$IS:u!#;O,u!%<i41pO1S:v!%<L+:v!#c'$:w!sK,35O1S:x!sK-x!#<A%{g0:m@g0:o4g0;0hp+02`Q:tQ1!$tT&3!#N%$!#Mt6i!#Mt'Z!va32i!%m7/!#4C3h!wc%y!#4C0zO2S:{!~?;{!~?;:z!#8^=z!#4H;y!#4HBy!#4HIh!u4%|!tQ;|!#4H@h!#4H<O3S:}!#O9&ep+02!&cX$2c!#O9+!t#4!w:+:!%`V/S:~!to:52Q:~!va>~!va<s!vaCs!vaJg!tp$;0!tQ:;0!vaAg!va?Q16!~P/!#Cn/!#<8+;1!{+:Q3EQ!zS&:}O3S;!wS-!wQ$!~oF!#Y@:!~l%BO1!s$GS;3!~j,;3!~j,!%xK'6!~@,26!~@,;2\g0;4Pg0;6Dp+02bQ;2!~@-HQ!~@:;1!~@+\!x58!~@>j!~@$;4!zA0;5O2S;6!xT7!w2+!sE91hQ;6!xs;;5!z|=;5!zA;;4!z|B;4!z|Jj!uS%7!tQ;7!z|Aj!z|?O3S;8!~a'gp+02f!~a%e!~a;!vh+!wa;i!wa%9!wa1:O2S;;!u9;;!wB<:!wB>:!wB<9!wBC9!wBJi!u4%<!tQ;<!wBAi!wBAQ16g0;88!#^u;kO1S;=!}Y'!|5:Q3H!{=';8O3S;>!x;,!x9$!#{6<!#34-!#3[4pO!#3:C?!#3:,?!%Q4%gQ:wQ5^!'1\2Q;5g0;9gg0;;[g0;=O!#5;&1GQ;>!#38+!yuAk!yu%@!yu1AO2S;BO2S;C!si$!$=k&!sq@l!sq%D!sq1EO2S;FO2S;G!{j+1!#zb;!$Kq&1Q:OO4S;H!&#xG!%e/+!&#[$5dQ!#]z%eQ9I!}O'IQ5gQ;!#re'!#GCKS;J!u$-!$8>$!#6K-!#r^%;KO!s,$LQ;LO3!#G84S;M!%d}/;DQ3E!#{5&!|u$C!&kL$5iQ;CO1O6!sA$E!vL=!v<-!#J|:q!#v8_!#_u$!#v8'S;N!#KsB:rQ;N!#KF$!w#OO!u[,:0Q1IQ;Kf3O!'i{+Q:YO2Q:Z!#KB3!w&4Pf0!#K67;@f=f<!#vP&!|/&!~]<B!#;;9;!#lY8;B!#6o;A!#6o=!$1~;;@!#6oB@!#6oIk!};%Q!tQ;Q!#6o@k!#6o@!#C5%U!#C57!#6g,^!t233`Q2:!$Qk-;E!%Z'%QO1S;R!t}:!wd&F!wd;G!u[9F!wd<E!wd>E!wd<D!wdCD!wdJl!wd%S!tQ;S!wdAl!wdCO3S;Tp+02ip+02hp+02gQ5ZQ!&9T$5^!'C`2Q;Eg0;?Cg0;A7g0;Bk!#;<&1HQ;T!#9J0H!#8W;m!#8W$U!#8W0VO2S;WO2S;X!si$!#9J,!sq=n!sq%Y!#g8/!$pA,Q;JQ!#6V2YQ3H!#6V/X!#6V+X!#6V,;OQ!#35<Uf?f>!#35&S;ZfcQ;EQ;ZO2!v#&!{8DVO3Q!{0<;X!{$8!#G{%W!s\;W!{0<V!{0>V!{0<U!{0CU!{0Jm!xR%[!tQ;[!{0Am!{0E!#X33!$+v&a!$-V42KQ!$-Q-!&m{/Ff`!$-Q$!&^%,!#Mk%!sG'b!$-Q$;\!s{1MQ!$-L-!&p>/Ffa!$-L$2M!&:{$aQ1lfb!vp6!$_k,!{T430!{T%]!|G1^O3S;!#mW5!z15^!z1&S;!#nl;!|z+;^O2S;a!#6I9!zG&a!x>;a!zG<^!zG>^!zG<!&<_,S;b!zJ9]!zJI!vd$2S;c!tT;c!zJ@30!zJEO3S;dO2S!%Zr$2EQ;eQ1\O2S;f!%8c/!s=$!%oq,;g!sE7!%oq';h!sE7!%oq2;i!sL7!%oq';j!sE7!%oq';k!sE7!%oq0;l!sJ7!%oq0;m!sJ7!%oq';n!sB4!%oq';oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;v!%oq1!sj&!%oq';w!tM7!%oq-;x!sH7!%oq-;y!sH7!%oq';z!sE7!%oq';{!sE7!%oq,;|!sD4!%oq';}O2S;~O2S<0O2S<1O2S<2!%=r-bQ;dQ1!%oq'<3!%oq2!%of$b!sJ+2S<4fS!$]b7!sp-2f0Q<4!%/r6!%oW,<3!%oW+;e!t0/5Q4H!ti2!t@6Gf0Q<5!%/c6!s|$;!%Y0$;xQ<!ug4<O3S<6!%oG5!%o9$b!$/=$<7fT!u`<!%o9$<!%M:5!%o92<6!%o9/;e!t+&8!u\,!%o98Lf0Q<!%M'5!su,;!%XW$;yQ<1!uZ3fO3S<9!%o-5!%nx$b!%mF$<!'9t%!uZ8!%nx$<:!uZ9!%nx-<9!%nx/;e!t+&;!uZ,!%nx8Qf0Q<;!uZ9!su%;!%XI$;zQ<0!uZ3oO3S<<!%nm2!%nb$b!%m6$<=!':M$!uW8!%nb$<=!zh7!%i8,<<!%nb+;e!s~&>!uQ,!%nb8Vf0Q<>!z^7!sr$;!%X/$;{Q;~!uN234O3S<?!%nW2!%nL$b!%lx$<@fW!uN;!%nL%<@!uN7!%nL,<?!%nL+;e!s~&A!uN+!%nL9[f0Q<A!uN7!sr$;!%WT$;|Q;}!uN223O3S<B!%nA4!%n4$b!%l\$<CfX!uP;!%n4%<C!zQ7!%n4/<B!%n4-;e!t&&D!uT+!%n49`f0Q<D!zO7!st&;|e!zE3>O3S<E!%n%2!%mv$b!%lJ$<FfY!zE<!%mv$<F!wu7!%mv,<E!%mv+;e!s~&G!zE,!%mv8ef0Q<G!wu7!sr$;}!%mk0;f!x,%gQ;v!u^3MO3S<H!%mk2!%m`$b!%l4$<I!%>69!sf%!u^$I!u^6!%m`-<H!%m`+;e!s~&J!u^,!%m`8jf0Q<!&#H4!%mU&;g!s&%6tQ;hQ;u!uR3nO3S<K!%mU2!%mJ$b!%kv$<L!%=Z9!sf%!uR$L!uR7!%mJ,<K!%mJ+;e!s~&M!uR,!%mJ8of0Q<M!uR7!sr$;h!s&%6tQ;iQ;t!uR3gO3S<N!%m?9!%m,$b!$Z~$<O!%=99!sm%!uY$!&$W5!#Dh-!u`+N!s<1!ug&!t4$P!ug,!%m,8tf0Q<!&$T5!sy1;i!s&%6tQ;jQ;s!un24hO3S<Q!%lz2!%lo$b!%kC$<Rf1!ug;!%lo%<R!}N7!%Bv,<Q!%lo+;e!s~&S!uY+!%lo9yf0Q<S!}N7!sr$;j!s&%6tQ;kQ;r!xB3=O3S<T!%ld27{Q;\f0!x1<!%lO$;\!uH7!%BD,<T!%lO+;e!#Q^$<U!w{,!%lO8~f0Q<!&&h7!sr$;k!s&%6tQ;lQ;q!#8k25O3S<V!%lD7!%l4$b!%jV$<WfO!#8n;!%l4$<W!zb7!#K@&!u\+V!s:/!#8t%!t0$X!#8t+!%l4784f0Q<X!z^7!sw,;l!s&%6tQ;mQ;p!uf3dO3S<Y!%l%7!%kq$b!%:=$<ZfP!uf<!%kq$<Z!x?7!%kq2<Y!%kq1;e!t0&[!uf,!%kq789f0Q<[!xI7!sw,;m!s&%6tQ;nQ;o!uf3^O3S<\!%kf2!%k[$b!%j/$<]fQ!ua<!%k[$<]!ua7!%k[,<\!%k[+;e!s~&^!uW,!%k[78>f0Q<^!uW7!sr$;n!s&%!uI13@O3S<_!%kP2!%kE$b!%iq$<`fR!uI;!%kE%<!%\z7!%kE,<_!%kE+;e!s~&a!#C-+!%kE78Cf0Q<!%\a7!sr$;o!s&$O!%k:7;eQ!%k:4!#Pm%!%k:'!#\7%<b!#QY6!%k:'!sL'c!sL7!%k:'!sL'd!sL7!%k:'!sL'e!sL7!%k:'!sL'!#Xt7!%k:7!#Zk$O2S<gO3S<!#Xo7!%k:1!#[F%<iO3S<j!sT4!%k:-!sQ$1S<kO3S<lO2S<mO2S<nO2S<oO2S<pO2S<q!#TF4?O3S<!%W'/!w>%1O!%T#+<!#;<'!#\E'<s!%k:-!tw%!#=z%?O2S<tfZ!#8o;!%k:$<!%W16!xb-!zW+r!s<1!#8}%!t4$u!#8}+!%k:78Xf0Q<!%W46!sy0<b!zC$<cQ<!#9$32O3S<v!v>/!z0%!v>0w!}R'!zK'Q<w!%k/-!v>/2!xr$xf[!#43;!%k/$<x!}h7p!v>5v!s<1!#4A%!t4$y!#4A+!%k/78]f0Q<y!}v7!sy/<c!v>%dQ<!#9X3UO3S<z!v>0r!v>4{!v>'!}='Q<{!%j|-!v>0UO2S<|f\!v><!%j|$<!&+p7r!v>5z!s<1!v>&!t4$}!v>,!%j|78bf0Q<!&+s7!sy/<d!v>%eQ<!#:023OO3S<~!v>0t!v>3=!#Vs&!#4/'Q=0!%jq-!v>/3OO2S=1f]!#8@;!%jq$=1!v>7t!v>5~!s<1!#8N%!t4$2!#8N+!%jq78gf0Q=2!v>7!sy/<e!v>%fQ<n!yV3]O3S=!'O%0v!v>4!&9M&!#6y'Q=4!%jf-!yV0]O2S=5f^!yV<!%jf$=5!v>7v!v>4=!#8@/!yV+!t4$6!yV,!%jf78lf0Q=6!v>7!sy/<!#Rn$<hQ<m!#7F2LO3S=7!v>/!#9P41O!%j[0=8!sl&<gQ=8!vG&<g!#7H'LO2S=9f_!#7H;!%j[$=9!v@6<g!v9-7!s5&!#7:%!s~$:!#7:+!%j[78qf0Q=!#`~41!sr&<!#Ps$<jQ<l!|[3_O3S=;!v'/!#;t-!u}%!u{+<!u{'iQ=<!u{'i!|U+_O2S==f`!|U<!%jP$=!#`G6<i!u{-;!s5&!|G&!s~$!#`G+!%jP88vf0Q=!#`G6!sr%<j!#[G3pO3S=?!ur/!#>:'!$,s$!uo+!&V,&<kQ=@!uo'k!xl+pO2S=Afa!xl<!%jE$=!&1#6<k!uo-?!s5&!xl&!s~$B!xl,!%jE78{f0Q=!&0t6!sr%<l!%j:730!#A'$!t=$!y&1`O3S=!$=20!%Va%31!%Sw?!#yh0!#za4!vr$S=!$=[0=E!#z7%!%ZS=!#Az0S=!+v%'!%jf==FO!%Z@,!#Y3+=F!%]u8!%j\$=F!tk1G!%j\1!s7$!%fAC=HO!%jC/;b!s|1I!%iT%!s>1!%@q0;bO2Q5r!sJ2O3S=J!v9&=D!u}9S=KQ!'7K<32O!'3=0=L!sc1M!tV1=LO2S=N!xQJ4!wg%!%F+/S=PO3S=Q!xT7!%kX1=O!w{:OO2S=R!w~0=QO!%bV/!t4%S!wdFTO!%k#<33!v=3!$3q0=V!%jGID!%##/2Q9EO4S=W!''je:Q!%iT$=XQ5I!$}h&fO2S=Y!%:1f=YQ45Q=X!%:1bS=Z!vI,6UQ1Ff2Q6VO2!%:%C=[!%\4'!z-C5!z-%\!wj1]!#3Y3!y{0\O4S=^O!%]%0=\f1fK!%]%4!{t2UO2S=_Q!%Op/!z\%`!%N{3=!%N{%!{u1Q=RO3S=a!{H2\O2S=b!%Oj6!ui26!ui%cO2S=d!t,$c!ut1e!vZJ8O!%B>1S=fO3S=g!$2F$=h!}b>92Q=gO1S=i!}90!sf$jO4S=k!%lo4=l!}-'!uT>7!uT%mO2S=n!$q4%=iQ=hg0;D_!tC$O4!#;v&!tp-=kO3O3ei2K2H!%ZD$K!%EX&=m!u[1o!}x=!}Vb:QQ5IQ!}=o!%/a'!}=^p!uf-I!%\f%=q!}F$f1!}EGr!}EL9!x+%!$h=0=t!}E495O3S=u!}71s!}74K!%g:61!%g:6!}f,!sUH!%K@$30O!+m#%!#B4&;`!%sAC3!yl$!#X;+S=v!#<u,!%s/3=vO!%s/0=v!%s/<!t&%VQ=v!%s/$=w!%s/2!#Ni$w!%s/F=xO!%i|,;`!#CL+0O2S=y!sB,!#Hv2!%s/'b!%s/:!sd/=C!s5&!#H}%`O2S=z!#H}+!%s/79[f0Q=!&1H6!tg0!#`$&3`O3!t4'!#F'/5lO3S={!s9$7!%r|0!#F'A!#4e-EO3!%mT+!#CC/=IQ=JQ!#B/'=MQ!#AA'=S!sZ-!#?9&=VQ=ZQ!#:_,!t5/]!t50!#9wK=_Q=`Q=aQ!#8m'=dQ!#84'=j!sz-!#6`&=n!%t[2=k!%t['!#5o$=oQ=pQ!~:-!tx/t!tx/!}c%|!}c~!}cZ_!uU-!{S1_!xt,!{S$}!{S<!%rQ+b!%rQ:!sd/={!s5&!{S%5lO2S=~!{S+!%rQ89`f0Q=~!{S7}!{S65lO3!s@%O5i2L3LT!#81$Li2M3LT!$Q4$M!s+$E!s+%OI!s40!%T6$EQ4Ff[!#y4$7!$QO&OB!sB,Y!#{r$6!sB,O=!sn0B!s41O=Q!%SZ$gO2S>0f>O6!sI&!%t7$Mi2N3Hty!s3$Ni2O3Hwm!s3$OODi2P3Cw!z?%P!#=0&!%kY-!%fO,!'WN$!%fO9!%e0-9rQ9sQ9tQ!%d_C9v!'T-49AQ!'SN>9w!sY/6EQ6Ff0Q9xQ6MQ6N!%c~~!%c~-!'N4/>1!#>E'>1!%c~O=qQ:1!%c~7!u9,9z!%ci@9{O6Q9|Q9}O6Q!%aJ$!'Df8!s%$:9O1S>2!$`6'!%kcL!s/$!,7^-O1O1S>!${:,>!${:+5\Q!'D,%;FSg0;HGg0;J;!x}%!'FT9!td0!$Os41GO4S>4Q9oO3S>5!u'N1!$qX3!'CU<O1S>6!uI-6!uI+6g!'C]%5]Q9!'w,&!s2$!%W|%;Kog0;Mcg0;OW!u`%>5!$[~+>!$R%99=!$Z0A9=!$Z0I_O1O2S>!${,:>!${,A_!$Rd:Q16Q!'H|9!%_;+fR!t&33`Q94O4S>8!uxCQ!uxCQ!uxJ`!ux%9!ux;9!uxA`!%?&=>:p+02]p+02\!z:$!'K&B!,Z|3S>;!yo-;!'JH-6o!+4`+!s2$!yi'QKg0;S?g0;U3!{S$Q>:!yiFz!voCz!voJa!vo%!$}T:>!$}TAa!yi>p!+;0$l!%Q_'!y>/:?!w;%=O2S>>Q!$Yi$>>!$Yi$>?!$#:/!s=$!$Yi,>@!sE7!$Yi'>A!sE7!$Yi2>B!sL7!$Yi'>C!sE7!$Yi'>D!sE7!$Yi0>E!sJ7!$Yi0>F!sJ7!$Yi'>G!sB4!$Yi'>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>O!$Yi1!sj&!$Yi'>P!tM7!$Yi->Q!sH7!$Yi->R!sH7!$Yi'>S!sE7!$Yi'>T!sE7!$Yi,>U!sD4!$Yi'>VO2S>WO2S>XO2S>YO2S>Z!$+I-TQ>=Q!$W~'S>[!$Yi8T!sJ+2S>\!&p49!sp-2f0Q>!$=n7!$Yi,>[!$Yi+>>!t0/]Q4H!ti2!t@6Gf0Q>]!#vq6!s|$>PeQ6tQ>QQ>Z!ug3<O3S>^!$Yi;T!$Xc$>_!&oK9!si%!u[$!&;+4!$Yi3>^!$Yi/>>!t+&`!u\,!$Yi<>!$754!$Yi,>Q!uZ%RQ>Y!uZ3!yT$a!$Yi;T!#er$>b!&n\9!si%!uZ$b!uZ9!$Yi->a!$Yi/>>!t+&c!uZ,!$Yi<>c!uZ9!su%>R!uZ%SQ>X!uZ3oO3S>d!$Yi8T!$Xi$>!&mj:!sf%!uW$!&mj7!$Tm,>d!$Yi+>>!s~&f!uQ,!$Yi<>!&mQ7!sr$>S!uN%TQ>W!uN234O3S>g!$Yi8T!$Xi$>h!&lo9!sf%!uN$!'@t6!$Yi->g!$Yi+>>!s~&i!uN+!$Yi=>!'@i6!sr%>T!uN%UQ>V!uN223O3S>j!$Yi:T!$Xe$>k!$Td9!sh%!uP$k!zQ7!$Yi/>j!$Yi->>!t&&l!uT+!$Yi=>l!zO7!st&>Ue!zE3>O3S>m!$Yi8T!$Xi$>n!$T]9!sf%!uK$n!wu7!$Yi,>m!$Yi+>>!s~&o!zE,!$Yi<>o!wu7!sr$>V!$Yi0>?!x,%@Q>O!u^3MO3S>p!$Yi8T!$Xi$>q!'489!sf%!u^$q!u^6!$Yi->p!$Yi+>>!s~&r!u^,!$Yi<>!'Cl4!$Yi&>@!s&%6tQ>AQ>N!uR3nO3S>s!$Yi8T!$Xi$>t!'4'9!sf%!uR$!$@:7!$Yi,>s!$Yi+>>!s~&u!uR,!$Yi<>!$@+7!sr$>A!s&%6tQ>BQ>M!uR3gO3S>v!$Yi<!#Y'$!uO:!$Y_$>0!uO7!#D^+!uV+v!s<1!u]&gO2S>w!u],!$Y_<>w!u]7!sy/>B!s&%6tQ>CQ>L!ud24hO3S>x!$Y_8T!$X_$>y!'`n9!sf%!ug$!&r[6!$Y_->x!$Y_+>>!s~&z!uY+!$Y_=>!#h-6!sr%>C!s&%6tQ>DQ>K!x83=O3S>{!$Y_5:6!'`C9!s\%2f0Q:6!uH7!$Y_,>{!$Y_+>>!$Y_$>|!w{,!$Y_<>|!uH7!sr$>D!s&%6tQ>EQ>J!#8a25O3S>}!$Y_=T!$XU$>~!'`,9!sk%!wy$~!zb7!$Y_2>}!s:/!#8j%5O2S?0!#8j+!$Y_<?0!z^7!sw,>E!s&%6tQ>FQ>I!uf3dO3S?1!$Y_=T!$XU$?2!'`/9!sk%2f0Q?!#g<6!$Y_3?1!$Y_1>>!t0&3!uf,!$Y_<?!'IJ6!sw->F!s&%6tQ>GQ>H!uf3^O3S?4!$Y_8T!$X_$?5!'`$9!sf%!ua$!$Bb7!$Y_,?4!$Y_+>>!s~&6!uW,!$Y_<?!$BT7!sr$>G!s&%!uI13@O3S?7!$Y_8T!$X_$?8!'_h9!sf%!uI$8!uI7!$Y_,?7!$Y_+>>!s~&9!#B|+!$Y_<?9!uI7!sr$>H!s&$O!$Y_7>>!$Y_5!#Pc%!'Es+!&=j$?:!#QO6!'Es+!sL&;!sL7!'Es+!sL&<!sL7!'Es+!sL&=!sL7!'Es+!sL&>!sL7!'Es8bO!$Y_$??O3S?!#Y+7!'Es2!&?d$?AO3S?B!sT4!'Es/bO1O1S?CO3S?DO2S?EO2S?FO2S?GO2S?HO2S?I!#T<4!t[$!%SE$7!&JV-cO!$CA+?!#8h'!wY'Q?K!$Y_-!tw%!#@K%?O2S?L!$p[9!tA%!zP$!$s67!xb,!zW+J!s<1!#8}%!t4$M!#8}+!$Y_<?!$sD7!sy/?!'oO$?;Q?!#6@32O3S?N!v>/!z0%!v>0!#F:&!zK+Q?O!$Y_-!v>/2!xr$PfM!#43;!$Y_$?P!}h7p!v>5N!s<1!#4A%!t4$Q!#4A+!$Y_<?Q!}v7!sy/?!%<5$?<Q?!#6p3UO3S?R!v>0r!v>4!'I^&!}=+Q?S!$Y_-!v>0UO2S?TfN!v><!$Y_$?!'uu7r!v>5R!s<1!v>&!t4$U!v>,!$Y_<?!$r67!sy/?<!v>%=Q?G!#7e2OO3S?V!v>0t!v>4!#TA&!#4/'Q?W!$Y_-!v>/3OO2S?X!$rg9!tA%!v>$X!v>7t!v>5V!s<1!#8N%!t4$Y!#8N+!$Y_<?Y!v>7!sy/?=!v>%>Q?F!yV3]O3S?Z!v>0v!v>4[!v>'!#6y&Q?[!$Y_-!yV0]O2S?\!$s?9!tA%!v>$!#ah7v!v>5Z!s<1!yV&!t4$!#aq+!$Y_=?!#al7!sy/?>!v>%@Q?E!#7F2LO3S?!'OM/!#9P4cO!$Y_0?!'O]&??Q?!'OV&??!#7H'LO2S?`!$sv9!tC%!v@$!$qS6??!v9-^!s5&!#7:%!s~$a!#7:+!$Y_<?!$qS6!sr%?!#S=$?BQ?D!|[3_O3S?b!v'/!#;t-!u}%!u{+c!u{'AQ?c!u{'A!|U+_O2S?d!$tP9!t;%!u{$d!u{7A!u{-b!s5&!|G&!s~$e!|G,!$Y_<?e!u{7!sr$?B!#[=3pO3S?f!ur/!#>:'cO1!|</g!uo'CQ?g!uo'C!xl+pO2S?h!%E`9!t8%!uo$!#`^6?C!uo-f!s5&!xl&!s~$!#`^+!$Y_=?!#`^6!sr%?D!'Ds8b!#A'$!t=$!y&1`O3S?j!v6/!'1B'c!$:Z?94!$X{E!&`=%?k!$@,,!$0|/1!sh&1GQ?k!$S~8?k!$X{>?k!$Cn/?l!$X{1!s7$!$T=C?mO!$X{/:!&n#0?n!$Wp%!s>1!$Jc0:=!$X{$!sJ1O3S?o!s=$!'@p0?p!$Xn+:a!sA1!$N:1:aO2S?r!w>;!$We1:j!ve9:jO2S?s!vh7Q3:Q:k!';J2!s8$!vXEtO!$Wo':f!u>1u!$LS<!'AzD!'@,+!sH<K!$KW\?v!$AW-!vr/!vj0sO4S?wO!$A[0:sf1f=!$TTB:fO2S?x!$TT0!wK%y!$Se3:j!&S@%!&FW/Q?sO3S?z!x72sO2S?{!$TT6:yO2S?|!sp$!&:+0?}!yUG!y%1;5!y%3!s8$!'AM5?~O!$S\5;9O2S@0!xs_!&oj@HQ45!&nv5!srXI!'94hS@1Q:2!yoA!w+2A!w+4AO3O4S@2!z62;@!z64!$V^'!&/f1@3!#:W%=u!$H?-!$Fi70!$G@f2bO1f|!#:O'!#8k?!sX,!#WK/@4!$Qz>@4!$Qz1@4!'F'=!t&$VQ@4!$Qz$@5!'F'3bO1Q@5!$QzF@6O!$IM,94!#;g+bO2S@7!sB,!#A92!$Qz'T!$Qz:!sd/?j!s5&!#A@%`O2S@8!#A@+!$Qz<@!+$N6!tg0!#XC&3`O3!t4'!#>F/5lO3S@!wd$!#>F'b!#>FG1G!$Lp+!#<5/?nQ?oQ!#;-'?qQ!#:b'!sZ0!#97&?uQ!#7<0!sL0!#7'K?xQ?yQ?zQ!#5y'?|Q!#5U'!sz0!#4d&@0Q!}m1!sL/!}=M!}',|!}'~!}'=!u+0!zs01G!x<,!zs$:!zs<!$QB+T!$QB:!sd/@9!s5&!zs%5lO2S@;!zs+!$QB=@!%_b5!t%0!zs+5lO3!s@%!w;&!$Ot&@!s40B!'Dp$Q4Cw2'!vn$Q!vnLODi2R4Cw1!s_%R!s_MBOIQ4FfH!#~W$?O6OBO=OB!s:&?O2f@O6OBi2S3LA!&Te$Si2T3LT!sn%Ti2U3LA!$LQ$U!s+$!$S]$Li2V3LS!s?%Vi2W3LS!$M#$Wi2X3LS!#:$$Xi2Y3LS!v7%Yi2Z3LSP!s3$Zi2[3LG!s3%[i2\3LT!s3%\i2]3LA!,y~$]i2^3LA!t%%^i2_3LA!t%%_i2`3LA!t%%`i2a3LT!$TU$ai2b3LT!sg%bi2c3LA!s@%ci2d3LT!sZ%di2e3LS!sM%ei2f3LS!ul%fi2g3LT!uS%gi2h3LS!v;%hi2i1R!s1$i!s+$Oi2j2Hw!s2$ji2k2MT!s2$ki2l3HEr!s3$li2m3HB!s3%mi2n3HW!s3%ni2o2XN!xE$oi2p3XB!}R%p!',y$!'EV/!s/&!}C%i2q3XB!'KS$q!sSEr3XA!t$%r!sSEs3XA!t$%s!sS+1!sS;t3XS!t$%t!sS'1!sS<u3XS!t$%u!sS?212@!-7T=]p+01\!-7T$[p+01!'@U$1YO3ei2v2TL!t1$vi2w2C!s2%wi2x3HTr!s3$xi2y3HC!s3%yi2z3NX!td%zi2{3NX!t~%{i2|5DROPR!s5$|i2}4LOW!s4%}i2~2WK!s2$~O4i305HbasepB0130i314Hext!s4$1i324Hsl!tX$32i334HslD!s4$3i345Hn!sQ'4i355Hwork!s5$5i365Hlens!s5$6i372Wp!s2$7i382Wf!s2$8O4!tV$h!s+$g!s+$!s@$2!t]$2d!s+$c!s+$!,+z$a!sX&`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!sR&Y!s+$X!s+$W!s+$V!s+$!w#%M!s+$U!s+$T!s+$Si392HPpB0139O4i3:5Hret!yB$3:i3;4Hre!um%;i3<5Hprom!s5$<i3=5Hspal!s5$=i3>4Hsp!s`%>i3?5Hz!sR'?i3@3Hs!v3%@i3A6Hpcei!s`%Ai3B3Hp!x=$3Bi3C4H!s{'Ci3D3Hp!v,$3Di3E5Hro!sz&Ei3F3Hnx!s3$Fi3G6Hbits!tN%Gi3H5!s6$!s5$Hi3I4Hty!x=%Ii3J4HtyC!s4$Ji3K7!x,$15!s7$Ki3L7Hcode!ss&Li3M6!s7%!s6$Mi3N5Hof!sE&Ni3O4Hof!sC%Oi3P3Hw!xb%Pi3Q3Hc!s3%Qi3R3Hl!s3%RfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!/>:$f4f3f2!}>$Ii3S4C_lfi3T4C_cfi3U4C_wfi3V5C_ofsi3W6!s/$2i3X7C_!u&$i3Y8!s1&2i3Z8C_!uc%i3[5C_tyCi3\!s/$Di3]6C_bitsi3^7!s0%2i3_4C_nxi3`6C_roomi3a4C_pbi3b5C_pali3c4C_p0i3d7C_!xH$i3e4C_spi3f6C_zromi3g5C_sp2i3h6C_s!s^$i6C_p!sC$j5C_reti3k6!s/$2n>0!s#0!#4/&I113S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13ki3l2C'pB213li3m1K!wc$!,4i$!'=Q$O!s+$ji3n4Hsy!z9%ni3o2H!|U$3oi3p2H!|g$3pi3q2HS!s2$qi3r2H!yy%ri3s2H!~W$3si3t1!}2$3ti3u2M!zR%ui3v1!sl%vi3w1!{f%wi3x2R!{e%xi3y2s!}A%yo").
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma entry_write : forall M base n f i op hbits val a0 a1 a2,
  mem_arr 4 R_segs M base i f ->
  mem_arr 4 R_segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  mem_u8 R_segs M a0 op -> mem_u8 R_segs M a1 hbits -> mem_u16 R_segs M a2 val ->
  a0 = base + 4 * i -> a1 = a0 + 1 -> a2 = a0 + 2 ->
  0 <= i < n -> base + 4 * n <= two64 -> 0 <= base ->
  0 <= op < 256 -> 0 <= hbits < 256 -> 0 <= val < 65536 ->
  mem_arr 4 R_segs M base n (zfupd f i (code_pack op hbits val)).
Proof using.
  intros M base n f i op hbits val a0 a1 a2 H1 H2 Ho Hb Hv -> -> -> Hi Hn Hb0 Ro Rb Rv.
  eapply mem_arr4_fill; [exact H1 | | exact H2 | lia | lia].
  apply mem_arr4_pack; try assumption; rewrite ?two64_eq in *; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fill_loop_s : forall trips f t n st Rb l M MD T,
  f = 2 ^ tr_hb st * Z.of_nat trips -> (1 <= trips)%nat -> Z.of_nat trips <= n ->
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l ->
  zget_l Rb l kS6 = f -> zget_l Rb l kS11 = - 2 ^ tr_hb st -> zget_l Rb l kRA = tr_hd st - 2 ^ tr_hb st ->
  zget_l Rb l kS10 = tr_op X st -> zget_l Rb l kS8 = tr_hb st -> zget_l Rb l kS9 = tr_val X st ->
  0 <= tr_hb st <= 15 -> 0 <= t_next st -> 0 <= tr_hd st -> t_next st + tr_hd st + f - 2 ^ tr_hb st < 1444 ->
  0 <= tr_op X st < 256 -> 0 <= tr_val X st < 65536 ->
  mem_wr R_segs M p 7176 -> mem_arr 4 R_segs M (p + 1384) 1444 (arr_get t) -> arr_len t = 1444 ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost R_segs M M' (p + 1384) (p + 7160) 0 0 ->
     mem_wr R_segs M' p 7176 ->
     mem_arr 4 R_segs M' (p + 1384) 1444 (arr_get (snd (loopZ n (fill_body (tr_here X st) (2 ^ tr_hb st) (tr_hd st) (t_next st)) (f, t)))) ->
     realizes R_segs (zcfg R_segs 97060 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs 97020 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#1Nip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g03AHS10g04o8Q10g002]S11g0;VgS12Q11O1Q11g08n=S13g01S<S14!s>$g01SiS15g00>=S16g01TIS17Q11O2S18O1S19g01TnS1:g01VQS1;g01WGS1<g00;mS1=Q11f8g055NS1>g02[_S1?g006bS1@g00F1S1Ag007@S1BO1O1S1Cg0;XWS1Df5O!t8$Eg03=SS1Ff9O1O2O3S1Gg04oYS1Hg03;GS1Ig03;fS1JO1f:O2S1Kg02?hS1LQ1Ff;O1f8O2S1MQ1=g01XkS1Ng01YMS1Og01Z0S1PQ1A!s%4!t`&QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1W!vI$ZNf4!s/$[ES1XQ1WO1O3S1Yg0901S1Zf8f7O2S1[g091hS1\f:f9f8O3S1]Q!vF$g01[gS1^f:f9g026NO3f>O3S1_!sF%Q1^f;f:g02>CO3g0;ZIS1`Q1?Q1CQ1Df<!v;$1S1aO3S1b!s[,<f;g01_2O3g00C_S1cg0;ZfS1df=O1!sg,=!sg$2S1eO3S1f!sg,=f<g02<^O3g09:gS1gg09<Yp,2tyg09>Qp,2lfO1p,8lens_ofsp,2nxg08:n!sB$!s@05codesp,4bitsO4S1hg07;M!sO;O3S1iO6S1jf>O2S1kO3S1l!tl,>f=g029VS1mO3Q1Df?!wA%n!sI,?f>g02;:!u7$@CS1oQ1jf@O2S1pO3S1qg03G9S1rQ1Lg00?=S1sQ1DfAO1O2Q1L!s2&Q!zq%VS1tQ!s%&!y8&uO1S1vO1S1w!va%x!s\$sg00]5S1yfB!{1%z!s=%Q1dfC!s8%{g03GTS1|Q1cg000MS1}Q1}Q1yfDO1Q1dfDO1O2fGO2!wp,!s9$O2Q1@!zh't!s/1t!s/'!tn&~O1S20O1S21O!s$0S22O2S23Q!ur$!ti$gQ1jfEO2S24O2Q1|Q24!t7-U!s\%5O1S26!ub$27!sc-!vw$FO2S28!sc&8!sc-!s%425!t]39O1S2:O1S2;!t+%<g02@DS2=g02AjS2>fDp,1p!s|1t!t,7uO1S2?O1S2@!t41!t8%AO4S2Bg02GgS2C!sv$QO1S2DQ2>fEQ1}!t5;!v{+!vt$EO1S2F!t'3GO2S2HQ22g000jS2IQ11fJO2O6S2J!~N'6cUS2KQ11fKO2Q22O3S2LQ!#6}%Q1:Q1Zf1g02C\S2MQ18O1S2NO2S2OQ1\fMf2Q2NO3S2P!{P,3Q2NQ!{o'NO1O3g02DZS2QQ2>fLf3Q2H!uQ;!s%5A!{J-2RO1S2SO1S2TO1S2U!vp5VO2S2W!xv$sO7Q2=Q2>f4!t:$!w4%XQ2CQ!w#%5Q!v=$Q!v8$g01?1S2Y!v4%g=S2Zg0;\XS2[Q16Q11Q2ZO2S2\fRg0;^IS2]g0;`?S2^Q1jfQ!|&/Q!}j%dfQO1Q1y!s6$4g00>]S2_!vD$!#;=$fTfSO4O4O3O2O6g02INS2`Q2>g02K6S2ap,2fxQ2>!|t=A!vF1tQ!|q%b!v-'c!s/'d!s/'e!vK'g02L[S2ff7Q2NO2f6fNO6fMO3pB1000!s+/S2g!s;5i202M'pB1120i212R!s2%1S2hQ!u<$Q!u7;!xQ4!tu'!s$1S2iQ2ffJfIO2fHfGO6fFO3S2j!tZ5!s+~!s+:i221T!ug$2i232MD!s2$3i241M!s1$4i251l!s1$5i262Rb!s2$6i272st!s2$7i281n!s1$8i291!s<%9i2:1f!s1$:S2ki2;5tripspB012;!yU-!s1$3!}c,9!}f$;Q1<!}C%f8Q1>Q1EQ1FQ1J!#@F%2lQ1HQ1I!s8$Q1JO2S2mQ1L!sK'f8O2S2nQ1YQ1[Q1]Q1_Q1bQ1fQ1lQ1nQ1qQ1xQ1zQ1{Q23Q27Q2<Q2BQ2JQ2LQ2hg05:dS2oQ2jg05;CS2p!t+/L!#:k%sfLO2S2qg03>3S2r!uB$1!sA$1f0i2<1x!uf$<!s9%!}L$3>XS2sQ1Lf1f0O2S2tO1i2=1y!sP$=!sV%S2u!t;'!sq$!sl'sO1S2vg03@cS2wQ10!t@'1!sU$F!sS0!s1-0g01EDS2x!sP%f0O1O2!t9'yQ1JQ1sQ!sD&sO2S2zO<S2{fLfL!s=%fLO2O<fCO4Q2qQ2pQ!w5&@Q1BO!s['|Q2r!tb'H!t\$Lg05<GS2}!wr,!sX&!t;&!s4%O2S2~!tT'zO<fEO4Q2|Q2p!xr&P!xr$!#4H&M!sX$30!y%,S31O3!sR/30!tb$O3S32Q!w_,=!z1'!v9,!s9+Q11Q2s!sk&1f0O3S33O1!w]034fPfP!v1&PO2Q31!t<&2vO2g03?6S35!w[-!s%+>!wa;!s1->!tT'x!y@%?\S36!s:%g03@?S37Q1>!yN%O4O2i2>1m!sc$>!s+$8S38Q30!t]$!v}$30O2!y^+2vQ2{OBO<fGO4Q32p-0Q2Mg02OmS39O1Q15Q39O1g02^HS3:!#L&%2Q7S3;!s3+US3<g02R9S3=!s;'RdS3>g02SCS3?Q3?g02ScS3@g02TCS3AQ!sQ&Q3>Q!sG$Q!sB%gS3B!uR$2URS3C!y#13Dg02V5S3EQ!sA&sO2S3FO4g02W?S3GO7Q1XQ3?O1g03LES3H!t77f2O6O8g02XB!sE,@O2S3Ig02Xdf0f2Q2xg00;MS3Jg02YVS3KO2Q1=Q!s6$Z6f0f2O2Q3KO3dg02Zb!t^%f1O3O4S3Li2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__p!yq%B!wN$|f1!#7>'12Bf0g05C1S3Mf2O2i2C7__arith!sg$Ci2D3Hf0!s3$Di2E4Htr!s4%Ei2F3Hn!s3%FO2i2G1K!t6$Gi2H2TL!s2$Hi2I4Htbl!s4$Ii2J2Wp!s2$Ji2K4Rva!s@%Ki2L3Ro!sA%Li2M4Hfit!s4$Mi2N3Hhd!s3$Ni2O4Hnx!{0%Oi2P3Hhb!s3$Pi2Q3LS9!s3$Qi2R3LS8!s3$Ri2S4LS1!s[%Si2T3LRA!s3$Ti2U4LS1!v@%Ui2V3LS6!s3$Vi2W2HS!s2$Wi2X2HC!s2$Xi2Y2Hh!s2$Yi2Z2Hn!s2$Zi2[3Htr!s3$[i2\2Hf!s2$\!s+$!#5[$3!s+$4!s+$5!s+$!t;%7!s+$!t}%!u8%:Q10Q2k!xn$!#:^UIf:O1!#:b$!#:_/If;!#M8'!sM$<O1!#:d$!#:a[p,1Cg05CNS3Np,2ty!#PN<2nx!#PS%p,2cfp,2wfp,1pp,2pbp,2spp,3ret!#KG52RO1S3OO1S3P!#@~%3QO1S3Rp,2zcO>Q!tLm!sz&!#Bu4!#B@$LfKO2fJfIO6fHO3f!#9~$!#Mg%f0O2S3SQ1|!|i$E@S3T!#O`$!sG&!tn$f!wb$Q1|!s4+Q!#MT$!#Ad&]1i!}W$]!t&&!sx,FgS3U!sx3c!sx0!s4%!#O+>!s%;2:!#E06!s$'S3VO1S3WO1S3XO1S3Y!u%,!t|:HO!ty3w!ty0w!us5!sp'!sV%!x6+!zs&}!#Vn62Q3T!#A`&!s;-1L!s3'!v&7t!#PL$3ZO1S3[!u^-2!u<1!sw,O2S3\!s|$2lf!tY1f!#Zh$3]Q1w!x4,^1s!uD$^Q1=g05J6S3^!#Yz%5L!}Q$r!ts3tQ!t_%_!tW%r!~:%!zv&!sH$uO1S3`O3Q11Q!t]$Q3]Q3`!v]0^!vm,Q1=Q!tD,MnO3!tA3TO1S3a!sV,!#BL'!#[7&!vh%!tP&w!w/,2nx!w\,2nxg05Oj!t8$!u3$3UO2g03LiS3!#]r%!|x$!#R'%g05Qg!#4N$!sA6SQO2O3O2!#T#&5U<S3c!#Rc'SO1S3dO2Q1sO3Q1|!t]$1p!t\,!sk$U\O2S3e!#3#$!tw,zcQ3RO2!~P$!s='g05WG!t%$UO1S3fO2S3g!s_,!sR$!|_T3X!|Z=O!|^$hO1S3i!u]'Q3c!t7%!uQ,3b!xO$eg05Y!#7^%3g!ua%!v;,0W9!#4h$g02D<S3j!tN$B!{3%!s@%O!#[v+!s7&!}7%!#6l9!s%G3h!uTA!s$%S3kO2O2g05Z\S3lg05\FS3mg05]nS3ng09B6S3of}f|O2S3pO1Q3mQ3!#aA,}f|g057OS3qO3Q1hO3!sJ;3jS3rO3Q1i!sJ<1ffS3sO3g007eS3t!zl'!sV;7B6S3uO3g09Cm!#9V%1pO2S3v!sZ=CZS3w!sZ$E\!sZ0x!sZ<20>S3yO3!#En'!sO<1bS3zO3Q3j!sOB3FS3{O3Q1c!#L?&hO2!#Fv-|!sb%!s_44jS3}O3!|;%spQ!yf&!s%%tQ1RO1S3~!xQ+2S40O3O1O2!s$3!#</:!xZ$f{fzO6fyO3ftQ3p!tS,~f}Q!xY+!s=+p+01@f~Q!xO+!s@0A!sE$Q3!|A$!xC,!sJ0B!sO$Q3uO3Q3v!sC2C!sH$Q3wO3Q3x!sC2D!sH$Q!wf1!sH0E!sM$Q!w_1!sH0F!sM$Q!wX$3|!sC2G!sH$Q!w<$40O3Q3l!xB2p+01H!sQ$g01]NS41!wg13Q!wP%2O3S4!y%5!se0`VS44O3p,3vgpO!sSBb:S45!sS%t!sSDhJS46!tg$!#c86!#eJ,2Q1>Q1C!#=u/O2S47!t0CkRS48!uq&!#d?2AQ2EO1S49!zY/:!sxCm6S4;O3p,2pb!{w3!sO0nZS4<!tI:!#b0&3OO1S4=!#5Y/2S4>!|-3!|$:!t>,O2p!yK+O6p+01DO3f9Q4!yO1I!sX$Q!x=/!sF0J!sK$Q!x0/!sF0K!sK$Q!w{$47!sC2L!sH$Q!w6$4:!sC2M!sH$Q!vY-!sE0N!sJ$Q!vO$4>!{8;O!sQ$g09GKS4?O3g004oS4@p+01PO1O3S4A!x+8!s_'7>nS4B!s_$K]S4C!s_+!s\@55kS4D!s\$`]S4E!s\I9HoS4F!s\$dDS4G!s\I1eBS4H!s\$UES4I!s\Jc^S4J!|X%2HQ1>Q2DQ1y!sc'2O2!sgCinS4KO3!#8I$g00^iS4L!sf,!{O6!sa'282S4MO3g09JSS4Ng00bQS4O!sc'1!#8;4!{5>!s|%!{5%!yJ%!{5%KO3p+01EQ4A!tT0P!s[$Q4BO3Q!x>%Q!#6J3Q!sO$Q4DO3Q!x+%R!sJ4R!sO$Q4FO3Q!wr%S!sJ4S!sO$Q4HO3Q!w`%T!sJ4T!sO$Q!wS:U!wS'!sZ0U!s_$Q!wF,Q!wA%V!wA%!sR0V!sW$Q4MO3Q4NQ!w,%W!w,%g0;b3Q!#9u$XO1p+01FO!#Mc'!#d@&!#c3%!sK&O2S4P!#DW$4PQ1@Q29O1S4Q!wm$!sR/Y!#7,$1g02N@Q2>!tF$Q2HQ!#rn&Q11Q2MQ!#`@1PYS4RQ11f!t8$SQ!#`@%Q3<!#^R6Q!#_z8Q3BQ11Q3Fg03FRS4Tg02V\S4U!v6$BO2S4VO4Q3GO7S4W!#_c&!ssCQ3Eg02W_S4XQ11Q4V!#`^%2GO2O3S4Y!sy+ZO8Q3IQ3L!#_-$!#^z$!#^q&_4__x!#[W$_S4[!ta$|!#U0%!#Gh$Q1}f!s}%S4\!#N6/_S4]f0p,1pfTO2!#_&$g02[AS4^!so$!wG$3fO2S4!#u1$LQ2Wf0O2i2`1z!tC$`!s>$!#eb%0ES4`Q39g05>8S4ag05>dS4b!#M'$?MS4c!sR$I!s%'JO1O1S4dO1S4eO2S4fQ!sT$Q!sO%4dO2S4g!s:0!s]'2S4h!s9'JO2S4iO3S4jO3S4kO3g05A@S4lO2!y+'O3S4m!y1,5AlS4n!s}$!s+$!#fW%f3Q!s</!yS%3O2S4of3!sK'O4!s2/O4f1!s[1!sa-2O2S4p!sU/S4q!sp=S4r!zb`!zR%3[O2S4sQ!#gJ'3iO2!ye+t!z`,!t0WX!t6-~O2S4u!t3'RO2O3Q3EQ4s!t;+v!t;g!|%+A!|%%w!t3$u!t3+x!}&I!st3V!st%y!}@%\<!u;$!#jr$CO2S4zQ1VO3S4{!t7&O8O8!}A=!}9%i2a4__x!#dn$ai2b4__x!#dv$!#j<$!s%%Lf2!w[$S4|!#U$$f2!v^$!z%%}!s:+2AO2S4~!s=$5!#X;$}f3!u1$Q4_!~'-!s+/12_!s+$a!s+$bf0!#ad%2zc!~J$PfRfSO6!~N%Q3kg02\_S51O6!#6@2!zY'!zR,!#5&CQ3F!vM&!vG;!#4D&sO2!#kr%CQ!#3v$!#3k$3!#i<$`!t[g!x&+!t[B4_!t[-3kQ51O6O:g02^fQ1:Q2Q!#9i%Xf0!#9k-O!#j$$4!s:05g02`!sW+!sA06g02b<S52!s{0Y!s{3i2c1X!t$$c!#;n$2!v?&1>f!#tg$Ip+01a!#Kc&!yg$3f0!#zZ%:g0;cgf2!sJ$p-0Q!#;a4Q!#;RCg03EnS53!#;nUD!w@$!#;Y&Q!#t-93O6!#tX+!x:H!#<S'54!}=C!s+$B!ur&!#?h/f0O2f!#mj&sf1O2S55!|I4Bf0!vr$Q4QO2f3f4O3!y3%!#D6$_!#AV$6!~#$!s7$O2g0;eZQ1!wx$`!}g%6!~P-1Q!#9t+Q!#9o62Q4o!#9A,!s='4!#9?%4O2S57O4O4S58!#8re1!#_Z%2S59!v|2:!#7Z^g03<ES5;Q!#6o+!#9$,2RO2S5<!tR'uO2S5=O3Q4VO3Q59O3Q4T!#7E&2O2S5>!td+?!#9@_!yY%5=!su+@!sug<!su+A!su+!|AX!su%!vS%V!v#$S5B!t'+C!sdA5B!vT,3Y!#>$'!#:O&!|:Ha!#:A$i2d4__x!#xA$dQ!z}/2tQ1|Q1c!#X}$!{z$2S5Df1O2f2!$>]$2S5E!|f&5O2S5FQ5F!$BZ,cf4!s>%GO2Q1|Q5GQ!#qJ1!#:jC!s+$df0Q1dp+01^O1!#LI%^O1f4p+01af1p!#Vi&Jp+01KO8!}q&!#hP,WS5HQ56O1Q56O3g0;gS!#73%[!$>6-!~&$O2S5IQ!$Ft&!tE+!tO'O2!~S&af4O!uz$!tE$E!v[04`Q39Q4a!#FH24eO1S5KO2S5LQ4kO3Q!#F10!#38757f2!#D~,5Mf1Q4oO4!~tgQO2S5N!~o$!s7%t!#3,'O!zN+P!|J`!~z6!{Y'QQ5OO3Q5N!~g%!~\-R!}eg9!su+S!suC54!~/f!uT%5Q!ui&5O!uP$S5TO3S5U!#;f'!vK@U!v#0!~2W!~&%S5VQ!zP/1Lf3f!zm$W!~60!#Ky$5Xf3O2f4!~6+Y!~6&3O2S5ZQ5Z!~6-!s^$!~9&[Q1cf6f7O2S5\O2S5]!~J&]!so$!~JUS5^f0f5p+01b!}'&_!~T+_O1!#<n$!~H%p+01L!~M+8Q1r!$IF'!~9+5JQ5IO6!s?2!#Xz/}Q5J!#n8,5_!#W4$cQ22Q5_!#BO$!~}+a!~x'!~~-_!~~+_!~~-bf5!~~%`!t'/af0O2O3i2e1j!wp$eO6!#Y+$!tp/\!u1$`!tE-O2!u;2\!u;05a!u'/a!u'2b!u'6`!u'+`!u'-cf6O!$Tx&!u$$!t}%!tx'!#_1=_p+01^!#_1$]!to$!#_1$[O3f0!u00^!$OZ$!tY,a!tY+a!tY-df7!#`L$!u<'c!uz4_!x73!s|/b!s|+b!s|-ef8!uW1S5b!vY/b!vY2e!vY6c!t$+c!t$-ff9!vYA!vE$b!u]%2!$5@'!#I`%^!su$!sH$Q3PO3!s;$=Q11f0!#_`+!$Nm$!sy%`f<g02ccS5c!t%&!sd%O2Q3PO2S5dg02eHS5e!t$2O6!#`q%5d!t$,!$Ox$3!t\0!uX%Q2S!t\1!#aj-fO1!uZ+`f>Q!tZ+!v<&2Q2SO2S5fQ!tU%!sy-!tU,f!sy0e!sy%!tX0!sb%Q3Z!tX2!#cx3gO!#cx%!t`&@!t`,!sj%O2Q3ZO2S5g!t`&!t%-!t`,g!t%6f!t%'!th0!t%%Q2E!wx2Ip+01h!ws-B!tX,!sZ%O2Q2EO2S5h!tX&!sq-!tX,h!sq&g!wd4g!sZ$Q1tQ1vO1S5i!tP2Gp+01i!tP-D!tP,!sb%O2Q5iO2S5j!tP&!sy&5i!tP/j!sq&h!tP4h!sZ$Q3~!tH2Ep+01j!tH-F!tH,!sZ%O2!#\:$5k!tH&!sq-!tH,k!sq&i!tH4i!sZ$Q1u!tH2Cp+01k!tH-H!tH,!sZ%O2!#KL%l!tH&!sq-!tH,l!sq&j!tH4j!sZ$Q1T!tH2@p+01l!tH-J!tH,!sZ%O2Q1TO2S5m!tH&!sq-!tH,m!sq&k!tH4k!sZ$Q1!}D24>!tA'S5nfL!tD,!sV%O2Q1!}8$o!tD&!sm-!tD,o!#u\$!t=/l!sS$Q1v!t=0!#vK%!t?'pfN!t?,!sX%O2Q1vO2S5q!t?&!so-!t?,q!#w<&!tA/m!sU$Q2?!uX2:!t?,rfP!t?,!sV%O2Q2?O2S5s!t?&!sm-!t?,s!#xr$!t=/n!sS$Q3O!t=27!t=,tfR!t=,!sV%O2Q3OO2S5u!t=&!sm-!t=,u!#zN$!t=/o!sS$Q1!|<1!#{>&!t@'vfT!t@,!sY%O2Q1!|;$w!t@&!sp-!t@,w!#|0'!tC-20!sV$Q1Q!tC4g!tC-xfV!tC+!sY&O2!#J:%y!tC%!sp/!tC,y!#}m'!tC/1!sV$!#Ji'!v|1!#7B'S5zfX!tE,!s[%O2!#KH-{!tJ&!sw3!tO,{!sw$!tL02!sX$Q2!tG30!tG,|fZ!tG,!sV%O2Q2!tB$}!tB&!sm-!t=,}!$-~$!t=/3!sS$Q2F!t=13|!t=,~f\!t=,!sV%O!sX$2S60!t=&!sm-!t=+6!sm%!t=04!sS$Q49!t=2!$1L&!tB&61f^!tB,!s[%O2Q49O2S62!tB&!sr-!tB,2!$2@,!tG/5!sX$Q3_!#<q1@!tG23f`!tG,!s[%O2Q3_O2S64!tG&!sr-!tG,4!$4',!tG/6!sX$Q1R!uh2x!tB,5fb!tB,!sV%O2Q1RO2S66!tB&!sm-!tB,6!$5d$!t=/7!sS$Q1tQ2?O1S67!tE2v!tE,8fd!tE,!s^%O2Q67O2S69!tE&!su&67!tE/9!$7H$!tE/8!sS$Q20!t=2!$8<+!tD':ff!tD,!s]%O2Q20O2S6;!tD&!st-!tD,;!$92/!tK/9!sZ$Q2!w%21i!tD,<fh!tD,!sV%O2!#`m$6=!tD&!sm-!tD,=!$:m$!t=/:!sS$Q3[!t=2h!t=,>fj!t=,!sV%O2!#u>$6?!t=&!sm-!t=,?!$<F$!t=/;!sS$Q1AQ2SO1S6@!tE2oQ1jp+02=!#Df+p+01k!tO,!sh%O2Q6@O2S6A!tO&!t#&6@!tO/A!sw,<!#D\22<!s]$Q4=!tQ2Dp+02>!xT,!#9I$!tN+!s]%O2Q4=O2S6B!tN&!st-!tN,B!st&=!xT4=!sZ$Q2!#@I11g!t}&?!uv1o!tN,!s`%O2Q2TO2S6C!tN&!sw-!tN,C!sw,>!uv4>!s]$!#hZ'!tV1c!#Mj$2@O1fV!tZ021!tZ,!si%O2!#iG,6D!t_&!t,3!td,D!t,,?O1fU!th4?!sf$Q2!y33`fW!w]023!tY,!sZ%O2Q2!y,$E!tT&!sq-!tO,EQ1`fV!wZ4@!sW$Q2b!#=60+02E!tC/5!tC,!sX%O2Q2bO2S6F!tC&!so-!tC,Fp+02DO3g0:ZX!#T`,fNQ2N!ty,p+02=g02h[S6GQ1P!$S:$6HQ1@!$w<+1!$|s1!s82!$>j-!$wl$!$|~3!s$;S6Ig02i>S6Jg02iZS6KQ6HQ6IO2dO3g02j=S6LQ!ti&~O1S6MQ1@Q67O1S6NQ6JQ6KQ6MQ6N!sX$S6OQ6GQ!sK%2!t/$P!sK-P!sK&Q!sK-!uf$R!sK-R!tJ&;i=g0;k1g0;l!#5:$!x,%!wh$Q11!$zz5}Q2iQ2DO2S6SQ2ffOQ4`Q18Q2_Q17!xS$A!#Np$6Tg07ZkS6UQ6HQ1}f0Q5cfO!yd$!s$$4Q2NO3O2!xe-6!ww$!y1'!ya'`fXO1!t\8!tQ:6TQ!tD'p+02Ff0!t?Ig067mS6V!$}`5!$E~-dO1S6WO1S6XO1S6Y!xX,ZfN!tK3E!u6&O2O2S6[!#YC$2EfXO2S6\!zg77[RS6]!u>$[Q6\g07[nQ6\!v%$!#v{5!#v=D!#uXD!#t<D!#sgD!#s:b!#rN$jQ3!vx$^O2Q3EQ!#s<'!#s9L1@!si&_!#sA_!s+$!#s935EQ!#re-6^Q!#r\,!t@$!#r\[2C!#g-&2CO1fY!zx%V!#NB'op+020!#r\+O4g06:CS6`!{u,ZfN!{r7\!{a&S6a!z+2Q6GQ!#5`2A!s2:t!#5]0!{x/!{c$bO1!s$IS6c!#4:&HQ6cO2dO3Q6LQ!#4b-1BO1!#4_+!#bR'!sP$Qg0;nYg0<0Mg0<2Ap!#4g+!#;N+BO1!|r%!x2$!#4v66Z!#4v%e!#3K72b!#4c-b!#3H%!v|5!~/%FfYO2S6f!w0+g!#51Ep!#6e;!tb?!uZ,!y>$!#e_%4Q!tAC!#5-7tQ!#4n-hfN!t2&6!t/$EO2!t?$!vp'Q6\O2S6iQ!y_5!|4,!$0i2!#x9$p!#w|%S6j!$4`H!#vJ+!#st$9Q5OO3S6kO3S6lg05BJS6m!#tC&!$#R'O!$&X%O!$5?@!~O5!u8,!#?E$!xk$1c!#sH%6n!v%&c!$}|$f!#g?%!$9T4!}p&!wi,O!$0:%g0609S6o!xS,h!}e52bQ6iO4Q6aO3S6pp!}eKA!}e7!s>;TO1!s$KS6q!}b-q!#>v%61e!}d$Q!#@E%2RO1S6rQ3a!sS'rQ3a!sS&<45g0<5ig0<7]p!}b$!u{-!#<Q/tQ!#<A$s!tM'!v?7g014bS6tQ6i!t3$S6uO4Q6pO3S6v!vOg!s546!vOPw!vO-w!uz&9eW!vO,6rQ1@!s{$S6x!vO,6x!vO'9Qg0<;Eg0<=9!vO&!}r:!vG+S6y!}r$g09k_Q3cQ6uQ3kO2!s|$S6z!#lZ%6iO2S6{Q!vG6!#?X$zQ6{g0<>mQ6iQ!#?X/!$'y05L!$+&&gQ4iO3O!$'q%!$+H2fQ4jO!$+52O3!~|8!$K?1!$8,$!$+4_5O!$%_06|!$'qq5=!$7R,5OO!$'n0!$&tM!#BUD!$'>\6l!#A{G6l!#A{0VO1S6}!#A{r1Lf2f1O2S6~!$'//4!$68&f3!$'+%!$'%%!s0,6O2S70!$'0-f4Q1cf5!s@%1O2S7!sT$|Q72Q!u1$!#BlW!#Bb1!#<[,!#Bl>Q!#Bg-y!#8$8{O4Q6vO3S73p!#Bgh!#69-!#B_L74!#4R+74!#B_8RO1S75!#Bb+75!#B]+<@cg0<BWg0<DKp!#B]-!#yN22B!#Li%7!%O~$!#Bf6yQ2DO2!#Bc?!$%8+!#GQ'6fO2S77O2S78!#By62bQ78!s=86tQ77Q3a!s\;7!#B'&3O3S79!#PAA<F?S7:!#PA;tQ6WO1S7;O1S7<!wH,=!y881}Q76Q6{O2S7>O4Q73O!y@J!y-;!tZ1!#:q+@O1!s$KS7?!yE-?!xu'!yB,6@O1S7@!yB-@!sK&GQ1P!$pf$7AQ1s!sH&!s2$!#WN$7BQ7>g0<Gdg0<IXg0<KL!yg/7!%F+$=!#]F%}!yx6C!yx%Q78O2S7C!#Fn'!%Es$7>!#C?$7>!tB$g05i4S7DQ7>O1O6g039US7E!$0?$2?!%XK%!sT$!$_?$p!#yF$!#4p-!#;S%g06ThS7FQ4i!#;7,i!#;g3fQ4gO3S7G!#;l'!#;R-S7H!#;S1!$@O$!$^s,5O2!$^U17I!$@kf~O2S7JQ3EQ5N!#;h&7K!$?@f!$AR'7L!#;$C!$?b,!u&@V!$?%+!s+&Yg05hQS7MQ!#V>'2DO2S7N!#Ix$3Q!sA%7N!#=D&O!#Jk&NQ7JO3S7O!~D'P!#;+&!#;$Wi2f4__x!%C[$fQ!yD21Lf4f3O2S7QQ!$>k%Lf!$|V%!$]W%GO2S7R!{=%!$G^$!#5I'f5Q5\!#^q$S7S!$]zH!#:j$!s+$f!#KX5!|G,p,1p!#:t$!#:o0!%S?&!$n1+!#7o$S7TO!$JV%fXQ7TO3S7UeQ7Ug03<hS7V!$_z$Q7C!$Z6$!$iI&7WO2S7X!$|m&2AO2S7Y!#=p%!sU%!$9g'7ZQ!sA$!%X72!v{$<Q1LQ2uQ7XQ7ZQ!%Rc8}!sU0!s19}!sS&!%Qx%!$WA&37!$C{$!%RY%!sT$!%RT&7[Q7CQ7!v:'7CO2Q7W!#WS'!%XwM2y!%WO4~O<S7\OBQ7YQ7Y!t2'YO2S7]O<Q!%[`+Ip+02H!vt%^p+02D!ve+1F!sB&!vl,!sG&S7_!vnB^!tz1!#<e%!w[,`!sA%S7a!t5,O1S7b!uqV!tt'7b!sa'!sd+I!sd&7ag06UTS7c!sS$!uQ-!%\L&!tR'2O<O<!u]$!s'$!sF%!um&!s?%;O4Q7_!va$!%L{-p+02IO!$^:&!$w7&!vd'I!vd/O2S7d!%\e4Q!%\`6~!t%,Q!vK+IO1!vF,!uc6Q!u^%I!tK-!u^/I!u^/=O4Q7d!%]L'!v>&>f[!y5,!}'&eO2S7fO3!sO5!u\'J!u\1O3S7g!%]_G34!su$!sz%!w9+HO2Q7f!t2&!s[,!u}+!tf&hO1S7iO2Q!%][^38f[f[!%^c%[O2Q7eQ7i!zJXJO1Q7h!weEJ!vT-!we/J!we'OB!wi%?O4Q7gg06V8S7jp+02KO1!#K|&F!s6&O2!up3!#SC0g06[ZS7k!s1%\!#:~,lQ4hO3Q4iO3S7m!$Xr:!#>ca!#RK5!#_i%7n!$W9$7J!#RN1S7o!#=cI!sv$7PQ3DO3S7pQ3EQ4w!#<q'!#<mR!s+$!#<e3!$TS%!$Kb&4\!#<M%2!#<M03Q5G!#<M&q!#5H-rQ!$~h$AO2S7s!$~h0!#<[=^!xM$!#<[%H!#<['H!#<[$p+023!$ss&i2g4cstr!s4$g!s+$D!s+$E!s+$FO4i2h5heq_I!s7$h!#;u&>Q7WO2Q7YO2eO!#N:'!$$#&BO2S7tQ!#N,97=!#N,?7CO4Q!#Lc$g03AgS7up+02@g03CMS7vQ7CO1S7wg03E1S7x!#5W&f0O2S7y!#Ku%!#hJ21!~D5!$a<<!s%%5KO1S7zO1S7{O1S7|O2S7}!sR07{O2S7~!s:1zO2S80!s:&!|L$Q7lQ4f!|?'81!#Cz$!|E$S8!#]I3!sY,!t^'7|O!$N2%!#IP0!sP,gO3Q7mO3S8!t%/4!t%&8!#Ie-85O3O3S86!$cR<!%%m47O2f7!%%[,7!%&MI6!s^25!%&G;87!#33B!#J8D!%&%D!%%6D!%$K-!sH:W!sHC!#44-!sH:!#K]N!#__9!#_v\!#K3'S88!sVA7P!$o1,kO2S8!#cQ&O7S8:!scBpQ3EQ!sX+S8;!#`Q+!#`YZ!#6h$i2i4__x!%i4$ii2j4__x!$~:$jS8!#Dm$!s%47QQ1Lf7!%'n$8=!#4y$f7!%'n$8O2S8>!s:&3Q2A!s:'?!%6}%4O2S8@!#ah/6!{}$8O2f9!#ah%S8!%$O%!sb%BQ8BQ1r!$eq1Q1}f8!#N0$8C!#8a%9!#8a0:Q1cf;f<O2S8D!#8j%8E!#b8$8E!wP$O2S8F!#75%8E!#9,,8G!wp&H!#b[?!#bsO!#9R$!s+$!%g?$jS8I!%-F-!#OHCfxfzf{f|!#cF2!xc%Cg03H0S8JQ7>Q1Fg03IUS8KQ1OQ1PQ1RO1O1S8LQ!#8<+Q7t!v6$!uh$MeQ8Mg06YmS8NQ2>Q!#HY$@Q!$b\<!tr%!#ux'2Q6fO!$bS-8O!w%%P!$bV%8OO2S8QQ1!$bY+2F!sz-!s}'D!s}+DO!$bY'2GfZO2S8RO2S8S!t4/T!$bb-S8UQ7C!u[/!#<@'C!t\%VfP!%%z&!#:k9!#9E'!#8K-!sA;!#9i+!#:u&!#:j'80!#pd%!#9C'W!#pM-!s$'S8X!#9='!#7h~!#7h~!#7h~!#7h@8:!s@<;!#8Dt!#]K&!#]'2!#G2%nQ7OO3S8Y!#G:$8Z!xN%[!#qqG8[Q4TQ!#8k/\!tyX!t[%8[!ts,!#^o%>Q!t`%!%?x$!#9K,]g03KaS8^!t;U!#:?%!uY,!%5089O6S8_O7!s$+!#:bg!#:Z$!#:R$!s+$B!~9<7QQ8=Q8>Q8?Q8@Q8AQ!#9Q'8F!s+$H!#9]2!#9P&!#9i+9f:O2Q8DO2S8!$uH-8a!#3b$b!#9U%b!#9U'c!sx'}Q8b!su'!#5d$!sZ$O2!#9`%d!%m?%8GQ8bO2f?!sD%O2!#9x~!s+$!%7~$!u[&!#89'8T!#<=-!u$%T!u$&1!#l06!&LN'!#rD0DO1Q8R!s_%S8e!%qk%!#;7$Zp+02G!sO-!sp+p,1pfWfyf{f|f}!#;2+p+021O@!#;7&6\lS8f!#c/%8KQ8LQ8VO2O1Q8P!u>'QO2O4eO:!$vS'Q!#L{%Q7wQ8VO3Q8PQ8QQ8UO6Q!#;A-AQ2HQ8S!#:J,O2S8gQ8e!#9U7D!uX%hfR!#9U]WQ!#Jy$!#3>$i!#8f~!#8f~!#8f~!#8f~!#8f84Z!#6nAY!#7_3j!#7_]!#9T-8Y!xx%k!#7W1lQ!#7R98_!#9[Ak!#L'/!#77~!#77q8C!#6[%C!#6['m!#6[,!#7R&8`!sB%n!#6V%oQ3bf?Q1LQ8nQ8E!#6T+!#6V~!#6V4!#6-4E!#6-8EO1!#Fo%Hf[!tx'S8p!#9d+Q2H!#6D/[!sS$!se/!t-'p,1pfXfzf|f}f~!#6?+p+022!#6D&Q8fQ8e!#6?,hO2O1!#8W,S!#6?9AQ7vQ8eO1Q8hO3!#6'%8gO6g03J5S8q!#|~%BQ8p!#607!wS$S8r!#sT%p+01m!&W%&!t2&B!t2$pO1Q8rO3!#s}&4!uj%C!vw9F!vw9F!vw+If\!vw,s!ti8F!sC%tfZ!z~6!#Io'81!$;6-!$#':7~Q!#~u:8u!#fiO!#82E!#6|~!#6|6!#459!#5TWY!#4I/!#EMF4y!#4v'!#EO:7O6S8v!#56-!#50]!#4|67Q!#X+%1O2S8w!#X++5Df5O2f6!#W~'x!$V5%3b!#4f'f5!#Wk%y!{2&8y!#Wt%6!{&0f7Q1cf8!#X2$!zZ%z!#y$'8z!#Ea-{!s}&VO2S8|O2O2f:!#5BE!#50BBf0!#Yz2!}-2G!}-9G!}-+Jf]!u5,}!u5,}!#52,1s!u$$]!sV$!sh/!t1'p,1pfZp!&+`%!$za$3p+024O;!#5#$O5Q!%\;02D!%]89!#3j$CQ7vQ8sO1Q8t!#jP$<M@S8~!sc'!to$!~w'GO2S9!~p=!#gz15L!#h?'4fQ!#g~,!~b-91!~`~!~`8!~>P!|Eb!|<68w!#`n%4O2S92Q92!#`h24!{{$!{o&5!{o16Q1cf7f8O2S93!yc&94!$CjT!{A%!#rICf[p!&3?%!%#1$5O9!#;}%!uO2!xw8!$8N/!s/%gQ7mO!xw95!#IeM!#IC~!#IC+!#8{,8;!#DHl!vZ91Lf6!#h#$96!#5t%6!#h#$7O2S97Q1LQ4~!s3%8!#6e,[!#p0$!#6e&99!#3^%9!%&L+2S9:Q3k!y<[!s+$!#Ca%!#f0/!yRB}p+01@!#4Z'3!#4P'6g0<NmS9;!#@x+DQ7vQ8}O1!#?v-90O2O3Q8}Q90O!#4^&EQ7v!#7$8H!#7$8H!#7$'Kf^!#7$&!t71!#56'H!sB$3Q1WQ1NQ8LO!&[r%S9<Q!$F_7tQ!$FO,9=fUQ!$c58!t{4I!t{9I!t{+Lf_O2S9>O2S9?O2S9@O2S9A!$H}79@!$I[:9?!$I[<9?!$fK79>!$s+&!s$&!$zL%!wm%!$HHAt!$HHG!&Wh&!s$GS9B!$HH+9B!$HH43PO1S9C!$HH+9C!$HH'7A!$4C'!$HE+!{|'dO3!|7$!s9-S9Dg0<PSg0<RGg0<T;p+02@!$/P%9DO2Q7EQ2>!&%Y$Q2AQ9D!#~|'3!~13!$FU,!#:zf!$Dwr7p!$Cw_!#;$;!$Cf07!#nl,!$C@W`p+02M!|-&J!#3l'J!#3l%]p!%7a&7!$C@=!|}$S9EO!$C@&_Q9EO3S9FeQ9FQ!$C;'!#Qe:J!}e9J!}e+Mf`O2S9GO2S9HO2S9IO2S9!%[{-9KQ7WO2S9LQ!$C},9K!sI/M!$C}E9LQ9M!$C}_7[Q9KQ9K!{='K!$CL0!$Ba,!$BV6O!}L%Np+02KO!$BV0OO!$BV1KO2S9O!uGBN!$;o7!t6&P!$B;YOO1Q9P!$:oDO!u1-!$:o-OO!$?V,K!s'$!$={+K!$B6&BO4Q9O!$B67PO!$B6:PO!$B609Q!$B6QP!$B6-PO1!$B6FP!tK-!u^/P!u^/DO4Q9Q!$B6/OQ1>fb!xm,Q!w]%RO2S9S!$B6-!sO'!u\'QO!$B629T!$B6MO!sz%!w9+OO2Q9S!t2&!yE6!tf&UO1S9V!$B6dbfb!$B6%bO2Q9RQ9V!zEXQO1Q9U!weEQ!vT-!we/QO!$B61FO4Q9TQ!$B1$RO!$B10RO!$B1;!#Z>5g!#Z369W!#:SN!$@{Pp!#xg$9X!$@{~}Q7r!z7,Q!$@EMe!va$!#8%%O!#9`'O!$@E+:!$@E&!s+$!$@=7!s-$!$@4&9D!$@47!#:1&Q!$@-99!$@-+V!#C?6J!#CV8I!#D4;H!#D4=H!#D48G!#D41O2Q7uf1Q7vQ9KO1S9YQ!$@y&F!$@y$E!$@y@!$>,,!$<X~!$<X~!$<X~!$<X{!#Cl&S9Z!#b3C!#r#19[!sXA!~#%!#qO+9\!#pXvS9]!yh9!#pR=!#pF+!%9R%!$:2%O2S9^!}S&8G!#BY-_!#p@$9`!$:R~S9a!#SH/!#FZE!#SH$Bp!&ez&Dp!%Xm&!#Fs%!$:^%Q8JQ9D!#o/+!#R=-!#G%+!$:N%9beQ9b!#~-'f!$td1!#G-'!t\'!tp,O2Q9!vq$!vX,c!vu%d!$%^%9cO2S9eQ!$:F-M!sz-!s}'K!s}+!$U_%cp+02NfaO2S9fO2S9g!t4/h!$:F/9iQ9K!uZ5!&O+$9jf6!#vw;!$8}~!$8}~!$8}~!$8}K9[!s@<!$6k;!$7,<8]Q!$62V!#3|%!$62'!$5o~!$5o^9^!s+$`Q1rQ!$4x$!$4U'9_!$4U~!$4UL9hO!$4U2!s9%O2Q!#Ri:!}d$!#Ri4KO1Q9f!sb'!}n,k!#}D/a!~B$!sY-!sz+p,1pf^!#ad&!#5B+1E!#5B+p+028!#}P-9K!#5G+9jO2O1Q9d!uR'e!#}P5f1Q9YQ9jO3Q9dQ9eQ9i!$4f,f2Q2HQ9g!#4g,O2S9lQ9k!#3r4!u~$S9m!#3r>i!#3r~!#3r~!#3r~!#3r~!$3@;!$2Rcp!$2R~!$2Rc!#3r/m!s+$!$1q0G!#3p+!$1q~!$1q7!#3J4L!#3J8LO!#_5&Ofb!t{'S9n!#O5,!s0,!$1~1b!s]$!so/!t8'p,1pf_!#A|'!#3['!#S9$!#3[$p+029!#3`/k!#3`,m!$2209g!#3`62Q7vQ9kO1Q9m!$2/$9gQ9lO6Q8<Q!$WR1!#Z0&!t{$M!t{+M!t{&`!#5X'!tv+1G!tv,p+02:!#C~/!v@-S9oeQ9og0<UoS9pQ2>f4!wN<M!wN9M!wN+Pfc!wN,!$m1-9r!#5h4!'UD$9sQ9q!#pa+MO2S9tf5g03V:S9uQ9r!vx-s!#7Z$!t$+f3f0g0<W[S9v!s=-!s-42xQ3Jg03YOS9wg00?[S9x!u7$!sO1O2S9yQ1sO2Q9x!sC5!s$$5O7O8Q!#t<&f4!x6$rO1Q9sO3Q9qQ9tO4Q8q!'fB$!vi;N!vi9N!vi+Qfd!vi'!tl/z!vf5!sq$S9{!#mz%f8!$7},f5!tm$zO1Q9{!$7z-df6!tj<O!tj9O!tj+Rfe!tj7|!tj5!sq$S9}f8!$8%;!#\X4!$+7$!#\X$8uO3S9~!$7^~!$7^~!$7^zp!$7^G!#^x%!$7^,!$7C~!$-,%!$6x48yQ8{O!$40'{!#7<,!$62~!{A7P!{A9P!{A+Sff!{A6:!&zj&}Q:!%1Z,!$6?&f!s`$!sr/!t;'p,1pfcp!&P/%!%}w$!%,i%!$6?;M!$6?;f6!~+$|O1Q9}O3O2Q8~Q2>f7!td$D!tL+!s%1!$5J~!$5Jd9Z!zLa!zC9!$5@-9:!$4_]gp+02T!xI&Q!xI+Q!xI&dp!&UM%!&$J$>!$4_@!$3{~!$3{d9\!#Eql!uv:6Q97Q98Q!$3=+:!|\-!$3:u!x,A!#A_&!&f'+2<!$3=+!#=z+7Q7vQ:0!$1|1!|~'O2O3!}70O!}b$8!$3@+!#464Q!#468Q!#46'Tfg!#464!tO7!sp%3Q9<g06Mg!%fd:7;O1S:!$/M+:2f^!$3CJR!t{9R!t{+UfhO2S:3O2S:4O2S:5O2S:6!#mW7:5!#n5::4!#n5<:4!#n57:3!$3C7Np+02M!%TeE!%Tz:!$3C,!'E41!s$@S:7!$3C+:7!$3C44=O1S:8!$3C+:8!$3C/C!$3>,C!$39':6!'+>$:9g0<YEg0<[9g0<\mp+02I!#xN%:9!$344:9Q4d!$3/~!$3/w!%:I'4zO3S::!$3=~!$3=-CO!$38Xip+02V!{{&S!#3j'S!#8q%!&7@+@!$38=!|r$S:;O!$38&hQ:;O3S:<eQ:<!$38DS!}Z9S!}Z+VfiO2S:=O2S:>O2S:?O2S:@!yp&AQ1FQ4dO1S:BO2S:C!$3;-:!zL%S:D!$36E:CQ:D!$36b:AQ:A!{?'AO2Q:BQ1C!$&0Q4d!sZ$!w1%CO2O<!$3o?X!}x%Ep+02!'iT&!$,s&XO!$3o1TO2S:F!v$BE!$,P7!t6&G!$3oYXO1Q:G!$+PDX!u1-!$+P-!&5/$!$17%T!s'$!$/\+T!$3o&KO4Q:F!$3o7!'FG%!$3o5YO!$3o0:H!$3oQY!$3o-YO1!$3oFY!tK-!u^/Y!u^/MO4Q:H!$3o/XQ1>fk!xm,Z!w]%IO2S:J!$3o-!sO'!u\'ZO!$3o2:K!$3oMX!sz%!w9+XO2Q:J!t2&!yE6!tf&LO1S:M!$3odkfk!$3o%kO2Q:IQ:M!zEXZO1Q:L!weEZ!vT-!we/Z!we'!$3o&OO4Q:K!$3o%[O!$3o0[O!$3o5!$3A}::!#9s%NQ!%M>~Q1}Q7qQ1CO2!s'%!$3DMn!v6$!#85%X!#9l'X!$3D+C!$3DQ:9Q:B!$3D4!&PK&RO2S:OQ!$3J9:2!$3J'_!#CF6!$PA8:?!#D;;>!#D;=>!#D;8=!$3J<:AO1S:PQ7xQ4d!#~Y%!z3$6p+02N!$3Q~!$3Q~!$3Q~!$3Q~!$3QG!#D$'S:Q!sVA::!$3Q2:R!sXBN!$3Q0:S!#qWv!ye9!$3NF!%Fb%CO2S:TO2Q1|Q:T!$3Y&:U!}h'T!sI&V!$3T$:W!#qc~!#S_/!#FsE!#S\$!'/:$p!'bm%!%xC&+02@!#nQ-:9Q!$3Q-4dQ:OO2!$3E%:XeQ:X!$3EI!tZ$!td'O2Q:=!#`X0Y!va%Z!$$N%:YO2S:[Q!$3E-V!sz-!s}'T!s}+TO!$3E+WfjO2S:\O2S:]!t4/^!$3E/:_Q:A!uN&!#6N'S!tW%`!#j97!#4#%!$3C~!$3C~!$3C~!$3CJ:R!s@<S!$3C~!$3C/!#3n%!$3C~!$3Cg:U!s+$W!$3C5:V!$3C~!$3CL:^!#R?-!}s%!$k#%Q!#Rt:T!#Rt8TO1Q:!%,m%!#6@%a!#~\/!}W$W!sT-!su+p,1pfg!#ae&!#5/+1!&[\+@p+02A!#~\-!#Se$!#54$:`O2O1Q:Z!uM'[!$3>8:PQ:`O3Q:ZQ:[Q:_!$3>3:]!#4`,O2S:bQ:a!#3k2T!#3k$c!#3k>i!#3k~!#3k~!#3k~!#3k~!$3<{!#^j+!#3k~!#3kh!$3<5:T!#3i+!$3<~!$3<IU!#3C8U!#_9'Xfk!t{'S:d!#O,,!$321k!sS$!se/!t-'p,1pfh!#A]'!#3O'1O!#3O+p+02B!#3T/a!#3T,c!$320:]!$32;:aO1Q:c!$32$:]Q:bO6Q9]Q!$P21lp!#YK$!t{$V!t{+V!t{&i!#5L'!tv+1P!tv,p+02C!#C_-1}Q:d!#{x-!#AZ+eeQ:eQ!$3:BV!wL9V!wL+Yfl!wL,f!#7u%g!#5_2V!sF%h!t_$f!tU/i!#eX%VO1f5Q9uQ:g!v~-!%B>$:i!sX'!$38$3Wg!sl$C!s%$!#^F&!#]e&xQ3JQ9wQ!$3%%C!tb&j!u}-9xQ9y!#hA%O2O6!$2r5:gO1Q:hO3Q!tq/O4!vP&!$2y<W!vP9W!vP+Zfm!vP,k!tl&l!vP3W!sF%mQ:k!$6]+WO2S:nf9!vF$l!vF-!$:R$:k!vF+4f:Q9v!s8$!vD0!v</:j!$6&4!v1'!$5}15!v1$lO1Q:mO3Q:kQ:n!$5}'!$49<X!v&9X!v&+[fn!v&'!v#&o!v#3X!v#%p!$5v&9!$5v-6!tf$oO1Q:p!$5v-nf7!tc<Y!tc9Y!tc+\fo!tc2q!tc3!#L5%rf9!#705!$5F~!$5F~!$5F{!#;_'!#H|F!$5F~!$5FJ!%DW%!xj$!+YA'Q:s!#9V$!$5L~!$5L6Z!zo9Z!zo+]fp!zo2t!u',t!#;`%!$5B$p!sV$!sh/!t1'p,1pfmp!+7k%!%1x$Fp+02G!$5B<W!$5B<!$';$qO1Q:r!%DX$6^QQ2>f8!ta$!|W'ZO2S:u!|P4!$5J~!$5Jc:Q!zPa!zG9!%Cd194!x9&v!$5U]qp+02^!x\&[!x\+[!x\&np!+<m%2Gp+02H!$5U~!$5U~!w[$S!#H2l!uv:!$5U3:v!|j%!$5Pu!x$Ap!+C]&S!}f+F!%Ag-6`?!#;g%8!}=$t!$4%$4dQ:u!$5F$tQ:u!$5?$9!$5?>[!#4%8[!#4%'^fq!#4%/!t7+!~@+!%`#$!$58$<^a!#38%!'e]+2^O2S:w!tQ'!tE$\!#`}'\!#`},_frO2S:xO2S:y!#AK+\O2S:z!#C&%!s`$o!s@/{!uP9\!uP9\O1Q:x!uG%S:|!xT$|!#Gg-!s6%CO2f7f8f4f5f!y?4!&}g2!#4q-!$w9?PQ6mQ8k!#;s'!#3cf1=!s+$!xN&f0!%Y:$:}!uo%f!u{1f2Q1c!'}1%:~!u|&;0!ul$}!vI,5XQ!sD'!&}i6!#431sp+02`!v~&]!{1+]!{1%O5S;1!#3}8!vf\pQ6m!$M{-!vfp;!&U<-;2Q;!uzDQ!uWs::Q6m!#B4-!uWtCO2S;3Q;3!uRM5VQ5^!x]@!#?c$Hp+02!&PT%!$6O&!#{2$!+IZ'!}d/2!zA$4!'1'$!u0$!#xu,!+5%-r!#:1~!#:16!$$VD!%tL-5>O!&+z%!+CVO!x+/!un-|Q4}Q!+Bo&Q7RQ;4!+Bp]!#9@'Up!+9N$!w]&!+?o%Q4[Q!+Ng&p+01WO!+Nj%p!&9K$!+=tU!#zM;4!$?IF!&|a%w!&|Y,!w]+!t#]!+8H+6!&}Z/!wgAS;!$20$!+{G$Lf0!tf%2Q1rQ55Q1|f!sw&!$,0/S;6f!$K9&]O!%DT&!vt,EOI!,J%+!#;x%g06XHQ:wQ:yg00kQS;7Q!#;>/:{O3O3O6g06af!sb&1!sb%p+02_!#<Q/]!#<Q']!#<Q,`!+h%%;8Q;7!#<Q+]O2!t{,!#<N+]O2O3S;9f0!}x&2!+~K&!#L?/!t>$!+4b'2!+4b,2aft!t>%:O2Q1|Q;:!'JY$!~G&!#3Z&t!sR$!sf,!sz,!#A_$!#3U$p!vd$!$C''K!#?F%_!$>2$CO6!#_~,!v7'!,Mv&0giS;;!sX'Q;8Q;9O4O2O6!uQ&3c!ux&^O!x?%S;!&I-$=Q11!vK0_O2S;=!sT&_!vN/!s@$>O3S;?Q;7Q;=f0Q;!~v$!uf%S;@!%>3/^O1Q;!%VN&!t1/^!wV+^!t-/^!wV%AO2Q;<g0<`]!u&0Q;5Q!z6-_O!${;&!vP%!yQ%0@8!s[,O1g0;D_!s7/!'Ud';AQ2^!tG1BeQ;Bg077_S;!|X$;?!y+$!w:'4!w:/Q!w5+b!y?0!++v'2!++v,2cfvO2S;DO2S;Ef0!wa%!vT%f1!tW,!w$$Ff0!+'^,!,U%$!tD5a!tD0!+0A'2!+0A,2bfu!~&$;F!xz&!#;z1!%i90g05@6S;G!s1&!+P[$j!#>i'H!&bc,;I!&bczOQ6mQ7!&yF&!#:LOVQ7nO3Q!'Cj+QQ7O!'C_'!#RLj!$M6$2Q:~!$C,&!&am$1}f2f3!#69$}Q5X!&bD$3!#RHIwp+02dQ5H!x$&dfwO2S;JO1S;!%hC&a!#3?'aO1fs!#;,'!#GI+!z?,}!zB,Q5HQ;!&<`&;EO!'_X'!yU-!+38'2!+38$;JO!+1m$!zC'6!zC9df0!z{,b!&vB$!{>-!t-1}!u>-;K!#66$L!{R15!t59cQ;L!t6,a!t6'g02g2!%hv7!$\Y+fn!$\VJb!#Mh8bO!#P:&efxO2S;MO2S;NO2S;O!$>`9;O!$?>:;N!$?><;N!$?>7;M!$\S26p+02^p+02]!'F,Q!s;'67O1!s$AS;!'aZ'HQ;P!'8@/OQ7Bg0<a@g0<c4g0<dhp+02Y!yn&;M!uG$!,];<AQ!,^f+S;QQ2ffo!v-5f0!vD8!x%8c!x%9c!x%+ffyO2S;RO2S;SO2S;T!wK;T!x%<S!x%>S!x%9R!$DA23O2f7p+02_!$D%$^!'8e+6jb!vY$sO2g06kBS;U!#:H&!s<$3S;Vg06kbS;WQ;V!}]%!sI+R!sI&XQ;WQ;XO!wG6!w0%p!vr7!vB$gfzO2S;Y!w=Md!w=9dO1Q;YO2S;ZO2S;[!vS;[!w1<Z!w1>Z!w19Y!w178p+02`!w1%_!,HJ$!vM%Y!vM&\g06l;S;]!vD$g06mfS;^!vL%fq!vI<hf{O2S;_!vIMe!vI9eO1Q;_O2S;`O2S;!uk<a!vI<`!vI>`!vI9_!vI4S;bf9p+02a!vO$!$i1?!'R]1!#3}4t!s\4!se-5iO1S;cO1!s$WS;d!#4C,d!'>O$;eg06nFS;fQ!'oO+s!$iZ+!'>w&;g!'?D%2SO1S;h!#8~/!uL/!tl5S;i!sv&;hQ;i!sv&jg0<f\S;kg0<hPS;lg0<jDS;mp+02\Q;bQ1!'bC+p+02if|O2S;n!s8$!,Zc$0RmS;og00GYS;pf!,aT%1S;qQ;!~z+Q3JQ1r!sY%Q;of0O1!sD$!s8%f1Q3KO3S;r!#?Q$!s<&0!s<$!s[,1!s[&!sK%S;sQ;!sy-2!sD0g074Tf0O1f0n20010!s#$12!s-%0i2k1!#AY$k!se$!,K|$kf0Q;p!ua&jf}O2S;t!uF$S;!#p/'!tA+p!,h5%;v!tv+11f2f1O3S;w!u@&3!u6+p!'Oj%;x!sU$!u;'yQ;w!sI,!+T>$;z!sI-g0756!t9%!uB9!u=$!'7W%!ts&;y!uF$>!s+$8f0!uI&kf~O2S;{Q1s!sO&!'c?=!+\L+;|!#G6`BQ6m!+rr+S;}!#rGC!'qs+;}!#Z?JQ!#FZ,!'c9$!%,6%3S;~Q6~!s@,!+va$<!zh$3S<1!#ZH:f0p!%Zm%2lf4f|O4S<!#Ng'i2l1H!s3$l!#N|%lQ3cQ;!&NG%<3g075VS<4Q!|<&!w35!vvE!vIP!#Ym:!+gaG!$UQ-<5!w:R!v~&!#Vr&<0!#VH$<0!$Sv%!w#=f}!|y%2fz!$_2%CO2O6i2m2z!tJ%m!#44$p!%wv$ffr!#8t6n!#:dL!+Nr%S<6!#:g2fO1Q;nO2S<7O2S<!'Sg:<!'Sg;<!'Sg=<7!#:g8n!#:g4<9O2S<:f:g077DS<;Q3oQ<:Q2NO2S<<!#40%11Q1^!s=%!,J[+S<=!sE7!,J`&S<>!sE7!,Jb1S<?!sL7!,Jd&S<@!sE7!,Jf&S<A!sE7!,Jh/S<B!sJ7!,Jj/S<C!sJ7!,Jl&S<D!sB4!,Jk&S<EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2Q<;!sj341O3Q42O3S<M!tM6!,EM-S<N!sH7!,EO,S<O!sH7!,EQ&S<P!sE7!,ES&S<Q!sE7!,EU+S<R!sD4!,ET&S<SO2S<TO2S<UO2S<VO2S<W!,#++^frQ<9Q1!+Gf&S<XQ5z!#lt&2Q5z!#^2%42O2Q5cfr!sR+2S<Yfc!#\s'1N!s+$1g04kPS<Z!s}/2f0Q<Yi2n1en10112<00021012n0!+Io$e!sl&<X!s5&5cQ<:!t:/[Q5e!t{2!tJ4Q<ZQ2N!tE1[!t@41!t1&<MeQ<;Q<NQ<W!v-3QO3S<\Q5x!'zL%!x[$Q5x!$su%!xj%!v/'QO2S<]fd!t^8!st%!tY$]!us5!y\'!uv+\!s8,!uy&!t+$^!ut,Q!uo>!t7&^!uj5!s},<N!um%OQ<V!um3~O3S<_Q5v!um,tpQ5v!um,t!um,~O2S<`fe!um<~!t\%`!um9t!um/_!s8,!um&!t+$a!um,~!um>!t7&a!um9!s}%<O!um%PQ<U!um23OO3S<bQ5t!{_'7Q5t!{_'7!ug'3OO2S<cff!ug;3O!tV%c!{K77!ud-b!s5&!ua%!s~%d!ua+!+V-/!ua2!t1'd!{<7!sz$<P!u^%QQ<T!u^22?O3S<eQ5r!u^':Q5r!u^':!u^'2?O2S<ffg!u^;2?!tS%f!u^7:!u^-e!s5&!u^%!s~%g!u^+!+Y}/!u^2!t1'g!u^7!sz$<Q!u^%RQ<S!{,3vO3S<hQ5p!{,'2pbQ5p!{+'2pb!{'+vO2S<ifh!{'<v!tW%i!{'72pb!ud-h!s7+!{%&!t&$j!{%,v!{%>!t5&j!{%7!s|&<Re!u_3SO3S<kQ5n!x?'>Q5n!x?'>!u[+SO2S<lfi!u[<S!tL%l!x?7>!uY-k!s5&!uW&!s~$m!uW,S!uW>!t1&m!x?7!sz$<SeO4!s$,Q<<!xO%=Q<L!}g3[O3S<nQ6>!s?'hQ6>!%%M&h!}g+[O2S<ofZ!}g<[!tc%o!un61h!un-n!s5&!}g&!s~$p!}g,[!}g>!t1&p!un6!sz%<=!s&&;Q<>Q<K!}k3RO3S<qQ6<!s?'iQ6<!ub'i!}k+RO2S<rf[!}k<R!tW%r!ub7i!ub-q!s5&!}k&!s~$s!}k,R!}k>!t1&s!ub7!sz$<>!s&&;Q<?Q<J!ub30O3S<tQ6:!s?&!#Ee'Q6:!ui&!#Ex+!up'0O2S<uf\!up<0!te%u!up6!#Fn,!uw+t!s<1!u~&!t4$v!u~,0!u~>!t?&v!u~6!t%0<?!s&&;Q<@Q<I!v,267O3S<wQ68!v,'vQ68!u~'v!uw'67O2S<xf]!uw;67!t^%x!uw7v!up-w!s5&!ui%!s~%y!ui+!+]@/!ui2!t1'y!ui7!sz$<@!s&&;Q<AQ<H!#4y2!{M$zQ65!ub'xQ65!ub'x!#4y'!zM${f^!#4y;!zB&{!ub7x!ub-z!s5&!#4y%!s~$|!#4y+!{M>!t1'|!ub7!sz$<A!s&&;Q<BQ<G!#4m2_O3S<}Q6!#tn'!$ZR%63Q2~!#4j%_O2S<~f_!#4j;_!tT%~!~-7!#Mx&!ud+}!s:/!#4t%_O2S=0!#4t+_!#4t=!t;%=0!~87!t#,<B!s&&;Q<CQ<F!un249O3S=1Q6!,$i&!#OL%Q6!'nK'!#}:&!u{%49O2S=2f`!u{;49!tf%2!x\7j!u{2=1!s:/!u{%!t0%3!u{+!+ih/!u{2!t;'3!xf7!t#,<C!s&&;Q<DQ<E!#5:2FO3S=4Q5~!u{'|Q5~!uv'|!#5+'FO2S=5fa!#5+;F!t\%5!uq7|!ul-4!s5&!#4v%!s~$6!#4v+F!#4v=!t1&6!ug7!sz$<D!s&%!uY21O3S=7Q5|!s?&40Q5|!#?}&0!uY+1O2S=8fb!uY<!#O%$=8!uY640!uY-7!s5&!uY&!s~$9!uY,!#P9=!t1'9!uY6!sz%<E!s&$!#@%-!#@/%1Z!t<$NO2eS=:!#VD6?O3!+}K$2fO!v2$;!#Ty6!,l`'!sL'!#Zz6!,lb+!sL'!#[%6!,ld+!sL'!#[06!,lf+!sL'!#[064JO3Q<6O3S=!#[06!,lS2!#_8$S=AO3S=B!sT4!,lU-!sQ$1S=CO3S=DO2S=EO2S=!zX$GO2S=HO2S=I!#WL4TO3S=J!s9$=Q11!,&<&2gO!+ol+=!#Aw&!w?+Q=!&^0&!wR,!#9E&TO2S=Lfj!#9E;T!y6%L!zA7!xH,!zH+J!s<1!#9S%!t4$M!#9S+T!#9S=!t?&M!zO7!t%/=;eQ<;Q=<Q=!#>v21uO3S=N!vF0C!vF4O!vF'!z9'Q=!&Ym%!zL-!vF'uO2S=Pfk!vF<u!u,%P!vF7C!vF5N!s<1!vF&!t4$Q!vF,u!vF>!t?&Q!vF7!t%/=!#Je$==Q=!#?Z23~O3S=R!vF0E!vF4!#Pl&!}3+Q=S!vF'E!vF23~O2S=Tfl!#=L;!#WQ$=T!vF7E!vF5R!s<1!#=P%!t4$U!#=P+!#Xj=!t?'U!vF7!t%/=!#KI$=>Q=!#@>25iO3S=V!vF0G!vF4!#_&&!#4,'Q=W!vF'G!vF25iO2S=Xfm!vF;5i!u,%X!vF7G!vF5V!s<1!vF%!t4%Y!vF+!,9t/!vF2!t?'Y!vF7!t%/=!#L,$=?Q=!#@n22EO3S=Z!vF0I!vF4[!vF'!#7#&Q=!'}a%!#7:,!#;i&EO2S=\fn!#;i;E!u,%\!vF7I!vF5Z!s<1!#;w%!t4$]!#;w+E!#;w=!t?&]!vF7!t%/=!#LF$=@Q=!#A923ZO3S=^!vF/!#qW4!,BN1S=_!sl&<6Q=_!vO&<6!}0+ZO2S=`fo!}0<Z!u/%!#bl5Q<6!vA-^!s5&!|z&!s~$!#bf+!,CT/!|z3!t1&!#bf5!sz&=!#Lo$=BQ=D!yS3SO3S=b!v30!#<L,!v,%!v'+c!sd&=AQ=c!v'&=A!yM+SO2S=dfp!yM<!#Z+$=!#a}40Q=A!v'-b!s5&!y?&!s~$e!y?,!#[7=!t1'!#l`41!sz&=B!#Dg23PO3S=f!uz/!#>r'gO1!|T/g!uw'CQ=g!uw'C!x|+PO2S=hfq!x|<P!tl%h!uw7C!uw-f!s5&!x|&!s~$i!x|,P!x|>!t1&i!uw7!sz$=D!#E,1Q1\!|P$!#Ak$O3eS=j!vA24=O3S=k!vA/!$O9$!#3j/l!s\'D!#3j'l!#[y&D!#3j14=O2S=mfX!vJ;4=!u?%!#`I40!st-!vQ,k!s<1!#N#%!t4$n!#N#+=!#N#=!t?&n!vX6!t?6!#E;+=O3!sG0S=of<f=Q4^Q2\Q2!-{Z-Q1s!$G{+hQ!$Hm'f!$Hm-!s3$sO2O2!$HA+fO2S=pO4O4S=q!s}$!$I$&;!$I$/2Y!s+$Zf0O3O2S=rO6i2o1!-f$$oQ!$S\$5HQ;nO1S=!-3;$!sp9!tu+i!tu,g!tu/g!+,Y$!tt/gO2S=t!$KJ/4Q;nfx!$K%-:!t59!v+2<7O2Q!uh$2O6!u-&;t!t~0<!so9j!so,h!t~/h!t~5h!$MG10!+]U$6!v2_!x%'!u~'f!,}+$!+2n$I!u};!w~'Q=q!/%f$eQ2[Q2!}O$gQ2]Q=pf|!y6/!$+}'4!yx&2Z!tg$!uM%4O4g0<l8!s]<!s~$!sW,!}\'!%z0,!}b$S=uO!%z0&|Q=uO3S=veQ=v!%v<2l!#Mr$w!vt&!%B9&F!sB&!$oX+!sG&S=x!%v<@=wQ!%ou6!t6&y!%v<YlO1Q=y!%nuDl!u1-!v9&!tM+!%s\'h!vY-!uM&!s?%_O4Q=x!%v<7mO1O!%v<8mO!%v<0=z!%v<Qm!%v<-mO1!%v<Fm!tK-!u^/m!u^/aO4Q=z!%v</lQ1>p+01@!xp,n!w`%{O2S=|!%v?-!sR-!ub'nO!%vB2=}!%vBMl!s}%!w?+lO2S=~Q=|!t8,!yQ6!to%>0O1S>1!%vHc!$<K&1@!tV+1@O2Q={Q>!zZYnO1Q>0!wzEn!vc-!wz/n!wz'!%vQ&cO4Q=}!%vQ%oO!%vQ0o!zG%!t2$!$bd+k!'LV2>2!$B<2!+rR/2!s6:4p!,x0/>3O!+;=$!s9+!$Br_!'}u%!-&o$1O2S>4!$B}&>5!$?ZB!$cOE>4Q3D!$vj%!-,+'>6!t$+4W!$?IQ55!#5g$f!,jk-!wF$|!+p?%!$?K<!wv%31!#7Z$mf1f4!$?S&!s+$!%x#5!s+$h!yW'!'RG3;G!s+$H!+cl$>7Q;I!'R?&>2!$gp,!,'~-!vjV6k!$G`0>8!waaVQ6mQ6!%-[&S>9!$hjIV!tU2:!${{Z!#C~$6n!$HH$>!#eO%f1Q<0O3S>!-}n&!$I,$!$|/B!$Dj%Q5HQ;tO1f2fyO5!$Dr%9O6!$t4%mODi2p2H!-K1$p!$Q0$WQ;\O1Q!$Y&%Q3K!$X}'!$VD1;eQ!$TC$;gQ;jQ;kQ;lQ!$R}6!$Rq,Q;q!$N}%!$RX:!$R5+f!$Qj$S>=!$RX1!$R{+!$RX&!$PC,>>Q>=Q!$RX/!$P>/8;!$RX<!td$kQ3JQ>>!$RS+!$R<4v!tQ%;WQ;wO1S>?!to&;WQ33O!ua+x!$T@->@Q>?!s@'z!$T<08\!$QzC=!#8%'Q11Q>@!tm$=!s+$<f0Q!$Qn>!$MaCg079=S>!{M9;}O6S>B!$N&M>B!$M9T3M!vE'CQ6~Q<1!s8-D!{S;Q!$Q$+!s-$!$P{+<3Q!$Pk-!#4V%!,FbN!uhP!sH;!,G+p!$Q1$!%D3X!v#0!w&%!'^t-!,&E/70Q!,&4-7!#9@%71!$Qh8!s+5!$ua7f0!#L3-!#LJ&!$RB,p+02Rp+02Sp+02T!%H{&!#MV$!$RK0jQ;n!#RGH=!%+^$>EQ=pO4S>F!$j'&!#JQ0!#WC%f:p+02bp+02a!#Vk&>f|!#E\+kO1!#@g'=!s+$cf0f}!$fw$!#LM-gO1O2S>G!#IO/!#5L$:g0<mnQ=u!sw%!tN$ip!$i?$!#Bw&!/7JDGQ1KQ1M!/6f,!t^%^f:f9Q2b!/as$!s<,;f:!,ZL%a!s=/<f;Q1!,\M+e!sB/=f!,^<&k!s=/>f=!#W;&!/_Q$!sA,?f>Q!,af$pO3!/86>!/X2,2OQ!/Wg34=O3S>H!/Wj'Q!/Ra6!ym$!s+%1Q!/QN~!/QN:S>I!sA8122!s+$!%?A$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:S>!/[[%!y&$Q1>f~!z3%f!$hq$2O3S>K!/<j1!&-=$>L!#S0'f3O!#CN%kO2S>M!sV-f!'o}$12Z!s+$[!s+$\i2q2IH!s2$q!tH&!z;G2lQ2mQ2nQ!uwoN!uw,jQ1>f}Q7W!un%O!un1!s-$O2S>PQ1LQ7W!sX$O2S>QQ2o!tg$!#Vk3j!sW%R!#Vk&p+01AQ>RO3S>SeQ>S!#Vn%!ss%l!#SI/!s8&S>T!+v/AW!s:0!#3d%1S>UQ7\p!#Pe+=~O<f1O4Q>TQ2pQ!u<%!#T]'!%HH'>V!#TNM!s93O<f3O4Q>V!#S\-30!#Qv%!'NE$S>W!#SM,!sC-!#S@+3S>X!#S>L30!sn%!#Qf&30O2S>YQ>W!t%+>U!#RwgD!st%!#Rw'D!'`A$!w0$OBO<f5O4Q>X!%dB+!$l89!s+%S!#PZ-f2Q>3!#PNa5NQ6m!%G@&JQ3D!,PK+!#>'A!#Ba9!%Ot@O!#KG/O6!t3C!%b--!+/N84O6!#?LQ!%hN-=!wz$Q1>f!#Y|-3Q>;!#CZ,ZQ5Wf5!#3D9!#>|-Bf0Q3Mp!'+g%32f1f:p+01!&J]0!#QV5S>[!%BF%Z!s+$[!s+$!/MU$q!#<VL!uD$!/Lz09!#79&!#761:O!#_c&F!/M1&!/Lz$!#5}n\!#5}+!#^d1!#8|+!}r&]!#662!#9%$1O2S>^!tv+!#9-'!#5A,_!#6B5l!s_%`!#6B-CQ>`O3S>aeS>bQ>aQ7V!v225O!#bo6f5!#5B0c!&`E%!#5DH!sd$>c!#]a@f5!t6'!#][&!tZ%O<S>d!&_E0!tv'1S>eO1S>fp+02n!#h4'>c!#DZ0nO2S>g!#8[@>fQ!#aZ07a!tP'1S>hO1S>i!#h2S>eQ>i!ulA!v<+hQ>d!#e7&n!s'$!#cV+nO2!#9y$S>jQ>g!#go3Q1If6!tx%k!x'5!x-$6!x-/!~D-2S>l!x8L>k!v8,!t>&m!#g|B!tj&Q>m!xmB6!tu'!xm+6O!#cG&<f3O4S>nQ>l!#;g/2!|_&F!y-,7!tf%oO1S>pO2S>q!#;{-!sW-!v8'7!v8;O3S>r!#<<M2!t/%!#<<'2O2Q>q!t?,!yu6!t{&sO1S>tO1S>u!#<]gF!t@%!#<]'FO2Q>pQ>u!z~SoQ>t!xME7O1Q>s!xMB7!w2'!xM+7!xM,!#>B&S>vQ>rQ7jf8O!#hm+f8!#3{$w!u/,!#>^>!,\-+!-mV&q!#>^D!,Z#D!#>%V!+eQ$7JQ5<!%L6$!#>4,S>x!#d-_5<Q3EQ7J!#cN'y!#d-H!-t<%!%Mx&3DO3S>zO!%a8b3SQ>DQ7Q!#4+0f3!#9+-{!%aDK!&UD%35Q1Ff:O1f1f=!{0%!&bbI!tm$!#?-5!s+$;f0O1n01128010201111!'Es$jp+0!-,h$_p+02^O4Q10Q>JQ>KQ>LQ>M!#9z$f4O!%8R&l!#39-!u6$!#No/!s+$!#Ni%>NQ>OQ>PQ!#Lg$1!/x6'!%4?&!sq/Q!#ADB>\Q>]Q>^Q>_Q!#=b+!#@Z&!#:W%|!t%&!'H0->!+HL%>cQ!s1$!#;^@|!#=O,!#3=I!#>/+>dO<Q>}Q>}!~U&>}O2O<Q!#:e$!#7v$!~Q0!~B/!~E6!-x7b!#r+$z!#r+'!,g>'!~[}5<Q5=!~[4!~Xa=Q!-vj-!~UI>zQ!-vP'59!#LR-!#b~e!#BV$7!+o|,!#t|$=Q11Q:~Q!/]b$!#Jj'~Q1Lf5f4O2S?0!zI${Q1cf4!|Y2!#3/C!s+$d!#35-p+033!#3:&4!#3:&7!#3:~!#3:5p+02]Q=:Q!$;>32bO3S?!vR%=!#N5$;t!#pk'!|2%;n!vY+!$@~2bO2!-#v$r!s2$!$:h5;n!$9H+?1!s5&!$A,%bO2S?2!$A,+b!$A,=!t8%?!t151!t10!$:S'2bO3!s@&!uh2@O3S?!->r1Q>G!$=~,?4!sZ'`f|O1Q?4!#>c&`Q=uO1S?5!$DA'@O2S?6fU!$DA;@!u/%!$`{40Q?5!v:-3!s5&!v:&!s~$7!v:,@!v:>!t1&7!v:6!t1/!v:,@O!t<'!v:1!#fF'S?8!v?0c!#k@,>G!$GX,?!--d3fO1f|O2Q?9!vS'!s@-Q=uO2S?!%%J'!t?'2S?;fV!vb;!sL+f0Q?;!vg7!%%T,?8!s5&!$XK%!t0,<!$XP+!-EF3!vq2!t@0<!vv7:!vv6!#i}+!sE%!z72TO3S?=!vv0g!$?>+!vq,!$|l'g!$AR,??Q?!$|y&??!z=+TO2S?@fW!z=<!$^6$?@!vT7?!vT-=!s5&!z=&!s~$A!z=,!$_A=!t1'A!vE7?!z=7TO3!s@&=o!vC26!}T$B!vC0o!vC7!&%I&!sD+!vC$DQ?!'5$&?D!vC'6!|Z$EfY!vC;6!|O&E!vC7D!vC-B!s5&!vC%!s~%F!vC+6!}Z>!t1'F!vC7D!vC66!}Z$DO3ep!'46&Sp!+5f$!#D-1!,?f+!#tq%kO!%k1&k!#PQ$!#BP$p+01BO2O!/S}/!sI%!#w^%!#D\P!tF4j!tF+j!tF-mp+01A!#Dp$R!#xo&!#DzT!#C$=!+o{>!,:Z+!/11=!%sXb!#f+$J!#CA~T!#C6Q!/1xD!'$FWDQ!,qQ-Q8v!-,$ER!#D>H!#D8%U!,Zb4O!&QVz!#3h$3f4O3Q>~Q?!$$A'!#C|$f6!,IC$Q99!,I\/5f6O2Q93!,I],!#DK7!#DWC!s+$!&Q],Lp!/j<$Q!}Z132O!#ao$!#Q9'd!s<&!}/%32O1f5!#E2%p!'TW&]!&F,&!#E<:!#E:uPp+02Of=f!#Aw&!&,9'hO!$%%+f0Q2!-[s/L!sN%Q>FO2g0<ob!$&u'!$&T%O6!#~-1!$Zo$i!0V~%!#6:%>H!#wS,3!&SJ$f?!&$l%!0Uk,!0UZ:!$QZ+2[Q2\Q>}Q2]!$SR+mO2S?G!#6;/!$L[%d!s2&!#5^%m!$Qk,!#m6'c!#u6&1DO2S?H!$,S+o!#6@+!sj$}!sw-5HQ?!+dv&?G!$]f%3O2!%n/$Sf7f6f5f4f3g079a!&V2%kfB!%|<%!uk&fDf2O:f1!$ZO&!uT$!#7D$o!#T6,?I!uf0nO2S?!/@x&!t`$n!uY+nO1O4S?K!u\2!&#C&31!s]$O2O1S?L!ua+30!ua,n!ua/nO1Q?L!u\%J!$`B%!$[I-7!wm&=r!$Wp%!#>u'!t<%!w[0n!uC%MO2S?NQ!$YF-7!x\?!wh&!v-/O!v-0oO2S?P!t90o!sN%Q!u=&o!v>+o!v>%R!v>1f0!v%,!&$I,o!v%/o!$Zc'?PO4S?!0[h,!|?%!$]y+?NO1S?T!uYM?OQ!ta3!um&2Q?QO2S?UQ!t?5f0Q?N!#=[$6!&'5:!t73!y`$?JQ?M!yQ9!tS2?N!y:JN!y:0!tt%!v/-UO1!v+0D!$]s732!t1+30!t1-30!$_#330!$_#1=Q?U!#B#$!v&-C!t59!xQ>Q?U!xR+O2O6f!&IZ$Ii2r2H!#UT$rQ?T!w<+!$^h&oQ!}&+2Z!|w'30!$^M$=1YQ!}g>!sf$!sZ,!#GM&M!#w5-EQ?MO3S?VeQ?V!$^A134O1O1S?W!v6&!#Y[%!#|D$4O!$^A030O2S?X!#`Z@?!$-o/!$Wn&!t6'Y!$^AX!tY$?Y!$VeC34!u1-!#lr&!tM'!$[a&!$,h&>Y!#u_$gO4Q?X!$^763!#zF8!s@&!#u7/?Z!$^7P!sg$!v<+5O1!$^7E35!tK-!uT/5!uT-2iO4Q?Z!#tp/4!#r~%H!xf,!#vX$?[O2S?\!#tk-!sR-!ub'!#w}/O2O3S?]!#taM!s'%!#ta+4O2Q?\!t5,!yD6!tl&^O1S?_!#t\gH!t;%!#t\'HO2Q?[Q?_!zMX6O1Q?^!wwE6!v`-!ww/!#yk+!$^4%kO4Q?]!$^4$37O!$^4/37O!$^4+!s%%!,+3>!-RD,!#M+4!#tq64!#u%4!s6$57f4!,qs-!,ra-p!sA1!$LeC!$]wC>!#LlC!#txD!#tK,!$^'$!#hAc5Z!#5g$!#g\-f1O2!#Jx%8@!#J<R!$^X'9!-C9$K!xN$p+035f1f4f?!zZ%8!#I\F!x}<!,2%'>7!x}B!$^kD!#R79>8!#QeD!$^&-!sH9!-X6,!t6;:!$9'S!#x},>ZQ><Q7Q!#O{&!#m90!w|G!#le$!wx$2!#G0+2!s;$O2O!$9+%!+\$$!#y+&!$^H&!$Y[%!s+A12!s+%1OO!sd$mODi2s3Hn!$^{$sf0O1n200112^01021112n!#Np$B212^Q1}!&=V&Q7DQ;MO1O6OB!sC$!$wd$l!s2%i2t2E!&%t$t!sD-Ii2u2M!$x<$ui2v2H!#@D$vi2w3HAG!s3$w!s+$J!su%i2x2H!sW%xi2y4ZRg!s4%yi2z3HT!sf%zi2{3HT!$Y0${i2|3ZRs!s3$|Q5cf^!#^{$EO6ODi2}2M!s\%}!s}%!tC7~3ZR!{q%~!t/%!t$%!sy,U!%%B$;O6O!|;%u!sa%!ss4!s`4!#cu%3O6OD!s6%3ZO2fKO6OBO=OBOBO=!sN&bO2S?`f0O6!s7%!#gz+2!sT%!sN&@O2f1O6Q!sR%!wV&V!s+$U!s+$T!s+$S!s+$R!s+$Qi303LA7pB2130i313LT!vw$31i323LA!vj$32i333LT3!s3$3i343LT4!s3$4i353LS!sM%5i363LS!sM%6i373LS!sM%7i383LS5!s3$8i393LSP!s3$9i3:3LG!s3%:i3;3LT!s3%;i3<3LA!wk$3<i3=3LA!t%%=i3>3LA!t%%>i3?3LA!t%%?i3@3LT!{{$3@i3A3L!y2%3Ai3B3LA!s@%Bi3C3LT!sZ%Ci3D3LS!sM%Di3E3LS!uz%Ei3F3L!yf%3Fi3G3LS!vI%Gi3H1!va$3H!|B${!s+$z!$d&$n2011!$d$&!s/&i3I1a!sW$Ii3J2W!t=%Ji3K3H!#I'$3Kp!yL$i3L3HS!wr$3Li3M1!|C$3Mi3N2P!s2%N!/_3=Wp+01V!#[,$!0<^$!/_3$SO3epB013G!s+$F!s+$E!s+$D!s+$C!s+$B!s+$A!s+$@O4!s-$?!s+$>!s+$=!s+$<!s+$;!s+$:!s+$9!sR&8!s+$7!s+$6!s+$5!s+$!sD%3!s+$2!s+$1!s+$0i3O2HP!s2$OO4i3P5Hret!sI%Pi3Q4Hret!s4$Qi3R5Hprom!s5$Ri3S5Hsp!0p8$3Si3T4Hsp!s`%Ti3U5Hz!sR'Ui3V3Hsp!s3$Vi3W6Hpcei!s`%Wi3X3Hp0!s3$Xi3Y4H!s{'Yi3Z3Hpb!s3$Zi3[5Hro!sz&[i3\3Hnx!s3$\i3]6Hbits!tN%]i3^5!s6$!s5$^i3_4Hty!w0%_i3`4Hty!w8%`i3a7Hlens1!vI%ai3b7Hcode!ss&bi3c6!s7%!s6$ci3d5Hof!sE&di3e4Hof!sC%ei3f3Hwf!s3$fi3g3Hc!s3%gi3h3Hl!s3%hfHfGfFfEfDfCfBfAf@f?f>f=f<f;!1Bo$!#[[+f2!{?$Ii3i4C_lfi3j4C_cfi3k4C_wfi3l5C_ofsi3m6!s/$2i3n7C_!u&$i3o8!s1&2i3p8C_!uc%i3q5C_tyCi3r!s/$Di3s6C_bitsi3t7!s0%2i3u4C_nxi3v6C_roomi3w4C_pbi3x5C_pali3y4C_p0i3z7C_!xH$i3{4C_spi3|6C_zromi3}5C_sp2i3~6C_spali406C_promi415C_reti426!s/$2n>0!s#0!~0'I113i13j13k13l13m13n13o13p13q13r13s13t13u13v13w13x13y13z13{13|13}13~140141142i432C'pB214!#cN$!}T$2!#3[$I!s+$J!s+$!0y9$!0y3$M!s+$N!s+$O!s+$!|N$2Q!s+$R!s+$!050$T!s+$U!s+$V!s+$W!s+$!02Q$Y!s+$!#f24!0w9S!s+$!#fh+!sZ%;o").
Qed.

Lemma op_val_range : forall st, t_work st = work1Ar -> 0 <= tr_w st < 65536 ->
  (it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty) ->
  0 <= tr_op X st < 256 /\ 0 <= tr_val X st < 65536.
Proof using C zc ret sp pb p cf.
  intros st WK Fw Fwm. assert (MT : 0 <= it_match ty <= 257) by (clear; destruct ty; cbn; lia_std).
  unfold tr_op, tr_val, tr_ov. cbn [x_ty itm_ctx]. unfold tr_w in *. rewrite WK in Fw, Fwm. rewrite WK.
  destruct (Z.ltb_spec (arr_get work1Ar (t_sym st) + 1) (it_match ty)); [cbn [fst snd]; lia_std|].
  destruct (Z.leb_spec (it_match ty) (arr_get work1Ar (t_sym st))); cbn [fst snd]; [|lia_std].
  split; [rewrite wrap8_mod; apply Z.mod_pos_bound; lia_std | apply base_range; lia_std].
Qed.

Ltac trip_facts TOK :=
  pose proof (trip_ok_facts _ 288 320 1444 _ TOK) as (Fsym & Flen & Fdrop & Fcurr & Fhuff & Fnext & Fused & Fmin & Fw & Fwm & Ffit & Flook & Fcont);
  cbn [x_ty x_max x_lens x_lens_ofs x_table x_root x_mask itm_ctx] in Fsym, Flen, Fdrop, Fcurr, Fhuff, Fnext, Fused, Fmin, Fw, Fwm, Ffit, Flook, Fcont;
  rewrite <- ?NE_ext_len in Fwm; rewrite ?Z.shiftl_1_l in Ffit; box Fwm; box Flook; box Fcont.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma fill_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l ->
  zget_l Rb l kS10 = tr_op X st -> zget_l Rb l kS9 = tr_val X st ->
  spure st -> it_trip_ok X 288 320 1444 st = true ->
  mem_wr R_segs M p 7176 -> mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (t_tbl st)) ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost R_segs M M' (p + 1384) (p + 7160) 0 0 -> mem_wr R_segs M' p 7176 ->
     mem_arr 4 R_segs M' (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
     realizes R_segs (zcfg R_segs 97060 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs 97000 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#-i;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g08n=S10g01S<S11g002]S12O1g01SiS13g00>=S14g01TIS15Q12O2S16!sH$TnS17g01VQg01WGg00;mS18g01XkS19g01YMg01Z0S1:g00F1S1;Q!s%1g007@S1<O1O1S1=O1S1>O1S1?O1S1@O1S1A!sA%B!t@$ZNf1!s/$[ES1CQ1BO1O3g0901S1Df5f4O2g091hS1Ef7f6f5O3Q18Q12g01[gS1Ff7f6g02<^S1G!s`$:gS1Hg09<Yp,2tyg09>Qp,2lfO1p,8lens_ofsp,2nxg08:n!sB$!s@05codesp,4bitsO4S1Ig07;M!sO;O3S1JO6S1Kf8O2!tn'Q1Ff8f7g02;:S1L!ti$@CS1MQ1Kf9O2!s7$5Sf:O1Q18g00;MS1Ng0=3OQ1Kg006bS1O!v{5FVS1PQ!vw%QO1S1RO1!s$'S1SQ!sZ4!s%$P!s+$!w[&TO1S1UO1S1V!s^'W!s,%X!se-P!s/1PQ!s^%YO1S1Z!tB,!s_%[f;O5g02YVS1\O3g02@DS1]g02AjS1^f9p,1p!tj1P!tv:P!tv+_O1S1`O1S1a!t>1!sE%bO4g02GgS1c!t$$!v1$dQ1^f:g000MS1e!tD;!t5%!uy$f!t#22S1gQ1[g000jS1h!z$$0mLS1if=O1O2O6Q11Q12O1Q17Q1Df1g02C\S1jQ16O1S1kO2S1lQ1EfAf2Q1k!y#/3Q1kg029VS1mO3S1ng0;XWS1of!{^&2DZS1pQ1^f@f3Q1gQ!u::!s%5;!vX/qO1S1rO1S1s!vX5O2S1tg00?=S1uQ1uO7Q1]Q1^f4!t9%bO4S1vQ1cQ!vl%5!tV$[Q!v'&=5JS1wQ1KfEO2O2O6g02INS1xQ1^g02K6S1yp,2fxQ1^!ye=;!u-1PQ!yo%zO1S1{!u;%|!u161g02L[S1}f7Q1kO2f6fBO6fAO3pB1000!s+Ai202M'pB1120i212R!s2%1p,1Cg05CNS1~p,2ty!~r=2nx!~w&p,2cfp,2wfp,1pp,2pbp,2spp,3ret!}>7qO1S20O1S21O1S22O1S23O1S24O1S25p,2zcO>Q!tRm!sz&Q!wb$Q!w]8!{y2!s2%!w@+S26!s,%7!s8,8Q1}f@f?O2f>f=O6f<O3f0!y1$3G9S29g02?hS2:Q1uf0O2S2;g03GTS2<f0g05E@S2=O2O2Q29Q!sL$!u`$f!zX$Q2<!s4+!#4y9!s%/!#9A$2>!y:1S2?O1S2@O1S2AO2O2!xl'21i!x_$2Q1!tL%;Q!tc&FgS2B!tc3c!tc0c!tcK!s%42@!tn1!s$3S2CO1S2DO1S2E!t~,!ty:HO!tv3w!tv0!s4%Q!up/!sp&!sV&!yh+O!s9%e!#:r62Q2=O!sY+!s;,:!s3'Q1SO!tk2!sN,O2S2F!sS$2lf!t01f1O!{_$G!vh$PQ1_O1S2HO1S2I!wp,31s!u'$3Q18g05J6S2J!#=e%5L2O3!uu%!tZ,!sq%QO1S2KO1S2L!v@%18Q12!|:&!sK$!t;$MO3!u/$FQ2:Q2GQ2M!vG03!vW,Q18Q!tG,MnO3!tD3!y{$N!sV+2:!s<$<O1!#>}&!vR%!tP%2I!vq,2nx!wF,2nxg05Oj!t8$!x9%BO2g03LiS2O!u='2pb!#8^%g05Qg!#?R+!sA2SQO2O3O2!#A_&5U<S2P!#9>'!|'$QO2S2RQ1uO3Q2<!t`$1p!t_,!sn$U\O2S2S!#4F$!tz,zcQ25O2p,2s!sX+g05W!x@%AO1S2TO2S2U!s_,!sR$!|IT2D!|FCV!vJ$!#<M$2P!t4%!uQ%W!uQ&O!xR$Sg05Y!vu$:Q2U!ua%!v>,0W9!#6/$g02D<S2X!tN$<!t3$2S2Y!sC%!z3'!vJ$!s7$!}#%!#8<:!uWGV!uWA!s$%S2ZO2O2g05Z\S2[g05\FS2\g05]nS2]g09B6S2^fqfpO2S2_O1Q2\Q2]!#?]+qfpg057OS2`O3Q1IO3!sJ;3jS2aO3Q1J!sJ<1ffS2bO3g007eS2c!zr'!sV;7B6S2dO3g09Cm!#:x%1!tx$e!sZ=CZS2f!sZ$E\!sZ0g!sZ<20>S2hO3!}7'!sO=1bS2iO3Q2X!sOB3FS2j!u`$C_S2kg02[_S2l!x\'!#BK$2mQ1IO2S2n!tH+2S2o!s|%!sy44jS2pO3!|X%spQ!z'&!s%%PQ1>O1S2q!xk+2S2rO3O1O2!s$3!#=k4!#=0$!xt$fofnO6fmO3fkQ2_!tS,rfqQ!xs+!s=,sfrQ!xf+!s=,tfsQ2bO3Q!xT-!sD,uftQ2dO3Q2e!s=/vfuQ2fO3Q2g!s=/wfvQ!we1!sB,xfwQ!wX1!sB,yfxQ2jO3Q2o!s=/zfyQ!vg$2rO3Q2[!x/3{fzg01]NS2s!w4124!vu%tO3S2u!xh5!s_%`VS2vO3p,3vgp!y77!sM%b:S2w!sM%t!sM>hJS2x!tU$!#IF7!#KI+2g055NS2yQ2m!#=?/O2S2z!t/=kRS2{!u^&!t+&W!u]%|!s[=m6S2}O3p,2pb!zl4!sI%nZS2~!s~1!zk/!s+$20O1S30!#4b/2S31!zu3!zo;{fzO2fyfxO6fwO3f9Q2u!tV,|f{Q!wP/!s@,}f|Q!wC/!s@,~f}Q!w6$2z!s=-p+01@f~Q!vG$2|!s@2A!sE$Q!v/-!sE0B!sJ$Q!v'$31!z07p+01C!sQ$g09GKS32O3g004oS33p+01DO1O3S34!wT4!s_/7>nS35!s_$K]S36!s_+!s\@55kS37!s\$`]S38!s\I9HoS39!s\$dDS3:!s\I1eBS3;!s\$UES3<!s\Jc^S3=!{h&gQ2yQ1dg00]5S3>!sh'2O2!slCinS3?O3Q2lQ2mg00^iS3@!sf,!{&2!sa/282S3AO3g09JSS3Bg00bQS3C!sc'!zl4!zn<!s|,O2p!yO+O6f~O3f{Q34!tN0D!sU$Q35O3Q!x=%E!#55/!s8$!sO$Q37O3Q!x'%F!sJ4!sO%Q39O3Q!wq%G!sJ4G!sO$Q3;O3Q!w_%H!sJ4H!sO$Q!wR3Q!wM%I!wM'!sZ0I!s_$Q!w@,Q!w;%J!w;%!sR0J!sW$Q3AO3Q3BQ!w#%K!w#%!|B/g06g=S3Dg003;S3!uy$LO1g09LB!#RW=wfO4O3S3F!y>'g09TmS3GQ!#GL&!tA&L!#Nh%P!s%u2HO1S3H!#5F/!s$LS3IO1S3J!#D{,!u$,O2Q2<!u712?O1S3K!zR&1!|,+!uh08!sW+u!wU+!s;-IO3!sb0!tD&>!tD+!s@-p,2nx!sB8!#OP/Q2QO2O2S3L!u=,!#^j&IhS3Mp+01NO1f1O3S3N!uO&N!#QK/i241jpB1124!t3:1[!t3%O!t32Q1i!t-0P!t-&PQ!#SE3!#6m1g06cUS3Q!v@$M!w=-Q!#3C0!sH%!t5%!sH%1[!#Be6!#3&=K!{u$!#3&$!|P%O!~^$GO3p+01AQ3FQ!zv5MO1Q!y47M!y41!sM$!y++!x|6N!x|7N!x|-!xt0O!t+%!xl0P!um%2Q!xR4!vX&S!wE'R!th&R!#Vr44!sU$!x-:T!sg'S!sg&S!x-6!wW0!tG+!wy&!wt6T!wt+g0=7>Q1KQ1SQ1XQ1[p+01U!wU$O6!t`$!w%+!wX$U!w%+!s5'Q1SO!#Ya&!sR%!#F9$!#7p%!sW&:!s5,Q2I!sW2u!wA&!sR,!s5'!sk/!sY/2k!sv-!sc-S3T!#6v%!sr,@!tF?<!uK1!s5'!wk&!sO->!sO-!sg/:!sg1:!sg6!sR&g0196S3U!sW1U!sW?97IS3V!sW1V!tq82cg009[Q1KO1S3WO1S3XQ!sa22k!s8&VO1Q3XO2g0=98S3YQ3W!x4$S3Z!#ZB+9!sY&1eQ1e!uv,g09k_S3[!vJ-!wF-O2g014bS3\!xu,!wU,O2Q!s?/T!~{%[O!#\t+g0=;3S3]!t%'1uO3g06kbS3^!{-'6!u9&g00MP!ug&_!#4H$!u&$1e!z[&W!#:}%!#P{$3`!#_s$2!}]2E!sQ'3`O3S3a!xO21eg00[=!t6&bQ3aO2S3c!wS&cQ1X!y?/!uQ&!#84&YI!s^&dQ3cO3S3eO!zR%e!zK&!s$%!#kD-Q10!#u@$<GS3fg01E^S3gQ!#6$$V!v~$:iS3hf0!#>l$OQ!v8,Cf1O1!#5S%W!#EE%!sD,>!sD%>!sD-!ub61<_!u&$Q3Cf2!vW%i!uc&i!#9b'j!s]-!xU+!sU%!}%%f2!|~+S3k!s:$!tF$X!tP$!sP%!up3i253st!#n'$5O2!s$9!t~0!xU%VO!#4A/V!#4ACVO!#4A/V!#4A>!sR,!s5'!sk/O!#4A6V!{y+!sJ$S3l!{j&!sr,@!tF?<!uK1!s5'!#4A9VO!#4A8!sg,:!sg6!sR+U!sR1U!sR?V!sR1V!tg8!#3}'!sO+!#3}'W!#3}%Q!#3mB!v`$[!uq-!vm-!#3J1@!s?;lO!#3c3Q!#3^$V!#>4&!#3Y1!tm$!#3O7X!#3O0m!#3O=!{G$mO3S3n!v]21eQ3bQ3nO2S3o!va&o!#3E=Q3dQ3oO3S3!#gf%3p!#3;AQ3fQ!#31'WO2Q!#3+DX!#3+?X!#3+-!~S%!~'/Y!~'>!}|?!#D>=!#:O%2p+01Tp+01S!#D>$RO3f0!zI-!w]'O!~W-X!~WDYO!~W0Y!~W?!sR,!s5'!sk/O!~W7Y!zh+!sJ$S3q!z^&!sr,@!tF?<!sR-<!s5,!~W:!sO&!~W4!sg,:!sg6!~W1!sR,U!sR?V!sR1V!tg8!~W+!sO+!~W+Z!~WKY!~W/!vm2!~W7!s?7qO!~W;Y!~W:Z!~W<[!~W1r!~W>[O1Q3rO3S3sO!~W8sO2S3!#ou$Q3t!~WCtO3S3uO!yL%u!~WOZ!~WH[!~W@[!~WA\!~W[2!}N9Z!}N1Z!}N?Z!}N1Z!sk1O!}N7Z!y_+!sJ$S3v!yU&Z!}N1Z!}N?Z!}N1Z!}N<Z!}N:Z!}N1Z!}N?Z!}N1Z!}N?Z!}N1Z!}N<Z!}N4[!}NKZ!}N/!vm2!}N7!s?7vO!}N;Z!}N:[!}N<\!}N1w!}N>!zj$wO3S3xO!}N8xO2S3y!va&y!}NCyO3S3zO!yL%z!}NO[!}NH\!}N@\!}NA]!}NX!#<}=Zp+01Y!#<}$Xp+01W!#<}$V!#<}-!~%0\!~%1\!~%?]!~%1]!sk+]!~%<]!z:+!sJ$S3{!z0&]!~%1]!~%?]!~%1]!~%<]!~%:]!~%1]!~%?]!~%1]!~%?]!~%1]!~%<]!~%4^!~%K]!~%/!vm2!~%7!s?7{O!~%;]!~%:^!~%<_!~%1|!~%>_O1Q3|O3S3}O!~%8}O2S3~!va&~!~%C~O3S40O!yL$40!~%O^!~%H_!~%@_!~%A`!~%Y2!|s4^!|s1^!|s+^!|s<^!y++!sJ$S4!xz'^!|s1^!|s?^!|s1^!|s<^!|s:^!|s1^!|s?^!|s1^!|s?^!|s1^!|s<^!|s4_!|sK^!|s/!vm2!|s7!s?64!s8%!|s7^!|s:_!|s<`!|s042!|s>`O1Q42O3S43O!|s743O2S44!v8%44!|sB44O3S45O!|s%5!|sO_!|sH`!|s@`!|sAa!|sV!#;t=^p+01]!#;t$\p+01[!#;t$Z!#Qs18!ti'!}N-`!}N+`!}N<a!y_+a!x6%6!yU&a!}N1a!}N?a!}N1a!}N<a!}N:a!}N1a!}N?a!}N1a!}N?a!}N1a!}N<a!}N4b!}NKa!}N/!vm2!}N7!s?646O!}N;a!}N:b!}N<c!}N17!}N>cO1Q47O3S48O!}N88O2S49!v8%49!}NC9O3S4:O!}N%:!}NOb!}NHc!}N@c!}NAd!}NW2!|>4b!xO+b!v~%;!xE&b!|>1b!|>?b!|>1b!|><b!|>:b!|>1b!|>?b!|>1b!|>?b!|>1b!|><b!|>4c!|>Kb!|>/!vm2!|>7!s?64;O!|>;b!|>:c!|><d!|>1<!|>>dO1Q4<O3S4=O!|>8=O2S4>!v8%4>!|>C>O3S4?O!|>%?!|>Oc!|>Hd!|>@d!|>Ae!|>T!#:d=bp+01a!#:d$`p+01_!#:d$^!#:d,!|q+d!y&+d!tm$!xu%d!|n1d!|n?e!|n1e!|n<e!|n:e!|n1e!|n?e!|n1e!|n?e!|n1e!|n<e!|n4f!|nKe!|n/e!vj+e!|n;!s?6!wQ+!se4!}+:e!}+:f!}+<g!}+1@!}+>gO1Q4@O3S4AO!}+8AO2S4B!vN%4B!}+CBO3S4CO!}+%C!}+Of!}+Hg!}+@g!}+Ah!}+U!{e5f!{e1f!{e<f!{e:f!{e1f!{e?f!{e1f!{e?f!{e1f!{e<f!{e4g!{eKf!{e/f!z~+f!{e;f!{e>!se4!{e:f!{e:g!{e<h!{e1D!{e>hO1Q4DO3S4EO!{e8EO2S4F!vN%4F!{eCFO3S4GO!{e%G!{eOg!{eHh!{e@h!{eAi!{eR!#9i=fp+01e!#9i$dp+01c!#9i$b!#MO1<!te'!|@-h!|@<i!|@:i!|@1i!|@?i!|@1i!|@?i!|@1i!|@<i!|@4j!|@Ki!|@/i!{Y+i!|@;i!|@>!se4!|@:i!|@:j!|@<k!|@1H!|@>kO1Q4HO3S4IO!|@8IO2S4J!vN%4J!|@CJO3S4KO!|@%K!|@Oj!|@Hk!|@@k!|@Al!|@S!{72j!{7:j!{71j!{7?j!{71j!{7?j!{71j!{7<j!{74k!{7Kj!{7/j!zP+j!{7;j!{7>!se4!{7:j!{7:k!{7<l!{71L!{7>lO1Q4LO3S4M!{79MO2S4!$Nk%4N!{7CNO3S4O!{7&O!{7Ok!{7Hl!{7@l!{7Am!{7P!#8O=jp+01i!#8O$hp+01g!#8O$f!#8O$!{j-l!{j:m!{j1m!{j?m!{j1m!{j?m!{j1m!{j<m!{j4n!{jKm!{j/m!{'+m!{j;m!{j>!se4!{j:m!{j:n!{j<o!{j1P!{j>oO1Q4PO3S4Q!{j9QO2S4!$R0%4R!{jCRO3S4S!{j&S!{jOn!{jHo!{j@o!{j@20!{jQ!zx5n!zx1n!zx?n!zx1n!zx?n!zx1n!zx<n!zx4o!zxKn!zx/n!z9+n!zx;n!zx>!se4!zx:n!zx:o!zx;!wi$!zx-T!zx=!sQ$4TO3S4U!zx9UO2S4V!zx&V!zxCVO3S4W!zx&W!zxOo!zxG20!zx?!sD'!zx;1!zxN!#7b=np+01m!#7b$lp+01k!#7b$j!#I31:!ta'!{S,!w5$!{S;21!{S0!t}$!{S;!sR-V!sR6!{S,!sO,!{S'22!{SJ!vN%!{S&!s3%8!sx+!{S6!s?7!{S'!se5!{S9!sN$!{S6!u'%!{S83!{S1X!{S>3O1Q4XO3S4Y!{S9YO2S4Z!{S&Z!{SCZO3S4[!{S&[!{SN22!{SH3!{S@3!{SA4!{SO!zJ52!zJ12!zJ?2!zJ12!zJ<2!zJ43!zJK2!zJ/2!yc+2!zJ;2!zJ>!se4!zJ:2!zJ:3!zJ<4!zJ1\!zJ>4O1Q4\O3S4]!zJ9]O2S4^!zJ&^!zJC^O3S4_!zJ&_!zJO3!zJH4!zJ@4!zJA5!zJL!#6u<22p!~}$!s,$0!#9$$!#<5%!#6u0U!t_'!z}-4!z}?5!z}15!z}<5!z}46!z}K5!z}/5!z>+5!z};5!z}>!se4!z}:5!z}:6!z}<7!z}1!$f~=!sQ$4`O3S4a!z}9aO2S4b!z}&b!z}CbO3S4!%CT%4c!z}O6!z}H7!z}@7!z}A8!z}M!yt56!yt16!yt<6!yt47!ytK6!yt/6!y5+6!yt;6!yt>!se4!yt:6!yt:7!yt<8!yt1d!yt>8O1Q4dO3S4e!yt9eO2S4f!yt&f!ytCfO3S4g!yt&g!ytO7!ytH8!yt@8!ytA9!ytJ!#5q=!~u&2p+024p+023O!#;/%!#5q0V!t]'!zO-8!zO<9!zO4:!zOK9!zO/9!yh+9!zO;9!zO>!se4!zO:9!zO::!zO<;!zO1h!zO>;O1Q4hO3S4i!zO9iO2S4j!zO&j!zOCjO3S4k!zO&k!zOO:!zOH;!zO@;!zOA<!zOK!yF2:!yF4;!yFK:!yF/:!x_+:!yF;:!yF>!se4!yF::!yF:;!yF<<!yF1l!yF><O1Q4lO3S4m!yF9mO2S4n!yF&n!yFCnO3S4o!yF&o!yFO;!yFH<!yF@<!yFA=!yFH!#4m=:p!}u$2p+02!x#$7!#4m$6!#d;&!yy+<!yy4=!yyK=!yy/=!y:+=!yy;=!yy>!se4!yy:=!yy:>!yy<?!yy1p!yy>?O1Q4pO3S4q!yy9qO2S4r!yy&r!yyCrO3S4!%eR%4s!yyO>!yyH?!yy@?!yyA@!yyI!xg8>!xg/>!x$+>!xg;>!xg>!se4!xg:>!xg:?!xg<@!xg1t!xg>@O1Q4tO3S4u!xg9uO2S4v!xg&v!xgCvO3S4w!xg&w!xgO?!xgH@!xg@@!xgAA!xgF!#3`=!~X&2p+02!xn$;!#3`$:!#3`$!yB4@!yB/@!x[+@!yB;@!yB>!se4!yB:A!yB:B!yB<C!yB1x!yB>CO1Q4xO3S4y!yB9yO2S4z!yB&z!yBCzO3S4{!yB&{!yBOB!yBHC!yB@C!yBAD!yBG!wC2B!wC:C!wC<D!wC1!$eU=!sQ$4|O3S4!$eU84}O2S4!$eU%4!$eUB4~O3S5!$eU%5!$eUN2C!wCHD!wC@D!wCAE!wCD!}]>Bp!{n$!}]$!|f$?!}]%>!%}Y$!wv-D!wv:E!wv<F!wv051!wv>FO1Q51O3S52!wv852O2S53!wv%53!wvB53O3S54!wv&4!wvOF!wvHG!wv@G!wvAH!wvDg02[AS55!t$$!&9k$!vZ%1!uH$!%kB'!#Bg%GO!#By2HO1!%kh,2f1!t4'i261zpB0126f9g099:S56!sN&g0=<d!sZ'6!t77F!t74G!t71Q!ss+!t?'g077_S57!uA$!#7j2!u/%12!#8]5!vC$!#8]&!s3$8!s0&O!xy$8f0!#8K9!sS2S59O2S5:!#8Q%!ur&6!%]N-!tV%S5;g0=>YS5<!s=-!v$$!tl4G!tl/G!t?+!sn$O2Q5;!tj:!sQ4!#:7&!v?%5:!v'9I!t=/I!sj+!%`'%!uA0!s:&!v<$!uf-0!sK&!v'%=Q5<Q59!uS158!so0!w0&Q5=!sp&g0=?=!t1$flf@f2O4!}^1H!|P&IO2S5!$WR%5>Q1OQ2>O1S5?!}h/uQ1M!sV/@!sV&@!#X_%!~c3!t''JO2S5A!sS&AQ!s{<!sN$!$Ny%5B!#Y\&!#5]<J!tX&!up$!wf%!ww$F!#Ze0!tV+LO2S5C!t-&C!tV=MO2S5D!sN&D!tV&g01EDS5E!x[$!y1'N!xE+N!zL%FO!&$V&1o!sG'5FO3p-0!s;$!s%&g030ES5Gg02OmS5Hg05>8S5Ig05>dS5J!&'v$?MS5K!sT%;GS5LQ!s%'g03;fS5MO1O1S5NO1S5OO1S5PO2S5QQ!sf$Q!sa$Q5OO2S5R!s:1NO2S5S!s4'!ue$TO3O3S5UO3g05A@S5VO2S5WQ5GQ5HQ5IQ!tc'@6S5X!s1&_!v'$X!#8{'YQ5QO3S5Z!t=1LQ!ty$2S5[Q5TO3S5\O3Q5VO2Q1jQ5HO1O3O3Q13!s2$g05AlS5]!sa$!s+3g02PYS5^Q12f2O2S5_f4g02^HS5`Q12O1O4f4Q!s2+S5af4!sl1!sa$4O2S5b!sP/!s\1cO4f1!tL5!sd&3O2S5d!sd=e!s51fO4g02Q7S5g!s:$g02QUS5hg02R9S5i!s;'RdS5jg02SCS5kQ5kg02ScS5lg02TCS5mQ!sQ&Q5jQ!sG$Q!sB%gS5n!v9%V\S5oQ12Q1<O2S5pg05BJS5qg03<ES5r!u9$!sG%?O2S5s!s4&2qO2S5tO3S5u!t{$W?S5vO7Q1CQ5kO1Q5h!tK93EnS5w!sB7Q!t~9Q!ty$Q5ug02V5S5x!t^'RO2S5yO4Q!tF$!scAyQ5xg02URS5z!u5$IO2S5{!sc&!u,DQ!u$9g03LES5|!sB7f6O6S5}!tfBtQ5xQ5s!tV6!vAW!uQ$1uO2S5~!t#$p!t#&S60!saBp!sV$!v/'S61O7S62O8O8O8g02XB!sc,lO2S63g02Xdf0f2Q5EQ1NQ1\!#4v%Ng02Z6f0f2O2Q1\O3dg02Zb!ti%f1O3O4S64i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#;;$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__p!s^%>!#6Q1!#6u$f0Q2kf1!~z$65O!%kG&2kf!}m%66f!#E8$f!#E7$S67O2Q29f6!s:$f3!#8a/!sY%8Q2:f3!#Ef%S69!#D%1!#D/&:!s+$;!s+$<!s+$=!s+$>!$E7+8p+02!%kX$!#=F$P!#96'!s0$6!s0'!#93$PO1f1f[f_O8i2?7__arith!vb$?!#:U,!sR$!%lj&!s5,!u#&Q55!%c=$A:S6:!#?u%PO1!#>v&!tb,S6;O!&CQ-:f0!sU&Q!#?=$!#?}$g0=AWS6<!sd0!#7o&!#7k&!#5V&Q!#5J%!zoB~g03FRS6=!{]&2mO2!z|+>Q63Q64!ys%!yg%!y^%Q2<Q1u!sS$S6?f0!v8%S6@!y1'!tb3^Q12f!u`$A!tg,!#3&NQ60Q!#3$93O6S6B!~S-60O8!u0;!{`%!{-%S6C!t~&!w>$f!x6'u!tx%D!yy4>S6E!#ff%8!wd&!yQ&!wn$!s<,f`O3!v2'FO4!vM&6;O2g077DS6G!yY&!y-+Q!y-2!sw$S6HO2S6!&F3%6I!y'/g0=B?!sc-6HQ6CQ!tn%!$_#%2RO!#v0$!s5,fY!tg'!wm7!wcF!ycAQ6=!#6+-J!wY,J!wYC!wM$<!&Qi%!s0&1!#OT,1!{|$!vA/RO!#Nj'!w0%KO4g0=B`!v41!s3-KQ!|K&@!wz,6?!#3&&@!s{+!{E'!#IV,S!}?'!#Rm,!s^%!{k%Lg0=CLS6Mg0=ChS6N!sa,!%wM%pB0000i2@2Ha!ui$@Q6LQ6M!sm'l!sX0O2S6O!uu0@g0=DLS6!&H4,!sa%!&I~-u!&HL$6Q!s4'W!u&2!uw%1I!up/!s4$!ui&n!sV3!tq$!uE%1I!u>,!u87n!t~1Q!#4X-V!w32!s;$W!w35!s>$X!w36!tW/!sL%Y!vv/!vp=!sR'!sx0!tm,!#Jp'X!#8`'!tM&!t|,!sJ+!%\f'!sw'!u30!sM+!%Re'2!%RL%!uB>!s[+[!s[+[!xm%R!uTF6R!uM5!&Pw$!y6/1pO2Q!y&,R!t]1p-!s%&!#=k0!s%=!#K`26[ZS6S!s@$!#KC1LQ5PO1S6TO1S6UO2Q5ZO3S6V!sI1!s%76U!&1l/6W!s1&2S6XO3!t7&!tC%6VQ5T!s:2!tW/6TO2!#M5$6Y!sP4g06\C!uN$!&4[x!s%/3I!uJ/!s$Z2S6Z!uo'X!u~1X!ug'WO2S6[O3Q6[O3O3!vN3XQ6YO3!s4'!st/T!sU%!s$'!#P81!#=e+!#P18!s+'!#?g$f=!#>5%:O2O4f=!#Nr,!s2/!sn>!sd$=O2!sV07!sn:=!tL24!sl08!sl1!s$%f1!u:D6!sf&;!u:7!sP03!ut:<O2!t<&=!sH5!s605!u$09!u$7O4!#=7C!s=96>!#NYC!#=pA!#P?+PQ2!}I$\O2S6]!#>''^!t0,!#>cE!sq%!&Tr%2S6_!sn+`O8O8!t|C6`!#PyX!u]N!&Mx$?!}''a!#S$'!#E\8?O6!#R^E!tL?6aQ5qQ!#V&/{O2S6bQ6]O3S6c!tP'!upY!#Gg<@!u1H!vnV6c!yM01;!&CB$6dO1!#K+'!tc;A!tc^6^!tfB]Q5xQ6b!#W^L!yL@!#Zh$2O2Q5qQ!{x+!szf1;Q1zO1!t#&b!xna!{`G!#[MK!#P>+Z!x8+!uict!{e$y!v]fg02W_S6e!s}$!#Zl$O!~/'!s%+!&Y>-!s%%@O1S6f!#<f8S6gO!ss'2TO2O3!{A-`O2S6h!xfg!u&%6h!t8'5!t812H!|F,!#7va!#7'+r!sz6!sc@pQ5xg05hQ!tz$_Q5pO3!xr'8!s$=!#TAE;!#\k$!#\c&A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__x8!s4$Di2E4__x!s~%Ei2F5__x1!#Gj$Fi2G!s5$!#]a$Gi2H!s5$!#YX$Hi2I!s5$!#^C$I!s+$>i2J4__p!sI%Ji2K4__p!sH%K!#GbS!#Jr&f;!#RD'3!#Pe2!s<$2O2S6i!#^O+>O2f?!#oJ&f?Q2kf;f=O!&w1'Q1uf4O2S6jfB!#_/'2kf=f?O2f@O2fD!#_F-@O2Q2:f@f>!#rI$!s|$@fA!&IJ&f?f@O3S6k!sY,?!u$$f?!~R%2Q6k!s?$eQ6g!{y$f>!#K8%ef?!zx$!t3%<!sb+:f>Q2yf?!tB%!#KI/!s+m!#aE<A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$>!s+$J!s+$K!#[C%@p+02!%tn&!#Ye+\!#Ye&2!#aC&!sJ+!s5,!sc,!#OS$\O1!&ZY$2[p+02ZQ2qO!&]A%!sB51_O3S6l!',4&Y!',B%2zc!#OZ$!#RP,!%vl$!tg+f5f;f<f=fcfgfkp!&]h&Gp!%wq&[p+01_p!%O@&bON!#YM$i2L7__sat16!s7$Li2M!s7&!}|%Mi2N!s7&!~/%Ni2O!s7&9!s7$Oi2P!s7%2!#a`$Pi2Q!s7&1!s7$Qi2R!s7&!#Zl$Ri2S!s7&!#]F$Si2T!s7&!#3I$Ti2U!s7&5!s7$UO5O4i2V1H!s5$V!#~A+!#fj/O2g0=E=!sA7Q6FO3!&QQ%:Q1ug0;ZfS6m!s`+Q2:Q!s5+!sh,!#hl$neQ6ng0;b3S6o!x_&QO1!#b4$!$0G/!wm%!sH+O2S6!#Z^%6p!&VT%Q6o!#]#+!#3e2!#T-%W!#NXBa!#v#/!sC+e!#w?2!#MH+b!#vO0!#K7G!#H6bsO2S6q!#Iu'rQ5}!#<3bqQ5qQ5u!#Af~u!#rw/Q61!#hN-2!#;7X!#9e$S6s!x_329Q68f4!#7N'4Q66!#pp-3!#8H$tf2!#6e$!#w?%6uO2Q!#pDTS6v!#pG%!z`$S!#4r0S!|@+S!#it'S!#5-'SO1f3f4f^O!ub%?!{c:!#eC,S6!$Ha%6w!{c-2k!sx,!tH,O2S6x!{u:!#\}%Q5QQ!$$t+!sB,U!$%,;!{s82Q!$#q&fO4S6y!{m}!#RY,z!{bf_!#PS,tQ5yO3S6!#z-+|!#OMw{!#{l1}!{v1!#3%]!u>%pQ6_O3S6~!t0'7!#|vA6~!#|v/!#En&!}GY!}D7D!}D-2Q6t!}D/4f5O2!}A$6u!#BQ,Q6t!{N&t!#xo%!}OS!}L/T!}L'!}B%T!}B+T!|>+T!}L+TO1f4f5f_!}LB6xO2S7!#;/%7!&iX&!$;t%!#:T%e!tO/k!t/,!s=,O2S72O2S73!#zs$!$6T$!~V/UO1O2f0O!#Gk$6g0=Ef!v{'lQ2mO1S74Q74!t+-73Q!$7h$1!vU&Q74O!w[+!#ye2!~%%_f!#{T'O4S75!#{YIpQ5q!#NG&_Q6~!#LK'!yUG!t`'!$%I%1ef1Q2kf0f!v5$6O2O3!xS/f0!vV&U!ws+!v;$!wm&8Q2y!#>m/!&j|$!s8%72O!w,$7g0=FC!sJ0Q72!#x\+:!t1-!#7o,UO1f5!#x\&!#6RBSQ!$8H5!#y-+!#5uC!#4#[6}!#5j070!~#m!wk%1!#<;-6tf1O2f!&,l%1uQ66!}^4!}XD!x6+!}X/!&n0'!s0$!xc6f6f`O!uD%?O5O6!|F&6OQ77O3!$Ao%Tp+02SO2!'Wi'!$K|$!#JC$U!sH$Q2!wa$!zB,!&~E&2!#pR$!}'&fzg02ccS7!$Br&!sd%O2Q2!zi$9g02eHS7:!t$2!tg+79!t$,!'A=$3!t\0V!s_$Q1r!t\1!~f/!#vg$!t_'|Q!tZ+!sb%O!#WC$S7;Q!tU%!sy-!tU,;!sy0W!sy%!tX0W!sb$Q1Q!tX11!'&]2!#w{&!t`+~!t`,!sj%O2Q1QO2S7<!t`&!t%-!t`,<!t%6!#yJ%!th2X!sj$Q1U!wx2<p!#y2%!tX&p+01A!t[,!s]%O2Q1UO2S7=!t[&!st-!t[,!#LX&Y!wg4Y!sZ$Q3H!tK2!sr$[!tK1C!tK,!s]%O2Q3HO2S7>!tK&!st-!tK,>!st&Z!tK4Z!sZ$!#RK$!tK/!#Qr'!tK-E!tK,!s]%O!$A/%7?!tK&!st-!tK,?!#|=,!tK'6l!t<0!}F$]!t<1G!t<,!#S|$O2Q1_O2S7@!t<&!#T;,!t<,@!#Tb+!ua2\!sZ$Q1@!ua23p+02^!tK1I!tK,!s]%O2Q1@O2S7A!tK&!st-!tK,A!st&]!tK4]!sZ$Q1?!tK2!tD+S7Bp+01K!tG,!sY%O!$EA%7C!tG&!sp-!tG,C!'<;$!t@/^!sS$Q2!ym1!'=&%!tB'Dp+01M!tB,!s[%O!#ch$S7E!tB&!sr-!tB,E!'=v&!tD/_!sU$Q1`!#3t1|!tB,Fp+01O!tB,!sY%O!#f>%7G!tB&!sp-!tB,G!'?W$!t@/`!sS$Q20!t@2z!t@,Hp+01Q!t@,!sY%O2Q20O2S7I!t@&!sp-!t@,I!'A3$!t@/a!sS$Q1T!vx2!'Au$!tC'Jp+01S!tC,!s\%O2Q1TO2S7K!tC&!ss-!tC,K!'Bj'!tF/b!sV$Q1=!tF4g!tF-Lp+01U!tF,!s\%O2Q1=O2S7M!tF&!ss-!tF,M!'DL'!tF/c!sV$Q1!'j5%!w,1t!tH,Np+01W!tH,!s^%O2!s`+2S7O!tM&!sz3!tR,O!sz$!tO0d!sX$Q1Z!tJ2r!tJ,Pp+01Y!tJ,!sY%O2Q1ZO2S7Q!tE&!sp-!t@,Q!'Lj$!t@/e!sS$Q1f!t@2o!t@,Rp+01[!t@,!sY%O2Q1fO2S7S!t@&!sp-!t@,S!'NC$!t@/f!sS$Q1V!t@2!'O/&!tE'Tp+01]!tE,!s^%O2Q1VO2S7U!tE&!su-!tE,U!'O~,!tJ/g!sX$Q2K!#=/1O!tJ2Vp+01_!tJ,!s^%O2Q2KO2S7W!tJ&!su-!tJ,W!su,!tJ0h!sX$Q1>!un2g!tE,Xp+01a!tE,!sY%O2Q1>O2S7Y!tE&!sp-!tE,Y!'SD$!t@/i!sS$!z9$`O1S7!yl3e!tH,[p+01c!tH,!sa%O2Q7!yl$\!tH&!sx&7!yl0\!'T}$!tH/j!sS$Q1Y!t@2!'Uk+!tG']p+01e!tG,!s`%O2Q1YO2S7^!tG&!sw-!tG,^!'Vd/!tN/k!sZ$Q1!#>'11J!tG,_p+01g!tG,!sY%O2Q1qO2S7`!tG&!sp-!tG,`!'XD$!t@/l!sS$Q1R!t@2I!t@,ap+01i!t@,!sY%O!$Wx%7b!t@&!sp-!t@,b!'Yu$!t@/m!sS$Q1;Q1rO1S7c!tH2!$c%&o!#E6+p!}X$!tO+!sh%O2Q7cO2S7d!tO&!t#&7c!tO/d!sw,n!#E+3n!s]$Q1s!tQ2!$d|%30O2S7e!tT/f!tT,!sc%O!#eo%7f!tT&!sz-!tT,f!$ex+!uM$g0:ZXS7g!$fo,fJQ1k!u=,p+02kg02h[S7hQ1:!#|c$7i!$<,,;!#}:6;!s8I!s%$!#}Y$S7j!#}`8!s$;S7kg02i>S7lg02iZS7mQ7iQ7kO!'d'$:\@Q!u&&TO1S7nQ1O!$4x$7oQ7lQ7mQ7nQ7o!sU$S7pQ7hQ!sK%1qO1S7q!sK-q!sK$!sH&2Q!s@,2Q!se&rg0=Ffg0=HZg0=JNp!{^$!xT%36!x4%1!xL$!$k'21eQ28Q1dO2S7sQ1}fKQ5GQ16g00>]S7tQ1!sk%0g07ZkS7uQ7iQ2kf0Q78fK!#H#%vO2O2O4Q1kO3!$km$!y-&!yE$l!yR'!t_'8!t_?!tT0Q!tO-Q!tJ'!uH&1O1f0!tGIg067mS7w!ul,!+$6,!'{3,7xfJ!t860!#i;&30!#>]$yO2S7z!#TE$!u?%!zs3!ua&7y!|a/!u75!s}&1!#PX0g07[RS7{!sh$zQ7yg07[nQ7y!#~{2!#Yn2!$lm'X!s+$YQ5SO3!$BF%!$B<A_!#rP+!$?I2!s<3dO4S7|f3!#rX-S7}!#r[\!$7985O6S7~!#qrD!#f8/!#rhe!#g^'!#isZ}!#k:D!#iv,!#ipb!$1p$XQ2CO1S80O2Q5x!u:-!#ioB!$6Y'1O!si&1O2S82!#j&`>!s+$J!zn329f3!#i]$!{y%3Q!$f:%!$em$3f!$yS+:Q80!#iz%<Q6tQ81!#izO!$&f%f!$ei/!|v%!s8&!}s%!s8%!s2+!sN,!#3k,QfRp+01A!#j,+O4!~Z,fQO6Q!#:c,7xfJ!#4k5!sV+!#4\%S83!#3927hQ!#:y>!#;6:!s2-6\!#:Q>!s$/S84!#9=&iQ84!#:S%61e!#9~,sO1S85!#9d+85!#9d$86!#:%&L!#:%,L!#:C%pg0=LBg0=N6g0=Oj!#:%-!#IN%Q!#:#97xQ1dO2!#8N71a!#6=%3\f0Q2P!wz-2NO!%2]$4!w><1!w>-7!#:B@!#8t7!#8z'6O1S88O1S89!vi,:fJ!tn/!u]+!tt+0!tt-S8;g0;ZIS8<!#kr-!#9Q%8=O1S8>Q!y46{Q12Q8;Q8>g0=Q^!#9t-!$e2V62!$#h/!~?AS8?Q1!$mG/!$n3%29Q6DQ2:f1!#tT2!s\$@f!wH-fQ!#nh'2O4!|B/!v`$!x_58>O4Q83O3S8A!|;U!#D&1!sG'!#CoFS8B!|+-B!|+&9eW!|+-<O1!{d,!#PC&!|-%C!sM-QO1S8D!|S-D!|6&rg0=SPg0=UDg0=W8!|6/3<p!#C9@8:!#C9$8E!|;9!$RH$!zP'[Q2Pf0Q2EO2Q2PQ7v!|A>1aQ!zW21!zW%FO1S8GO4Q87O3S8H!#Cpd!u3M!v/&!~K$!u;%f0!u:/!t\C!#D$9!}z/IfJ!tH>0!tH,!uK-!~1,J!$7O$!s<$!zj6!}q%J!$8r'!#E$2g0=Xl!sA7!~9Y!$TA=!#ziA!$N#+A!$N#7!t#_!#?:/!$qTE!'n<,A!#3r-<f1!#>L21!$zb+31O1fx!#3o&!$GW5!$1v5!#Gc'\!$beW_!#G1-!s2<1Q!#GI]6rQ7~!$:Fh!$/J$s!$M]-!#|[Z0!$3GH!#IlO7O6S8K!yfBs!#Il;!{`fNO!#F{2!#F}[B!$Ns9!$LS'2O2S8Lf3!#G8,2kf2f1!$N$&8Lf6!{a$f8Q!%-A%Q6jQ2<f4!#4,%!#G97!#G?C!s+$!$K#%!#:l&!#Fp'!#GJ$!#G15O!$K3+!#73$IO2S8M!#Gf-!#R84!#Gf'p+01EO:!#>A%4O!'rK&!#69,JO3eg06:C!#8s+I!#>Y5!#7N%!s_+O4Q8AO3S8N!#>eE;!#>e<!#>n1!s%+s!#>k>!s$1S8O!#>y,O!#>y%2j=S8PQ8C!s%$6g0=Zag0=\Ug0=^I!#>9$!#EO:PQ!#EG$Q!t1,R!#:K,1e!v_/>O2Q2k!s8/=O2S8SQ!v951!$4{7!$4fJ6~!$4f+5pg0=`=!s=$_O2!$4p[Q76Q1ef0Q8<f1!$'s&!$4l/8F!uQ&!sE$!y`%g02g2!yF,R!yF=8SO4Q8NO3S8T!y?L!y&/!yK'23!xo?U!xo-U!#Ct$8P!#DA,ZO1S8V!#DA,V!#`n-1O!+;i$8W!sH-W!sH+1:!sE&XQ1u!sH&!s2$!z$&=``g0=bTg0=dHp!#N:-!$-u+!#K2&YQ!#E5:R!#NG=z!wj%1u!#Dm7!w1&!zB+1O1Q8FO2S8Z!sT=!xB,!#CR%3S8[!#E7F!u9;!#Ck-!|F+!uE:f0O4Q!t=Bg0=f<g0503S8\!%&^,!vl'!#O&0]O2S8^O1S8_!tp$i!}C+Y!s0$Q1}!zc6zQ8YO4Q8TO3S8`O2S8a!#b6;8^!|C,!xG/!{}$S8bQ2yQ8Ff0!$3d,Kg03=SS8cQ8_O1S8dg0=h8Q8^!%;K9!#E=[!#]EE!#ME'S8e!$IC08fQ!%;cW!%;`,!#:o'f0!%6o$Q!%;b6!#;A$!x821!x8+!vg$O2S8gQ3KO2Q8gfMO!$@L%O2S8hO6g03<hg04oYS8i!%Qs&Q8!&Cr%!tR&g05;jS8jQ1uQ8^O2S8kO2g03>3g03AHS8l!x=$iQ8cQ2:g05<G!sq+!#=-&!$E`%!vR,mQ8_Q8kg03@c!se$!$3m$2Q8\Q12f0i2W1x!v6$WQ8!sH%j!%:I%!s<%g05<iQ8^Q8^!t+&8^O2O<O<g05=V!t{'Q2!+1A$<!s7+!z0%8kQ8^O3!#`8+^!~l$!sD,1uO!%GG$!uo&gO2Q12!#H[Cg0=hV!s=$!#i<1R!#i<%!%0C0T!#iU0!sA/SQ5[!s:+!s4&!#IRK!%&A9!s66_!%'`2!sQ<7|!$]vGg03Ka!|{m!$q-,3HO2S8n!#g=G!$KZ$!sS+O7!tLX8n!~9$!#hX'7~!%Sz\!t8BeQ5x!t~,!#K\_!t6E!vn%6d!$tv+8K!t>-8f!#JQx!}A$6i!#sS&f2!}7,f!%UV$!%QK0!#5Z%3O2S8o!$K%$9Q8of7O2Q8o!#JN^!#[c-3!#4@$!$go$!#6P53!#6P'3!#6P&q!sR%!u>%!%s|%8qQ8pf1f2fOfQO!$l6$?i2X2z!#6r$Xi2Y2H!s2%YO4!#;L/2:f0Q8bO!%Q,+i?Q2mQ8]!#=6,!%OR+!#Fq@!#R_Pz!#Q|:4!%+}0!#GoB!#rm-!yOM!$Pp,!$[k$!$ef$Q65!%KQ2!xD->f0Q!#Np0!#;@&fQO!tD%?O5Q8dQ8h!#A;$jQ6GQ2^Q8aQ1kO2S8rQ!%~''1F!s=%!+a[+S8s!sE7!+ac&S8t!sE7!+ak1S8u!sL7!+as&S8v!sE7!+a{&S8w!sE7!+b'/S8x!sJ7!+b3/S8y!sJ7!+b;&S8z!sB4!+b@&S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2Q6G!sj4sO3Q2tO3S94!tM7!+]s,S95!sH7!+]{,S96!sH7!+^'&S97!sE7!+^0&S98!sE7!+^2+S9!sD5!+^1&S9:O2S9;O2S9<O2S9=O2S9>!%\W&Q1FfJQ8`Q1!$AR&S9?Q7N!#Kt&t!s2$!%pT$tO2Q78fJ!sR+2S9@f;!$2x'19!s+$2g04kPS9A!s}/2f0Q9@i2Z1en10112W00021012Z0!$C^$e!sl&9?!s5&78!uB$!t:,BQ7:!t{2!tJ4Q9AQ1k!tE1B!t@41!t1&94eQ6GQ95Q9>!v-3=O3S9CQ7L!s?%!x[%!s5$E!s5+!v/+!vs$Df<!t^8!st%!tY$D!us5!y\'!uv+C!s8,!uy&!t+$E!ut,=!uo>!t7&E!uj5!s},95!um%6Q9=!um3TO3S9FQ7J!um,tp!s5$!um't!um,TO2S9Gf=!um<T!t\%G!um9t!um/F!s8,!um&!t+$H!um,T!um>!t7&H!um9!s}%96!um%7Q9<!um220O3S9IQ7H!{_'z!s2$!{_%z!ug'20O2S9Jf>!ug;20!tV%J!{K7z!ud-!$OO$!ua'!s~%K!ua+!$O{/!ua2!t1'K!{<7!sz$97!u^%8Q9;!xM3`O3S9LQ7F!u^'|!s2$!u^%|!xG+`O2S9Mf?!xG<`!tS%M!u^7|!u^-L!s5&!xA&!s~$N!xA,`!xA>!t1&N!u^7!sz$98!u^%9Q9:!x>3HO3S9OQ7D!{,'2pb!s4$E!s4'!xB+HO2S9Pf@!xB<H!tW%P!{'72pb!ud-O!s7+!xF&!t&$Q!xF,H!xF>!t5&Q!{%7!s|&99e!x?3?O3S9RQ7B!s?&31!s2$!x?$31!x?+?O2S9SfA!x?<?!tL%S!x?631!uY-R!s5&!x?&!s~$T!x?,?!x?>!t1&T!x?6!sz%9:e!%Qj+O4Q8r!xO$8sQ93!un3RO3S9UQ7a!s?'I!s2$!#TR$I!un+RO2S9Vf2!un<R!tc%V!un61I!un-U!s5&!un&!s~$W!un,R!un>!t1&W!un6!sz%8s!s&%6GQ8tQ9!#=13qO3S9XQ7_!s?'J!s2$!ub%J!ub+qO2S9Yf3!ub<q!tW%Y!ub7J!ub-X!s5&!ub&!s~$Z!ub,q!ub>!t1&Z!ub7!sz$8t!s&%6GQ8uQ91!ub3YO3S9[Q7]!#4O&!&:}'7]!#4V&!&:j,!up%YO2S9\f4!up<Y!te%\!#4]6!#Fn+!uw+[!s<1!u~&!t4$]!u~,Y!u~>!t?&]!#4k6!t%/8u!s&%6GQ8vQ90!v,27ZO3S9^Q7[!v,'e!s2$!u~%e!uw'7ZO2S9_f5!uw;7Z!t^%_!uw7e!up-^!s5&!ui%!s~%`!ui+!$Vr/!ui2!t1'`!ui7!sz$8v!s&%6GQ8wQ8~!xi3>O3S9aQ7X!ub'g!s2$!ub%g!x[+>O2S9bf6!x[<>!tW%b!ub7g!ub-a!s5&!xM&!s~$c!xM,>!xM>!t1&c!ub7!sz$8w!s&%6GQ8xQ8}!#:>2KO3S9dQ7V!s?'!$49&VQ8m!#:7%KO2S9ef7!#:7;K!tT%!#Gx6!#Mx'!ud+d!s:/!#:=%!t0$f!#:=+K!#:==!t;&f!~87!t#,8x!s&%6GQ8yQ8|!xR3VO3S9gQ7T!xR'!$<R%7T!xW'!&9U&!x\&VO2S9hf8!x\<V!tf%h!x\7X!u{3g!s:/!xf&!t0$i!xf,V!xf>!t;&i!xf7!t#,8y!s&%6GQ8zQ8{!u{3fO3S9jQ7R!u{'o!s2$!uv%o!uq+fO2S9kf9!uq<f!t\%k!uq7o!ul-j!s5&!ug&!s~$l!ug,f!ug>!t1&l!ug7!sz$8z!s&%!uY2ZO3S9mQ7P!uY'r!s2$!uY%r!uY+ZO2S9nf:!uY<!#3[%n!uY7r!uY-m!s5&!uY&!s~$o!uY,!#4f=!t1'o!uY7!sz$8{!s&$!#@%-!#@/%1D!t<$kO2e!#VA532O3!$wI$30!#S`$p!#Tv5!,,;+!sL'q!sL7!,,='!sL'!#[E6!,,?+!sL'!#[L6!,,A+!sL'!#[S6!,,C8!#vZ$O2S9uO3S9!#[G63?O3Q8YO3S9w!sB4!,,8-!sr$1S9xO3S9yO2S9zO2S9{O2S9|O2S9}O2S9~!#WQ4@O3S:!#_Z$8!$Z1$!w+%1O!$iK+:!#?@&!wG+Q:!#qz&!wZ,!zF'@O2S:2fB!zF<@!y;$:2!zF6!xP-!zM':!s<2!zT&!t4$3!zT,@!zT>!t?&3!zT6!t%09p!#Ls$qQ9!#<?3_O3S:4!vF06!vF45!vF'!$^b':5!vF'6!vF3_O2S:6fC!vF<_!u,%6!vF76!vF54!s<1!vF&!t4$7!vF,_!vF>!t?&7!vF7!t%/9q!vF%rQ9!#<{3qO3S:8!vF08!vF49!vF'!$C[':9!vF'8!vF22qO2S::fD!#=Q;!#GN$::!vF78!vF58!s<1!#=U%!t4$;!#=U+!#Hg=!t?';!vF7!t%/9!#N2$9sQ9!#=S23HO3S:<!vF0:!vF4!#\@&!#45'Q:=!vF':!vF23HO2S:>fE!vF;3!#Rs$:>!vF7:!vF5<!s<1!vF%!t4%?!vF+3!#T4=!t?'?!vF7!t%/9!#Nn$9tQ9!#=v3UO3S:@!vF0<!vF4A!vF'!$JM':A!vF'<!vF21UO2S:BfF!}-<U!u,%B!vF7<!vF5@!s<1!}-&!t4$C!}-,U!}->!t?&C!vF7!t%/9!#OR$9vQ9z!vF3QO3S:D!vF/!#9f4!$+0%!vV,E!sl&9uQ:E!vO&9u!vH+QO2S:FfG!vH<Q!u/%F!vH69u!vA-D!s5&!v:&!s~$G!v:,Q!v:>!t1&!#c|41!sz&9!#Lt$9wQ9y!v33rO3S:H!v3/8!%5Y+:I!sU&8YQ:I!ut&8YO2S:J!uw&rO2S:KfH!uw<r!tl%!#av40Q8Y!uw-H!s5&!uw&!s~$L!uw,r!uw>!t1&L!uw6!sz%9w!#D`221O3S:M!un/!#>f'!$8G$!uz+!#n[&9xQ:!#n[&9x!#6z'1O2S:OfI!#6z;!#m,$:O!xp7x!uw-M!s5&!#6l%!s~$P!#6l+!#n==!t1'P!xp7!sz$9y!#D~1Q1E!|D$!#A_$O3!#Gx3zO3S:QQ:IQ:J!xH:z!tD$!xu%zO2!xOCQ!xO1zO2S:R!xO,z!xO>!t8%:R!xO<!s]&!#C~%g026N!#DD%!uO4aO3S:SQ!xg-8G!$>^+!{H%>!$4E'!uj3a!uj-a!uj9>!uj-S!s5&!uj&aO2S:!#cE,a!uj>!t8%:!#cE6!t1/!uj->CO3!sB&!uj2!&41%3S:U!uo0Z!uo3S!uo<;!#u8+!ut%!s7'!uy7S!uy-U!s5&!uy&!&5d':V!u~,;!#v^B!tL-:V!v07S!v071_2O3!sB&!v02sO3S:W!v'/!%-8'!%OU,S:!#[c&7eQ:!#[c&7!#^G'1sO2S:Yf0!#5T;s!u&%!#d267!#^G,:W!s5&!vD&!s~$!#d2,s!v:>!t1&!#d26!t1/!#M''1GO3!s@&!#BO10O3S:[!v30o!#?/1!uy&!$F7,!uo930!yA,30!y<8!sj,!u},[!s<1!#B/%0O2S:\!#B/+!#t]=!tF&:!#eQ41!t?7!v3,mO3!sG1!v:17cO3S:]!v:0M!yG7^!s_'M!%4w,:_Q:!$Aj&:_!#du'cO2S:`f1!yT;7c!uC%!#cj40Q:_!vU-]!s5&!vN%!s~%a!vN+!%7</!vN2!t1'a!vN6!t1/!vG,LO3!s@%fPfs!%`O-!$Nx+!#EU+2!s<,fP!$G0&fWfSfRp!%Fg'p+01L!-4^/l!#:=%3!-4J1n!wi&4O1O3Q1pQ1^p+032!-44%tQ1!-31&!-2x<1?1S:bQ12Q3Dg0;\XS:cQ1!,PR$DO2S:d!$M2/7!#4[$eg0;^IS:fg0;`?S:!'+J%37O2!$:x/7!uk-7O!'++%!s<$4Q7t!tO$;V!$9,%:e!$OK%7!%zf%3O2!$6;$i!-?+$f4f3f2f1Q55Q3DQ!u+'Q:cQ:dg0=ifS:hp+038O1Q:fQ!td+8O2S:ig0=kZS:j!sH'!$m^'8!$_O'!'V<$!ts%8!ts,!t3$!t$+!ts%8!ts'S:kQ3D!v~,7!v~/f0O2O6i2[1!&[F$!#m_'!vq-!tC%12!si:!u^2f0!uQ09O2S:lg00f8S:m!#i?'!wD%!'X2$!u^+!'Vj'!s?%S:n!ua&9!ua0f0!uY&9!wN0!#5F%!u5-!t3%!u5Q!up0!tU&o!uH$lf0Q!t`:Q:o!ta=f0Q!uo4!tb$g0=mNS:p!s:,Q8?Q!$|<,9O1fY!$|<,6!so/!wb/:p!s5,Q6sQ!%|[/!vu$!%kj+!w+1!#XT%9!sw+!tB$fZ!$fD$!%/1+6!v\,6!v\1kO2O6eg00i\Q:iQ!z}-!zz5!zx,!zm87g0=oB!sld!t{=1w!}#,!u,$O8!&]b'!s+A12!s+%1OPQ1eQ8YQ1uO2g05i4Q8YO1O6Q!#Ml$OBO=OBO=Q!#Z~%!#TE$!s8$!#nf$!sC06fCO6OBi2\4LS1!&47$\i2]3LS!$GE$]i2^3LA!$DQ$^i2_3LT!sM%_i2`3LA!y4%`i2a3LT!#7W$ai2b3LT!$Cm$bi2c3LS!sM%ci2d3LS!sM%di2e3LS!sM%ei2f3LS!&4d$fi2g3LSP!s3$gi2h3LG!s3%hi2i3LT!s3%ii2j3LA!&6+$ji2k3LA!t%%ki2l3LA!t%%li2m3LA!t%%mi2n3LT!&7]$ni2o3LT!sg%oi2p3LA!s@%pi2q3LT!sZ%qi2r3LS!sM%ri2s3LS!uz%si2t3LT!uS%ti2u3LS!vI%ui2v1R!s1$vi2w2EQ!s2$wi2x2P!s2%xi2y2PF!s2$yi2z2PI!s2$zi2{3Hhd!s3${i2|3Hhb!s3$|i2}3E!s3&}i2~4Rval!y-$~i303RoppB0130f1f0O2n21110!s#$12!s/&!sa$Vi314Ff!&{G$3!uN$31i323Fwm!s3$2i335Fcont!sv$3i345Flook!s5$4!t,?012V!sL$1!sL'0!sL?2!srCi352Fw!sR$5!sxCi364Fmin!sT$6!sTE75Fused!sU$7!sUE85Fnex!v1%8!sUE95Fhuff!sU$9!sUE:5Fcurr!sU$:!sUE;5Fdr!x^&;!sUE<4Fle!v7%<!sTE=4Fsym!sT$=!sT?212V!+5A=!,P`%2p+01Rp+01Q!'}J$PO3ei3>2TL!t1$>i3?2C!s2%?i3@3HT!u}%@i3A3HC!s3%Ai3B3NX1!s3$Bi3C3NX!u#$3Ci3D5DROPR!s5$Di3E4LOW!s4%Ei3F2WK!s2$FO!''A$u!s+$!x7$2s!s+$!t1$2q!s+$!vr$2o!s+$n!sX&!v&$2!|y%!{k$2j!s+$i!s+$h!s+$g!sR&!x`$2e!s+$!yr$2c!s+$b!s+$!#@u$`!s+$_!s+$^i3G2HPpB013GO4i3H5Hret2!s7$Hi3I4Hre!z4%Ii3J5Hpro!wb%Ji3K5Hsp!~b%3Ki3L4Hs!&NS$3Li3M5Hz!sR'Mi3N3Hs!yG%Ni3O6Hpcei!s`%Oi3P3Hp!vm%Pi3Q4H!s{'Qi3R3Hp!u3$3Ri3S5Hro!sz&Si3T3Hnx!s3$Ti3U6Hbits!tN%Ui3V5!s6$!s5$Vi3W4HtyD!s4$Wi3X4HtyC!s4$Xi3Y7Hlens15!s7$Yi3Z7Hcode!ss&Zi3[6!s7%!s6$[i3\5Hof!sE&\i3]4Hof!sC%]i3^3Hw!}0%^i3_3Hc!s3%_i3`3Hl!s3%`fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!#G}0f0OIi3a4C_lfi3b4C_cfi3c4C_wfi3d5C_ofsi3e6!s/$2i3f7C_!u&$i3g8!s1&2i3h8C_!uc%i3i5C_tyCi3j!s/$Di3k6C_bitsi3l7!s0%2i3m4C_nxi3n6C_roomi3o4C_pbi3p5C_pali3q4C_p0i3r7C_!xH$i3s4C_spi3t6C_zromi3u5C_sp2i3v6C_s!s^$w6C_p!sC$x5C_reti3y6!s/$2n>0!s#0!~_'I113a13b13c13d13e13f13g13h13i13j13k13l13m13n13o13p13q13r13s13t13u13v13w13x13yi3z2C'pB213zi3{1!}a%{i3|4Htb!zC%|i3}2W!zz%}i3~3TO!sM%~i402HUpB014!#4l$]!s+$\i412HS!s>$1i422H!z$$42i432H!}f$43i441T!s1$4i452M!zY$45i461M!s1$6i471!tP$47i482R!{l$48i492s!}H$49o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma incr_loop_s : forall m c n st Rb l M MD T,
  0 <= c < 2 ^ Z.of_nat m -> Z.of_nat m < n -> c < 65536 ->
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> zget_l Rb l kS8 = tr_hb st ->
  zget_l Rb l kS6 = c -> 0 <= t_huff st < 65536 ->
  (forall R', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     zget_l R' [] kS9 = loopZ n (incr_body (t_huff st)) c ->
     realizes R_segs (zcfg R_segs 97088 (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs 97068 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#,3cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g03AHS10g04o8Q10g002]S11Q11g08n=S12g01S<S13Q11O1g01SiS14g00>=g01TIS15Q11O2S16O1S17g01YMS18g01Z0S19g00F1S1:Q!s%1g007@S1;O1O1S1<O1S1=O1S1>O1S1?O1S1@!sA%Ag01XkS1BQ18Q19Q1=O1O1O1pB1000S1Cg01VQS1Dg01WGS1Eg03G9S1Fg02?hS1Gg00?=S1Hf7O2S1Ig03GTS1Jf7g02[_S1Kg006bS1L!tg$!t_&Mg03=SS1Nf8O1O2O2O2Q1JQ1Nf9O1f7!s4$f9Q!s[&!s%>!u<$!s$3S1OO1S1PO2S1Qg00;mS1RQ1BQ1A!w%$ZNf4!s/$[ES1S!s<$O3S1Tg0901S1Uf8!uC%Vg091hS1Wf:f9f8O3S1XQ1R!x'$1[gS1Yf:f9g029VS1ZO3g0;XWS1[f;!sw%\!sS%Q1Yf;f:g026NS1]O3f>O3S1^Q1FQ1GQ1Hg00UES1_f=O1!v#&!s2$Q1PO2O2S1`Q!y6&Q1Uf0g02C\S1aQ!y%%bO2S1cQ1Wf@f1Q1bO3!tE,2Q1bQ1ZO3S1dQ1[f!u`$!sE,3Q1bg02;:O3S1eg0;\XS1fQ11fCg0>19S1gQ1_fBO1O1fDO4O3g02INS1hg02AjS1ig02K6S1jp,2fxQ1i!wy8g00FVS1k!s4$kQ!s/0!s5+!y0&lO1S1mO1S1n!x?/o!xR5pg02L[S1qf4Q!u{%rf@f?O6f>O3!z}%!s+5i202R'pB1120S1sQ1h!u'$!u67!tw/:Q!tP%S1t!tS1uQ1qf>f=O2f<f;O6f:!tJ=!s+Gi211T!tm$1i222MD!s2$2i231M!s1$3i241l!s1$4i252Rb!s2$5i262st!s2$6i271n!s1$7i281c!s1$8S1vi291mpB0129!xp$1Q12!yq,7Q1CQ1DQ1E!zX$IQ1Jf7Q1KQ1MQ1Ng03;fS1wO1O2S1x!}i,Q1w!}j'QQ1TQ1VQ1XQ1\Q1^Q1`Q1sg05;CS1y!sU/@!sd&Hf@O2S1zg03>3S1{!te'JQ11f0i2:1x!t~$:!s9%!}1$3>XQ1Jf1f0O2O1i2;1y!sJ$;!sP%S1|!t5'!sk$!sf'HO1S1}g03@cS1~Q10!t:'1!sU$N!sS0!s1-0g01EDS2!sV%Nf0O1O2!t9&21Q1wQ1HQ!sD&HO2S22O<S23f@f@!s=%f@O2O<f8O4Q1zQ1y!~V+fBO2S24Q1JfBQ1xO2S25O2Q1FQ!s;+!wC%!s}$6!~j$27g0>2oS28Q24Q25!sQ3}O2S29O2g0>3XS2:!sL$4Q20p-0Q24O2Q1R!s1%Q24O3eO3Q!w<3!w7-|fBfB!u<&BO2Q1xQ29g03?6S2;!v^-!s%+K!vd;!s1-K!sS&!s}$g03?\!xH+@?Q1K!xH&4!w+&9!s+$7S2<!uW$M!w2'MO2S2=!xY,}Q23OBO<!};$4Q27!sL$ag02OmS2>O1Q14Q2>O1g02PYS2?Q11f1O2S2@g02Q7S2A!#<r%2QUS2Bg02R9S2C!s;'RdS2Dg02SCS2EQ2Eg02ScS2Fg03EnS2GQ!sQ&Q2DQ!sG$Q2Fg02TCS2H!sB;gS2I!up$2URS2J!yZ,Kg02V5S2Lg02V\S2M!sA$;O2S2NO4g02W?S2OO7S2PQ!t,9Q!t$$Q2Ng03FRS2Qg02\<!s9$J!v^,Rg0>4>O3O4Q2OO7O7Q1SQ2EO1!s|E5BJS2SQ2K!sb&S2TO8g02XB!s_,FO2S2Ug02Xdf0f2Q20g00;MS2Vg02YVS2W!zO$Q!s6$Z6f0f2O2Q2WO3dg02Zb!v/%f1O3O4S2Xi2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!yW$?!sr$!}0'0O2S2YQ1Jf0Q!|h%!#;\$f!wG$!#7i+12?f0fDf1O2i2@7__arith!t,$@i2A3Hc0!s3$Ai2B3Hn!s3%B!sr&A!sr$g077_S2Z!|R$!tS$!#6o&cQ1WfC!#=K1dQ1[fD!#=>-eQ!#=&$FQ!#<}$EO1O1f4O4O3!#:^5pQ1rfCfBO6fA!#:&?12!}H%8!uj$f0O6!th2B!th7C!th7E!th&DO!sd$H!ti?BfAO6f@!tiCQ!vO%C!t6$!#@>&Af@Q1]O3f0O3!u2&4!y6%6!sK,@f?!sK$!wC$!sm&D!sB$Jf0Q1PO2S2[!sd&:Q1Hf2O6!#:&$!sC$!sX&E!yE&!y;'!#;8$!s]&=Q1Hf3O6!yf+!}l$!sk'!sP%,1Cg05CNS2\p,2typ,2lfp,8lens_ofsp,5codesp,2nxp,4bitsp,2cfp,2wfp,1pp,2pbp,2spp,3ret!#G59k!#Ar&2]O1S2^O1S2_!#@-%2`O1S2ap,2zcO>S2bQ!t\m!s}&!xV6uQ1qfEfDO2!zG,f0!vo1g05E@S2c!}1%!ve&!td$f1!#G+%!s4+!#G-%!#AX&C1i!y:$CS2d!s{4FgS2e!s{3c!s{0!s4%!#J{E!s%5OO1!s$?S2fO1S2gO1S2h!u%,!t|'i!t|4HO!ty3w!ty0w!uv5!ss'j!sY'!x2+O2S2kQ1Gg000MS2l!xM6O2Q2cO2S2m!sd'!s>'S2nQ1G!s6'!v;7kQ1<O1S2oO1S2p!um-2S2q!uP1!s},O2S2r!t#$2lfQ!tb0f1O2O1S2!t;%!#J%'!{2&tO1S2uO1S2v!xh,D1s!uu$DS2wQ1Rg05J6S2x!{8$g05L2O3!vj%!u>0kQ!u&%y!vv%F!#31$!{K&Q1LQ!t;%zO3Q11Q!t}$Q2sQ2z!w90D!wI,S2{Q1RQ!tG,MnO3!tD3?O1S2|!sY,}!w8$L!uW$!tJ&O2S2~!s^$!tY%2vO2S30!xz+nxO2S31!t^$l!s6$g05Oj!tD$!uB$2eO2S32g03LiS3!#7=%!}_$!sW$1pg05QgO2O!sA9SQO2O3O2S34!sF%g05U<S35p,1p!tz$>O1S36O2Q1HO3S37!#59$p,1pO2S38!th'!st$U\O2S39!#3r$2S3:!u-+zcQ2aO2p,2s!s^$;!s@%g05W!v1%@!y\$3<!sb+=!yI%sp!}\T2g!}S;!s$%S3>!t;%?!#9$%35!t7%!u]-@Q33Q1GQ39g05Y!yK$GQ3<!um%O2S3A!vM'0W9S3B!#5g$g02D<S3C!tW$!{+$O2!s@%O3S3D!~C-!s:$!~@%!#7~=!s%C!u?$!s$DS3E!u&%Fg05Z\S3Gg05\FS3Hg05]nS3Ig09B6S3JfvfuO2S3KO1Q3HQ3I!#<A+vfug057OS3LO3g08:n!#96<!{@%4S3MO3!sp;3jS3NO3g07;M!sp;O3S3O!si<1ffS3PO3g007eS3Q!{z'!sV;7B6S3RO3g09Cm!#;H%!{'%S!sZ=CZS3T!sZ$E\!sZ0UO3S3V!s]:20>S3WO3!~K'!t-<21bS3XO3Q3C!sOB3FS3Y!uc$C_S3Z!#OR%3MO2!t3+2S3[!sg%!sd44jS3\O3!}B%spQ!za&!s%%kQ1=O1S3]!yI+2S3^O3!#_}&!s$/!#>%:!yO$ftfsO6frO3fmQ3K!tS,wfvQ3LO3Q3M!#\j-xfwQ3NO3Q3O!s=/yfxQ3PO3Q!xB-!sD,zfyQ3RO3Q3S!s=/{fzQ3TO3Q3U!s=/|f{Q!wP1!sB,}f|Q!wC1!sB,~f}Q3YO3Q3[!s=-p+01@f~Q!vj$3^O3Q3G!wu2p+01A!sN$g01]NS3_!w=12`!v~%`O3S3a!x\4!se0`VS3bO3p,3vgp!y16!sS0b:S3c!sS%t!sSDhJS3d!tg$!#7c%!#4/0!#^,$lO1S3eO1S3f!y0,g055NS3gQ1M!#?^/O2S3h!tECkRS3i!v-&!tB3:Q!t:%j!zD/k!sxCm6S3lO3p,2pbO3S3m!{e1!sR0nZS3n!tL:!#`u&2^O1S3!#bI02S3p!{t3!{n:!t>,O2f~f}O6f|O3f9Q3a!tb0B!sO$Q!xL/!sF0C!sK$Q!x?/!sF0D!sK$Q!x2$3h!sC2E!sH$Q!w0$3k!sC2F!sH$Q!vS-!sE0G!sJ$Q!vF$3p!{G;H!sQ$g09GKS3qO3g004oS3rp+01IO1O3S3s!w~8!s_'7>nS3t!s_$K]S3u!s_+!s\@55kS3v!s\$`]S3w!s\I9HoS3x!s\$dDS3y!s\I1eBS3zO3Q1_!sWJc^S3{!|bCkQ!|[-!yu+|Q3g!sT$<O1S3}g00]5S3~!tG'2O2O3S40!tNAinS41O3!#8h$g00^iS42!si,3!|$5!sa'282S43O3g09JSS44g00bQS45!sc'1!#8Z4!{f>!s|%O!tI$!z+%O6p+01DO3f}Q3s!tQ0I!sX$Q3tO3Q!xu%J!#7//!s8$!sO$Q3vO3Q!xc%K!sJ4K!sO$Q3xO3Q!xQ%L!sJ4L!sO$Q!xD-M!sJ4M!sO$Q!x7'!w`%3}Q!wS%N!wS'!sZ0N!s_$Q!wC,Q!w>%O!w>%!sR0O!sW$Q43O3Q44Q!w&%PO1O1S46O3!va&P!se%2S47!#Z/&g02[AS48!sq,Q!sP$Q2_O3!s;$RQ11f0!s|,S!x$%i2E1zpB012Ef1g02ccS49!t6&!si%O2S4:Q2_O2S4;g02eHS4<!t02!#YT'4;!t0,R!t0%Q!td/R!s_$Q1kQ2]O1S4=!tl1!v>/T!v>%!tj&3Q!te+!sj%O2S4>Q4=O2S4?Q!t`%!t+&4=!t`/?!s|0S!w<&!tc/S!sb$Q2o!t[1!xO5U!xO'!tc&5!tc,!sj%O2S4@Q2oO2S4A!tc&!t+-!tc,A!t+6T!yU+!tk/T!sj$Q!#kN$!vH-!z`$VO1!t[+7!t[,!sZ%O2S4BQ3eO2S4C!t[&!st-!t[,C!st&U!wu4U!sZ$!wu$uO1S4D!tS1!|Y%W!tS-9!tS,!sb%O2S4EQ4DO2S4F!tS&!s|&4D!tS/F!st&V!tS4V!sZ$Q3]!tK2!~J$X!tK-;!tK,!sZ%O2S4GQ3]O2S4H!tK&!st-!tK,H!st&W!tK4W!sZ$Q2t!tK2up+01Y!tK-=!tK,!sZ%O2S4IQ2tO2S4J!tK&!st-!tK,J!st&X!tK4X!sZ$Q1?!tK2rp+01Z!tK-?!tK,!sZ%O2S4KQ1?O2S4L!tK&!st-!tK,L!st&Y!tK4!tP%Q1>!tK2p!tD'S4MfA!tG,!sV%O2S4NQ1>O2S4O!tG&!sp-!tG,O!#?#$!t@/Z!sS$Q2u!t@0!#?n%!tB'PfC!tB,!sX%O2S4QQ2uO2S4R!tB&!sr-!tB,R!#@b&!tD/[!sU$Q1:!#[+$4S!uf2k!tJ,TfE!tJ,!s^%O2S4UQ4!|{$V!tJ&!sx&4S!tJ/V!#BK$!tH/\!sS$Q2^!t@2h!t@,WfG!t@,!sV%O2S4XQ2^O2S4Y!t@&!sp-!t@,Y!#D&$!t@/]!sS$Q1l!w$2!#Dr$!tC'ZfI!tC,!sY%O2S4[Q1lO2S4\!tC&!ss-!tC,\!#Eg'!tF/^!sV$Q1<!tF4g!tF-]fK!tF,!sY%O2S4^Q1<O2S4_!tF&!ss-!tF,_!#GO'!tF/_!sV$!#al'!w,1`!tH,`fM!tH,!s[%O2S4a!s`+2S4b!tM&!sz3!tR,b!sz$!tO0`!sX$Q1:Q1mO1S4c!tR2^!tR,dfO!tR,!s^%O2S4eQ4cO2S4f!tM&!sx&4c!tH/f!#P}$!tH/a!sS$Q3f!t@2[!t@,gfQ!t@,!sV%O2S4hQ3fO2S4i!t@&!sp-!t@,i!#RY$!t@/b!sS$Q3j!t@2!#SE&!tE'jfS!tE,!s[%O2S4kQ3jO2S4l!tE&!su-!tE,l!#T<,!tJ/c!sX$Q2y!#;l1L!tJ2mfU!tJ,!s[%O2S4nQ2yO2S4o!tJ&!su-!tJ,o!#U|,!tJ/d!sX$Q1!#@Z13U!tE,pfW!tE,!sV%O2S4qQ1=O2S4r!tE&!sp-!tE,r!#WZ$!t@/e!sS$Q1kQ4SO1S4s!tH2S!tH,tfY!tH,!s^%O2S4uQ4sO2S4v!tH&!sx&4s!tH/v!#Y;$!tH/f!sS$Q1m!t@2!#Z%+!tG'wf[!tG,!s]%O2S4xQ1mO2S4y!tG&!sw-!tG,y!#Zz/!tN/g!sZ$Q2!#>J2O!tG,zf]!tG,!sV%O2S4{Q2]O2S4|!tG&!sp-!tG,|!#\Z$!t@/h!sS$Q2p!t@2M!t@,}f_!t@,!sV%O2S4~Q2pO2S50!t@&!sp-!t@+5!sp%!t@0i!sS$Q1n!{22HO3S5!$$9$ES52p+01X!tF,!s\%O2Q1nO2S53!tC&!ss-!tC,!#{@%!tC/j!sS$Q3!#G&1!#:j$l!xG,p!#4+$!tD'!s]%O2Q3oO2S54!tD&!st-!tD,4!st&kO1O3g02g2S55!#P/,fJQ!~S%!u&%p+01gg02h[S56Q19!#p?$57!}<$!$<%':!s/:!s2+:Q4c!#SY1!s$4S58g02i>S59g02iZS5:Q57Q58O2dO3S5;g02j=S5<Q!tX&lO1S5=Q1LQ3oO1S5>Q59Q5:Q5=Q5>!s[&?Q56Q!sK%4cO1S5@!sK-@!sK&A!sx&2^O1S5BQ1H!sK'BQ1H!sK&Cg0>4\S5Dg0>6PS5Eg0>8DS5Fp+01c!x5'H!s+$!#S~22lQ1uQ3}O2S5GQ1qfKg030ES5HQ16g00>]S5IQ15!sc$:Q4=O1S5JQ2l!z0%2O4Q1bO3O2S5K!x_-6!wi$!y''g06:CS5L!$C&;kQ1tO1S5MO1S5N!w=,OfJQ!tX$Q!tS+5JQ1H!tD&S5P!x~2!vr$!xq8!$B$-k!s%4!sJ-2yO1!s$IS5Q!wT'7Q5Q!wT&Rg0>:8S5S!xN-sO1S5T!xN-T!sS&UQ!xQ%!sN%2!yC$V!sN-V!sN&Wg0>:dS5Xg0><XS5Yg0>>LS5Z!xQI5O!xQ&[!xQ$!vr31:!#N~$5\Q3Bf0Q49fKQ3eO2O2O4S5]Q5PO3!#Z1$!xN8!tN'_p!~k%!tU8!tJ:!tB$!$5g%O4!t8Cg067mS5^!$GT7!yP/_fJ!t%+!tg,O2S5`!|S$!yO4!va0R!s2%!$2D'EQ22Q5`g0>@@!st-1O6g07SdS5a!u],_!zr6\!zr$S5b!uV$S5c!zuF!#4q4k!s;1:!yn$!s$AS5d!za-d!yd&eQ5U!s%$Cg0>@bS5fg0>BVS5gg0>DJS5!td$cQ!w-8!w1%!}`$i!t5,j!w6%1H!v|$!uV422g0>F>S5k!vG,j!vG,bQ5cO3S5l!v6R:!s>7!s+'4=O1!s$ES5m!v@-m!v@&ng09eWS5o!}V$!}Y-1;O1!}V,!#Cw&!s[%pg0>GlS5qg0>I`S5rg0>KTS5sp!}[Ij!}[&t!}[9ng07ZkS5uQ57g09k_S5vQ35f0Q2hO2Q35!tn+2|!#e?%4S5wQ5l!}sA!|\;!xL-xfJQ1n!xL'l!xL76l;S5y!sp$g06mfS5z!xT$x!{u5!sp$O4!tg$S5{p!#7iG!{f71!|2F!sP/4D!uE%|O1!s$US5}!y?-}!xb&~g06nFS60!|^$!y<%H!y7-!#=:%61!#=_%4=O1S62!#;H6kQ!tg3S63!sq&62Q63!sq&4g0>MHS65g0>O<S66g0>Q0S67!y}%20Q2VQ5z!xa%[Q1qfJQ5{O2S68g077DS69Q3JQ68!$W[$6:!$4@'Q1Y!s=%!#|]+S6;!sE7!#|e&S6<!sE7!#|m1S6=!sL7!#|u&S6>!sE7!#|}&S6?!sE7!#},/S6@!sJ7!#}5/S6A!sJ7!#}=&S6B!sB4!#}?&S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2Q69!sj4_O3Q3`O3S6K!tM7!#wj,S6L!sH7!#wl,S6M!sH7!#wn&S6N!sE7!#wp&S6O!sE7!#{G,6P!sD4!#wq&S6QO2S6RO2S6SO2S6TO2S6UO2!#JE'!y}$!{0$!w5&VQ4`!sD&3`Q4`!$S>%3`O2S6WQ49fJ!sU+2S6Xf;!#J''1!$Kn$1g04kPS6Y!t$/2f0Q6Xi2F1en10112:00021012F0!#ZU$e!sl&6V!s5&49!uE$!t:,ZQ4<!t~2!tJ4Q6YQ1b!s\/[f0Q6Z!tC41!t4&6KeQ69Q6LQ6U!v43<O3S6\Q4]!s?%!xa%Q4]!v2%!xp&2S6]!v5&<O2S6^f<!td8!sw%!u~$^!uy5!ye'!u|+\!s8,!v#&!t+$_!uz,<!uu>!sR$`f0Q6_!up5!t$,6L!us%MQ6T!us3lO3S6aQ4Z!us,tpQ4Z!us,t!us$b!us&lO2S6cf=!us<l!us%c!us9t!us/a!s8,!us&!t+$d!us,l!us>!sR$ef0Q6d!us9!t$%6M!us%NQ6S!us22^O3S6fQ4W!{q'hQ4W!{q'hO2S6g!um%2^O2S6hf>!um;2^!um%h!{]7h!uj-f!s5&!ug%!s~%i!ug+!#g+/!ug2!sR%jf0Q6i!{N7!s}$6N!ud%OQ6R!ud24SO3S6kQ4!xr'3!s2$!ud&kO2S6l!ud%4SO2S6mf?!ud;4S!ud%m!ud7k!ud-k!s5&!ud%!s~%n!ud+!#k+/!ud2!sR%of0Q6n!ud7!s}$6O!ud%PQ6Q!xJ3uO3S6pQ4P!{?'2pbQ4P!{>'2pbO2S6q!xN&uO2S6rf@!xN<u!uh%r!{=72pb!uj-p!s7+!xR&!t&$s!xR,u!xR>!sR$tf0Q6s!{;7!t#&6Pe!}~3>O3S6uQ4M!xK'pQ4!$d<&3!}x$v!}x&>O2S6wfA!}x<>!ua%w!xK7!}u/u!s5&!}r&!s~$x!}r,>!}r>!sR$yf0Q6x!xK7!}o%QeO4!s$,Q6:!x[%;Q6J!x[3pO3S6zQ4}!ut'MQ4}!ut'MO2S6{!xW&!v%$|!$Zu$!xW8p!ut%|!ut7M!ut-z!s5&!xS&!s~$}!xS,p!xS>!sR$~f0Q6}!ut7!s}$6;!s&&9Q6<Q6I!uh3]O3S70Q4z!uh'OQ4z!uh'OO2S71!uh&]O2S72f3!uh<]!uh$72!uh7O!uh,7!s5'!uh&!s~$3!uh,]!uh>!sR$4f0Q73!uh7!s}$6<!s&&9Q6=Q6H!{H3mO3S75Q4w!uh'!#FC&Q4w!uo'!#FV'2S76!{V&mO2S77f4!{V<m!uv%7!uv7!#GO+!u}+5!s<1!{d&!t4$8!{d,m!{d>!sR$9f0Q78!v+7!t+/6=!s&&9Q6>Q6G!#7z2sO3S7:Q4t!v3'SQ4t!v+'SO2S7;!#7z%sO2S7<f5!#7z;s!u}%<!u}7S!uv-:!s5&!#7z%!s~$=!#7z+s!#7z=!sR$>f0Q7=!uo7!s}$6>!s&&9Q6?Q6F!xu3=O3S7?Q4p!uh'UQ4p!uh'UO2S7@!xg&=O2S7Af6!xg<=!uh%A!uh7U!uh-?!s5&!xY&!s~$B!xY,=!xY>!sR$Cf0Q7B!uh7!s}$6?!s&&9Q6@Q6E!~I3yO3S7DQ4m!s?'!#VI%4m!$uD&!$OM'7E!~S&yO2S7Ff7!~S<y!ur%F!ur6!#Nx'!uw+D!s:/!~]&!t0$G!~],y!~]>!sR$Hf0Q7G!u|6!t&-6@!s&&9Q6AQ6D!v%23jO3S7IQ4j!xk'!#PO$Q4j!xp'C!v%+J!v%%3jO2S7Kf8!v%;3j!v%%K!xu7C!v%3I!s:/!v%%!t0%L!v%+!#{=/!v%2!sR%Mf0Q7L!y#7!t&,6A!s&&9Q6BQ6C!v%3fO3S7NQ4!#dM&3[Q4g!u|'[O2S7O!uw&fO2S7Pf9!uw<f!uw%P!uw7[!ur-N!s5&!um&!s~$Q!um,f!um>!sR$Rf0Q7Q!um7!s}$6B!s&%!#591cO3S7SQ4d!u_'^Q4d!u_'^O2S7T!#59%cO2S7Uf:!#59;c!u_%U!u_7^!u_-S!s5&!#59%!s~$V!#59+c!#59=!sR$Wf0Q7V!u_7!s}$6C!s&$!#@l-!#@r%1UQ68Q1bO2e!#WV6qO3!$7Z%lO1O3S7X!#V36!$GX+!sL&Y!sL7!$GZ+!sL&Z!sL7!$G\+!sL&[!sL7!$G^+!sL&\!sL7!$G`8l!$A1$S7]O3S7^!s_6!$Ge3!#mD$7_O3S7`!sT4!$Gg/lO1O1S7aO3S7bO2S7!wf$dO2S7eO2S7!zV$g!#Xx4?O3S7h!s9$R!#~t%!w>$mO!$%^+7i!zP'!wY'Q7i!zW'!wl+2!#:+%?O2S7jfB!#:+;?!z[%j!z[7!xb,!zb+h!s<1!#::%!t4$k!#::+?!#::=!sR$lf0Q7k!zi7!t+/7X!zN$7YQ7g!#:=2tO3S7m!vI0u!vI4n!vI'!zV'Q7n!vI'u!vI22tO2S7ofC!#:[;t!vI%o!vI7u!vI5m!s<1!#:_%!t4$p!#:_+t!#:_=!sR$qf0Q7p!vI7!t+/7Y!vI%ZQ7f!#7Z2!{I$r!vI0w!vI4s!vI'!}S'Q7s!vI'w!vI23]O2S7tfD!#8&;!#IS%t!vI7w!vI5r!s<1!#88%!t4$u!#88+!#Ia=!sR%vf0Q7u!vI7!t+/7Z!vI%[Q7!#8D3DO3S7w!vI0y!vI4x!vI'!#4P&Q7x!vI'y!vI24DO2S7yfE!#8l;D!vI%y!vI7y!vI5w!s<1!#8z%!t4$z!#8z+D!#8z=!sR${f0Q7z!vI7!t+/7[!vI%\Q7d!yl3eO3S7|!vI/!#72$!vI0!#Rx&!#~G+7!#S#&!#|q,!yl&eO2S7~fF!yl<e!vI%~!#Dl6_!vI5|!s<1!yl&eO2S80!yl,e!yl>!sR$1f0Q80!#Dp6!t+/7\!vI%^Q7c!#4Z2oO3S82!vI/!#:/4m!#:/%83!v\+84!so&7]Q84!vU&7]!#4_'oO2S85fG!#4_;o!vN$85!vN67]!vG,82!s5&!#4Q%!s~$6!#4Q+o!#4Q=!sR$7f0Q86!v@6!s}%7^!v9%`Q7b!}#3=O3S88!v9/!#<a-!v3$S89!v1,:!v1'_Q8:!v1'_!||+=O2S8;fH!||<!#N;$8;!v17_!v1-8!s5&!|n&!s~$<!|n,!#N;=!sR%=f0Q8<!v17!s}$7`!#4%22_O3S8>!v$/!#?5'mO1O1S8?!u},@!u}'aQ8!%Ha%Q7a!y0+_O2S8AfI!y0<_!u}%!#Q:67a!u}->!s5&!y0&!s~$!#Q:+!$_o/!y03!sR$Cf0Q8!#Q:6!s}%7b!#Ee1Q!$WW$l!#B4$!tH$!#3|0!|Y$D!vD/!$=y$!#3|-8!#R&'!$?2&Q8E!#3|&[!#3|2!{$$F!%>j$!#3|7!|T&!#Qj7[!#3|38D!s<1!#3|%!t4$!#Qn+3!|b>!sR%Hf0Q8!#Qn7!tB5!#Fk+oO3!tM2!v]05JO3S8I!v]0fQ11p+01n!%A#$!z--!$;^$!$6#+7[RS8!%LX$!s['m!s[,lO!%A_&S8LQ1Hg0>RdS8M!sE,!sW&HQ!%S>/!t?%!%?P%!s3&S8N!%O%?!%M80!s[$!t'%!xS$!sk&O!$K-$O4Q8N!sn$aQ!%MI-Q2@Q!%M5%Q2B!%J78!%JN?KQ2QQ2N!%JI&8O!%K-'8OO8Q2UQ2X!%IL$!%I@$!%I7$!u=$?!uN'Hf0!uq'f1!%7B/?f0p+01o!s=%212@!%HV$g0>TZ!$9$/5O4!zx95J!zx$!{M$5JO!#e@68L!zx-I!s5&!zq%5JO2S8P!zq+5J!zq=!sR%Qf0Q8!#T}41!t40!zj+5JO3!s@%O5ODO=!#Kw%nO2S8Rf1O6OBO=OAO=Q!#>R%!s<'!s/+i2G3LS8!v6$Gi2H3LS6!s3$Hi2I3LA7!s3$Ii2J3LT!%L5$Ji2K3LA!vp%Ki2L3LT3!s3$Li2M3LT4!s3$Mi2N3LS!sM%Ni2O3LS!sM%Oi2P3LS!sM%Pi2Q3LS5!s3$Qi2R3LSP!s3$Ri2S3LG!s3%Si2T3LT!s3%Ti2U3LA1!s3$Ui2V3LA!t%%Vi2W3LA!t%%Wi2X3LA!t%%Xi2Y3LT!uS%Yi2Z3LT!sg%Zi2[3LA!s@%[i2\3LT!sZ%\i2]3LS!sM%]i2^3LS!uz%^i2_3LT!uS%_i2`3LS!vI%`i2a1R!s1$a!$vO747p!$sf'!$8C$LO3e!{9$`!s+$_!s+$^!s+$]!s+$\!s+$!%Kc$Z!s+$YO4!s-$X!s+$W!s+$V!s+$U!s+$T!s+$S!s+$R!sR&Q!s+$P!s+$O!s+$N!s+$M!s+$L!s+$K!s+$J!s+$Ii2b2H!sV%bO4i2c5Hret!%L[$ci2d4Hret!s4$di2e5Hpro!%a|$ei2f5Hspal!s5$fi2g4Hsp!s`%gi2h5Hz!sR'hi2i3Hsp!s3$ii2j6Hpcei!s`%ji2k3Hp!#4f$ki2l4H!s{'li2m3Hpb!s3$mi2n5Hro!sz&ni2o3Hn!%aY$oi2p6Hbits!tN%pi2q5!s6$!s5$qi2r4HtyD!s4$ri2s4HtyC!s4$si2t7Hlens15!s7$ti2u7Hcode!ss&ui2v6!s7%!s6$vi2w5Hof!sE&wi2x4Hof!sC%xi2y3Hwf!s3$yi2z3Hc!s3%zi2{3Hl!s3%{fHfGfFfEfDfCfBfAf@f?f>f=f<f;!%n1$f7f6f5f4f3f2f1f0OIi2|4C_lfi2}4C_cfi2~4C_wfi305C_ofsi316!s/$2i327C_!u&$i338!s1&2i348C_!uc%i355C_tyCi36!s/$Di376C_bitsi387!s0%2i394C_nxi3:6C_roomi3;4C_pbi3<5C_pali3=4C_p0i3>7C_!xH$i3?4C_spi3@6C_zromi3A5C_sp2i3B6C_s!s^$C6C_p!sC$D5C_reti3E6!s/$2n>0!s#01!s,&I112|12}12~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13Ei3F2C'pB213Fi3G2Hc!s2$Gi3H3Hc!~X$3H!~F$Hi3I1K!s7$Ii3J1E!s1$!|S$3Ii3K5Hhuf!xJ$3!|n%H!s+$Gi3L2H!}Z$3Li3M2H!z4$3Mi3N2Hh!s2$!}X$3Hi3O2Hn!s2$!}p$3G!sh$!$\E$!z%%!#?H$!~H%!zk%6!s+$7!s+$8Q10Q1v!#>L&!%lLOGS8Sf9O1O!%w8/Q8Sf:O1!%lQ@p,1CQ!%V\~!%V\2@f?O2f>f=O6f<O3f0Q2dQ2iQ2jQ2kQ2mQ2nQ2qQ2wQ2{Q2}Q2~Q30Q31Q32Q34Q37Q38Q3:Q3;Q3=Q3?Q3@Q3AQ3DQ3F!%5M+3JfqfpO2S8T!%By4qfp!$C/+!sE:!$C/&!sE:!$C/1!sL:!$C/&!sE:!$C/&!sE:!%E`A!sJ$!%E[A!sJ$!$C/&!%3P0!sB%!$C/&O!%DcM!vw$fofnO6fmO3fhQ8T!s},rfq!%Dc6sfr!%Dc6tfs!%Dc=uft!%Dc,3V!s@,wfv!%DO;xfw!%DO;yfx!%DO5!%Et$!%DL<!%E}$!$Eg'8U!w05!sH$!%C|>!sH%!%Cq>!sH%!$Ej&!sE:!$Ej&!sE:!$Ej+!x\2!sD$!$Ej&O!%AKFf{fzO2fyfxO6fwO3f9Q8U!sw,|f{!%A?8!%Ho$!%A96!%Hm$!%A37@f~!%A0,3m!sC0!%BU&!%@l@!%B[&!#q~+DO1O3S8!%OU4!sU/!#r/+DO!%>k:!sR'!#r5+!sRE!#r;+!sRE!#rA+!sRE!#rG8D!xA&!sb@!#rJ3!s\%!yA2!sW/!#rM/DO1O!%?:P!sm%!$SW$!%H-%6f~O3fxQ8V!t?0!%G@&!wT,E!}o0p!%GG,!wL,F!sJ4!%GN&!wD,G!sJ4!%GS&!w<,H!sJ$40!sM0!%@r%!vS4JO!%>^4!%@z%!vN1K!vN%Q69!%n%%3!{/$N!tC&L!#a+$WO2S8XQ1GQ8W!sE$O2S8Y!t%$!%uL+Q3B!%|J%2!%]x%1Hf2O2S8Z!s3&!sr$[O2S8\!#Se$Q33Q8[Q2Y!%^C$!sj%2f!x'$!%c`%8]Q8\!sC,3f2!sC,g0>U<!tB%f0n2!#CH+2!#CX%i3P1bpB013Pi3Q1a!s1$Q!u-&8]pB113P!s+$Q!#U:$O!un&MO1p-0p-!#]?$!#WTT!%}E7Q2Pg03LES8^!sE7f3O6O7S8_!#Wc&g03Ka!so:Q!sj:4O6O7!#XABi3R4__p1!v,$Ri3S4__!#Mm$3S!um-FQ2Y!wz%`!wo%f3!#Xf0!vX$R!s+$Sf!%h#%!v_&NO!%m|%+01P!#D6'Q8!%@y%!#D4%p!%Eg&HO!#Sr$@O3i3T1HpB213Tg0>Ua!zM2!wZ\!vv,Q2P!v@C!v8%S8a!t=&8`Q8[!uq5S8bf0!u\&O!u\3Q!u\/Op!~E$!#V]$@Q8aQ!sa&!z/,!%xn$!s5+f~!sT'!#ed$FQ8XQ8YO2g0>WW!sz+Q!t#&!}=,5v!t]&!$7{'8c!#H=$8c!tr+!to'!#5t$48Q11g0=A:S8dp!wy/!sj,eO!#pE$G!|8%Q!%zM%Eg0=B`!sZ&M!s-&!wc1g02^HS8f!wZ&!wm'!#``ER!#``%!ws;!%{Z&MO2f!#YH$@!y6h!&,s@Q2Lg05hQ!s4$RQ2N!&-_+!ymH!yj,1Gf1Q3gQ1M!#5J-!yx/!yu+Q!yu3S!yu/!xt$I!yG+5!xs&P!x//gg0=E=S8h!s@0!vH4!wnTL!&1i&!t9,i!w~D!#31$!sX'!x''S8!$;@%GQ8g!tu$O2!#==%!#^$%!#Q%+!#jm&p!%RY+!%Qf;!}A%!#j\%f4Q!%-A'!s_%O2!#p2%k!%-A%!sv-!#e>'8kQ46!%/_1!%SS$Q!%Q@>R!#<x$!tI&6Q49Q47!#tH%!%:L&!sm-!t=,l!sm0!}b%!tL1!%SJ&!%Q1C!%Qn$!tT,8!tT$:!#y%%m!tT&!su-!tT,m!su6R!su'!t\0!%SF%!%Pz8T!wE-:!tL$>!#}i%n!tL&!se-!tL,n!se&SO!%7r2!%Rw%!%Pc8U!t<-<!t<$@!$&J$8!%=:&!se-!t<,o!se&T!t<4!%RX&!%PT7!%SN->!t<$B!$/'$8p!t<&!se-!t<,p!se&!%S?;!%PE8!%S7-@!t<$E!$3d$8q!t<&!se-!t<,q!se&!%S$;!%P68!%S$-B!t<$G!$8E$8!%?]&!se-!t<,r!se&!%Rq;1>O3Q4MfD!sz$I!$Zn$8s!sz&!sK-!sz,s!%OZ4!%QK%2uO3Q4PfF!ss$K!$^B$8t!ss&!sK-!ss,t!%O36!sz%Q4SO3Q4TfH!su$N!$b#$8u!su&!sK-!su,u!%N^4!%PR&^O3Q4WfJ!ss$Q!$eZ$8!%Ap&!sK-!ss,v!%N94!%Pu&lO3Q4ZfL!ss$U!$i8$8w!ss&!sK-!ss,wp!%Mi6!%OY%1<O3Q4]fN!sv$X!$l}$8x!sv&!sK-!sv,xp!%MA6!%O4&!%MA'4`fP!s{$[!$pq,8!%C>&!sU3!t,,y!%Lt4!%Np%4cO3Q4dfR!s}$^!$GN$8z!sx&!sK-!ss,z!%LG4_!sS$!%LG$4gfT!ss$a!$J|$8{!ss&!sK-!ss,{!%Kz4!%Md%3jO3Q4jfV!ss$e!$N`$8!%DY&!sK-!ss,|!%KP9!%MD%2yO3Q4mfX!sx$h!$R]$8}!sx&!sK-!sx,}!#\S,!sx/!%Lw%1=O3Q4pfZ!sx$k!$VU$8~!sx&!sK-!sx,~!%JY4!%LH%4sO3Q4tf\!ss$n!$Z4$9!%F$&!sK-!ss+90!%J+4!%Kv&mO3Q4wf^!ss$q!$]r$91!ss&!sK-!ss,1!%IX;!%KP%2]O3Q4zf`!sz$u!$at$92!sz&!sK-!sz,2!%I34!%J|%2!{S$}fb!ss$x!$eS$9!%GI&!sK-!ss,3!%Hf4!%JP%!%Hf1p+01!%[i'p!|}$49Q4{!#|j$9!%G8&!sc-!t3,4p+01j!t52!%04%!%HX8jO!%HX/]!t:$~!$-c$95!t:&!sh-!t:,5!sh&i!w8$!%HG8!ts%p!v,$5;Q5<Q5?Q5AQ5CQ5DQ5EQ!%EI$a!t~%p+01l!tq$!%>I3GQ!%D\$!%L{%6!s~$!u/'!sdDO!%?/8Jf0!%Ed'!t'=!%E\,!%E58!tG$!%E7&96!un4RQ5SQ!%C?%WQ5XQ5YQ!%Bf$!unE!%A90]!tK9m!tK+7!uAA!y+&_p!xg%!tAG!%BT/!t;$!%BV%!t:C!%@pD!sv%l!t^,O2S98O4S99Q96O3S9:!vj4!%?o+Q5fQ5gQ!%?`$!vg&Q98!uJ9j!uJ;5uQ57!%Dx&!uh;!tp&k!tp%;O4S9<!uv$S9=!u{B!%;p+!%A#&!t@$Q98O2S9>Q98Q!u\5!$7'$!sD$g07[n!uM'1Q5HQ2>g05>8S9?g05>dS9@!&A<$?MS9AQ11Q8SQ8SQ1wO1O1S9BO2Q!sI$Q!sD+!&d?$!s6&1wO2S9CO3S9DO3g05A@S9EO2!#Oi&O3S9F!#Tc+5AlS9GQ11Q!&\{$2O2S9Hf!#P0'O4S9I!#^H[!#SkEQ!&\F%!&@?%2S9J!$7H&9KO7S9L!#T`+!$8DU9JQ2Q!#Qr&PO2S9M!t,+N!t$,G!t$U!sz%3CQ2fO1S9OO2!uD$!$9V&!uqE!te+L!si&P!zt$!&^B$O8!#`nDU4__x!#``$U!yf&!&Ln%Gf0!#Vj$Q1Jf2!#\b%FQ1GQ9Of!s=+9!&O90!#W;0U!#:W$mQ9;fNp+01c!#`L'!|j$!%I=799Q9:O3S9Q!~G4nQ!%Gq+pQ5qQ5rQ!%G>$!#63D!%G50w!t;'<Q!}e$!}gL!%FB%!}g%5vQ3!$a2$!%Gc$!#WM'O2S9R!#YQ%l!#X>,9SQ!uM4g0>YP!y}$SQ!#_:$lQ8eO2S9TQ9!%0$&9TQ!#=<,!sM%m!sM$!tt+!$Fj$9TO2!sp$h!tJ0Q!#X~%!#3L%RQ9Tg0>Yn!sK0!#i<\!zeE!|A-U!}CC!#_G-!~t]!|%'2h!{yPp!#_`-2[Q1FQ8[!#5%$V!s3$Z!{_%!&Xg1!#_t:m!#_t2o!#_t-mp!#G-&e!|$'!#_MD!#3nVKQ2QQ!#_T,!sS?8i!v[-|!v[-!#`3<F!#e6&!{P'!s6$!z9&!%PV$!#`H&O4O4O6g06jbQ98Q1HO2g06kBS9W!#Ds&!s<$3S9Xg06kbS9YQ9X!#:<$!sI+;!sI&ZQ9YQ9ZO!~P7xQ1qfL!%PE5!}N%n!}e-!#=~<n!$HE,2S9[O4S9\!#3C&\!#BY8n!#Do&3!#3`+!%jW%!#D7$!&a}$!u@%[!u@&]Q!%RV%Q!%RQ'M!u2<o!#3Z-^!u5>o!u5&!$YK$9_O4S9`!u5'`!u59o!u50S9ap!%UK'!u;$Q5~Q!%Q`$61Q64Q65Q66Q!%PG$!$ah&9_!t~$!&ox$0RmS9bg00GYS9c!%fq&1S9dQ5z!#4n+V!$qG%2VQ9bf0O1!sD$!s8%f1Q2WO3S9e!#x^%!s<%0!s<$!s[,1!s[&!#xa%9fQ9e!sD,2!sD0g074Tf0O1!#x`8!~f$P!s`$f!#xM$f0Q9c!vv%2!#c5&n!vv%g!uI$S9!$q}$1!u?-c!#yl$S9i!ty+11f2f1O3S9j!uC,11!sO$3S9k!sa,2f!t+$l!sa$!uJ'mQ9j!sI,3!#4I$n!sI-g0756!#{3>!w7$!&z,%!u#&9mpB1!s;$1127f0!u]&!#J6&o!u]%oQ1H!#8s\T!#8FNT!#7PQ51Q9!$&c%f!&^>%9p!#7D>G!uY&!#vG%20!uY%q!s:$O2Q9qf3fSO4S9r!#4g%3pB213T!$TI$3TQ35Q9_Q3EO2S9sg075VS9tQ9_!v@~!v@/!#;`d3E!#8',S9u!w9Y!#;Y+!&`1$!w;A9g!w3%2S9vQ9gf1fQ!#DB,6p!&-t$qfMQ9aO2S9wQ!%\V$9w!%\V$9x!$}M/!s=$!%\V,9y!sE7!%\V'9z!sE7!%\V29{!sL7!%\V'9|!sE7!%\V'9}!sE7!%\V09~!sJ7!%\V0:0!sJ7!%\V':1!sB4!%\V':2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9!%\V1!sj&!$=m'::!tM7!%\V-:;!sH7!%\V-:<!sH7!%\V':=!sE7!%\V':>!sE7!%\V,:?!sD4!%\V':@O2S:AO2S:BO2S:CO2S:D!%&\-MQ9!&68+3S:E!%\V2!%\K$M!#hf,:F!%S]9!sp-2f0Q:!$g^6!%\A-:E!%\A+9w!t0/GQ4<!ti2!t@6[f0Q:!$gO6!s|%:!%KF$:;Q:D!ug3<O3S:H!%\15!%[{$M!#lJ$:I!%SY9!si%!u[$I!u[5p!%[{1:Hp!%[{-9w!t+&J!u\,!%[{8`f0Q:J!uW5!su,:!%K8$:<Q:C!uZ3lO3S:K!%[p5!%[b$M!#ov$:L!%SK9!si%!uZ$L!uZ9!%[b-:K!%[b/9w!t+&M!uZ,!%[b8ef0Q:M!uZ9!su%:!%K&$:=Q:B!uZ22!~F$N!%[W2!%[L$M!#sD$:O!%SA9!sf%!uW$O!zh7!%[L,:N!%[L+9w!s~&P!uQ+!%[L9jf0Q:!$g<6!sr%:!%JE$:>Q:A!uN24SO3S:Q!%[A2!%[6$M!#va$:R!%4J9!sf%!uN$R!uN7!%[6,:Q!%[6+9w!s~&S!uN+!%[69of0Q:S!uN7!sr$:!%J'$:?Q:@!wv3uO3S:T!%['4!%Zv$M!#z&$:U!%3Q9!sh%!uP$!%>Q5!%Zv1:T!%Zv-9w!t&&V!w|,!%Zv8tf0Q:!%>J5!st+:?e!|y3>O3S:W!%Zk2!%Z`$M!#}D$:X!%2S9!sf%!uK$X!wu7!|s/W!%Z`+9w!s~&Y!|p,!%Z`8yf0Q:Y!wu7!|m%@!%ZU09x!x,$9yQ:9!x,3pO3S:Z!%ZU2!%ZJ$M!#rI$:[!%Qi9!sf%!u^$[!u^7!%ZJ,:Z!%ZJ+9w!s~&\!x#,!%ZJ8~f0Q:\!u^7!sr$9y!s&%69Q9zQ:8!uR3]O3S:]!%Z?2!%Z4$M!#uj$:^!%QS9!sf%!uR$!%m[5!%Z4/:]!%Z4+9w!s~&_!uR,!%7Q774f0Q:!%mJ5!sr&9z!s&%69Q9{Q:7!z^3mO3S:`!%Z%9!%Yo$M!#yA$:a!%Q:9!sm%!uY$a!uY7!%Yo4:`!%Yo39w!t4&b!zs,!%Yo779f0Q:b!ug7!sy/9{!s&%69Q9|Q:6!#6E2sO3S:c!%Yd2!%YY$M!#|w$:d!%Px9!sf%!ug$d!ug7!%YY,:c!%YY+9w!s~&e!#6E+!%YY77>f0Q:e!uY7!sr$9|!s&%69Q9}Q:5!xB3=O3S:f!%YN2!%YC$M!$$@$:g!%PS9!sf%!uR$g!uR7!%YC,:f!%YC+9w!s~&h!x,,!%2-77Cf0Q:h!uR7!sr$9}!s&%69Q9~Q:4!}B3yO3S:i!%Y87!%Y$$M!$'k$:j!%PK9!sk%!uW$!%Hn6!#KJ'!u\+i!s:/!}Q&!t0$k!}Q,!%Y$77Hf0Q:!%H_6!sw-9~!s&%69Q:0Q:3!uf23jO3S:l!%Xu7!%Xe$M!$/M$:m!%}n5!uf&!%Xe%:!%rB7!%Xe2:l!%Xe19w!t0&n!uf+!%Xe87Mf0Q:!%rA7!sw,:0!s&%69Q:1Q:!#K623fO3S:o!%XZ2!%XO$M!$2}$:p!%}G9!sf%!ua$p!ua7!%XO,:o!%XO+9w!s~&q!uW,!%XO77Rf0Q:q!uW7!sr$:1!s&%!#3q1cO3S:r!%XD2!%X9$M!$6=$:s!%|u9!sf%!uI$s!uI7!%X9,:r!%X9+9w!s~&t!#3q+!%X977Wf0Q:t!uI7!sr$:2!s&$!%9G0!$Re$U!~S$bO2eS:u!#S16!$e1+m!#PP$v!#Qf6!$`R+!sL&w!sL7!$`T+!sL&!#X57!$`V+!sL&!#X<7!$`X+!sL&!#XC7{O3Q83O3S:!#X<641O3Q89O3S:|!sB43O3Q8?O3S:}O2S:~O2S;0O2S;1O2S;2O2S;3!#Sp4?O3S;4!s9$R!$D$-nO!%<t+;!#8:&!vv+Q;5!%WN/mO!%<t%M!$DM$;6!%M=9!tA%2f0Q;6!yp7!x#,!yw';4!s<1!#8E%!t4$7!#8E+!%WN77lf0Q;7!y~7!sy/:v!~x%wQ;!#5`22tO3S;8!v>0u!v>4!#En&!yh+Q;9!%WC/!v>-2tO2S;:!%M29!tA%!v>$:!v>7u!v>58!s<1!#8z%!t4$;!#8z+!%WC77qf0Q;;!v>7!sy/:w!v>%xQ;!#683]O3S;<!v>0w!v>4=!v>'!|Z'Q;=!%W8/!v>-3]O2S;>!%Lz9!tA%!v>$>!v>7w!v>5<!s<1!#6y%!t4$?!#6y+!#Fe8vf0Q;?!v>7!sy/:!#Kh$:yQ;1!#7,2DO3S;@!v>0y!v>4!#Su&!#3L'Q;A!%W,/!v>-4DO2S;B!%M/9!tA%!v>$B!v>7y!v>5@!s<1!#7n%!t4$C!#7n+!%W,77{f0Q;C!v>7!sy/:!#LT$:zQ;0!yV3eO3S;!%I|0_!v>4!$:m0!v>$E!%Vz/!yV/eO2S;F!%MH9!tA%!v>$!%I|7_!v>5D!s<1!yV&!t4$!#aM+!%Vz881f0Q;!%Iq7!sy/:!#M@$:{Q:~!#4-2oO3S;H!v>/!$Z/4nO!$Z~/S;!&'s&83Q;I!vG&83!#40'oO2S;JfJ!#40;!%M>$;!#`x40Q83!v9-H!s5&!#3z%!s~$K!#3z+!%M0787f0Q;!%v&41!sr&:!#MU$:|Q:}!|[3=O3S;L!v'/!$^b-!u}%!u{+!#XJ&89Q;!&47&89!|U+=O2S;NfK!|U<!#KV$;N!u{79!u{-L!s5&!|G&!s~$O!|G,!#KV78=f0Q;O!u{7!sr$:|!#CV22_O3S;P!ur/!$ce'n!$ce-S;!&:$&8?Q;Q!uo'?!xl+_O2S;RfL!xl<!%VP$;!#`:68?!uo-P!s5&!xl&!s~$!#`:+!%VP88Cf0Q;!#`:6!sr%:}!%VE8m!#@t$O3eS;T!#3J2!|2$U!v9/!$Ku$!#3J/V!s\'!%Vc&Q;V!%VH/!#3J-!{0$W!&4a9!tA%!vB$W!#3J6[!#3J4U!s<1!#3J%!t4$X!#3J+!|>9Hf0Q;X!#3J6!t75!#Dw+!%V=+!sG%S;Y!vU25JO3S;Z!vU0!%Uc&o!%Uc+!ys$!#xl$!%V?'Q!%V:1nQ8!$,z&S;!tC$oQ!%V,'m!%Uo$n!s~&!%V/&8Sp+02!&Wq$;\!t8%2Q1JQ2l!$tN$21O!$mk,!sG&S;]!%VM@;\!s:01!&nL%!$0f';!%L@$:S;_!t5,O1S;`O1Q!+&WM21!u8,Q;`!sa'!sd'8S!sd&;_g06UTS;a!$'@%!uQ+!z:&!tR+2O<!%X6$!vH$n!%XO+n!%XO&fO4S;bQ;]!+',-!#}O&;c!$::$20!$::122!uW%dO2S;eO2S;f!$Cz$!sX4!w@+2!w@/!s$%S;gQ28Q;cQ;f!s`5!v7-!vv+!tE&hO1S;iO2S;jO2Q2:!si$c!+'y%;cO!+'y&!s=$!+'yD!tD$!tI%!v?'20O2Q;eQ;jQ!+'}^!+'H+=Q;dQ;i!x}X2O1Q;h!x}>Q!xx%2!w1-!xx/2!xx'!++[$p+01hO4S;kQ;gg06V8S;lp+023O1!$vD&N!s6&O2S;!%|5$1Q!$O/+Q!$O&$!$?V%f!s6'!s+0Hf2!$O<+!s2;O4!%_Kc!$O9&!#HL$n!$Dj&;o!$O/^g02W_S;pQ11Q;nQ8iO3!%`]0;q!%`]/!$/tG!$ML&8[!#4A$f!$I},f!$A@&Hf!$M;?!w`&5!#6=$2f1f3!$/{&i3V4cstrpB213V!s:$A!s+$!#yG&9_Q52f0Q3B!#6D0oO2g0>[YS;r!s?4O6!%aw9!#8;$2!%aw$M!%aw:;!#]?,;Z!s5&!#:H$5JO2S;s!#:H'!%aw88Qf0Q;!&PE5!t%0!#:A'5JO3!s@%O5ODi3W2Z!$=5$Wf0O1Q9YQ9]O1!$Av'2W!$Av'!$@JbQ9d!$<G%!$@1:!$?f+f!$?C$S;t!$@11!$@T+!$@1&!$=e,;uQ;tQ!$@1/!$=`/8;!$@1F;u!$@1+!$?j4i!tQ%9YQ9jO1S;v!to&9YQ9kO!ua+l!$Aq-;wQ;v!s@'n!$Am08\!$?DC;!#5O'!y;$w!{V$;!s+$:f0Q!$?0_g079=S;x!$<29O6S;y!$<7M;y!$;>Sg05C1S;z!vJ'{Q9VQ9pQ!s8,|!$;L:Q!$?5;9sQ9t!z;'!#7>0!$^{C!ugE!$^AD!$]a,!$>I$!#5UO;{Q1FQ8[Q1Gf!$a8$;}!$[j$3!$\%-1Hf3!s='!$>m7!#5r3!#=X$!$>h$!#@i$!%ib$!$>m&20Q9^Q3Z!#AA$!#D4/!#J%%!~a2fOQ!#AQ$;kQ;gQ!#;k+;m!zP'1!zV7!#;H'!#;o23!s64!$d5$3O2S;~!#Kc%!#;W^!#:P$2N!#:P'!$ce'!xBC!|3;!#<m?M!s+$uO2S<0Q!+@h-O6!#<lC!$WBYLQ<0!uI'!%EF95O6S<1!+BwLQ2Qg03<E!w{$J!vY$!u='!{BLi3X4__x3!s4$X!~c0!s%&JQ;^!#=|$R!xa$!'@A$!~f+<!{^-4O2S<3f5O2S<4!{h&Zf4!#Ge-!{rA!s+$X!$L04!#mD%!#J9$S<5!{6%2Q!s0%2!#?C+f3f4fTO!%rV$@p!#?83!uQ05HQ2>Q9?!$m?29BO1S<6O2S<7Q9DO3Q!$m00!|>=!s+/;~f3!#Dk,!s2:S<8!|IE!{JW;n!{?R9K!{aZ;oQ!zt1!#6{DU!z_%!zaI!zY<;|Q;}Q!z$%4!$nu$<9Q<9!yz8!z$A9v!$Nu&!$\m$2!#S,-<:f1fO!#7B&!%}/$@!#B,$:uQ;TQ!#VM31nO3S<!#N>$!#VM%<:O!$i=1^!|b'!#Ev21n!#Ev+1n!#Ev79!#yl,<;!s5&!#rl%nO2S<<!#rl+nO!#ZY81b!t8'<!&786!t1/!#E~'1nO3!s@%p!'YF$!%nr&c!#]2%o!+bw8!#Yy+20O!%Z>-f3!#F}'1fQ11!#;,$2!#K$,!#Yt'!#WC$!wf&3!$ca-O3p+01c!%v{&!wS'!sv-3!sv7!#TC$<=!sy&!#4V-!#xS+Q1Yf5!tr'!'@6+!#[g,23Q<=!sg$O4g0>\<!t,,!sD$!t&&!#[206!tJ%>p!#4x%!#[2-6!#[2123O2S<?!#[2@<>!#Vw7!t6&@!#ZoY6O1Q<@!#TpD6!u1-!#Tp-6!#Zj,!v$%3!#WQ+3!#Zj&kO4Q<?!#Zg25O2S<A!#YS%5!#Zg27!uO%BO2S<CO2S<D!#B`$!sX4!vu+7!#Zg5<EQ28Q<AQ<D!s`5!vn7!tE&FO1S<GO2S<H!#Zg$<AQ<A!#Zg%<A!#Zg'!s=$!#ZgH5!tI%!v<+5O2Q<CQ<H!#Zgk<BQ<G!xuX7O1Q<F!xuE7!w1-!xu/7!#Zg4mO4Q<E!#Er%8!#Z_18!{`$!#=BF<!yx$!s<&<7Q9CO3!#=GC!#FZA9HO4O4f1Q!#=2G!#ZNC!#Yi,!#FBs4SO2S<I!#FB~!#FB0I!#FB&!#>1/!#\9$!#=gc8Z!#\O%3!#\O1!#E;$<3f6!#\\'4!#Dz9!#E$I8!#7K%!yU$S<!~V$8O!#Dx&:O1Q!s:%7f1f3f9fY!#>6'!#]<:!s~%4!#9R,2!z'$YQ51O!'ad%f5!#]['!#8m&4O2Q!#]V&!s:-O6O5O6O5i3Y2L9!vJ$Yi3Z2L8!s2$Zi3[3HS'!s3$[i3\3HC!s3%!&9O$0OBODi3]2NZ!s<$]f0O1n200112D01021112F1112!#GQ$DO=!&>~'O=Q2l!$zW+5i4S<KQ98O1O6OA!&?]32lp!%&@$HO2Q<Kp!$y@%!sH,!t/$G!s+$!&0k$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!&>Z$Q!s+$!&<o$S!s+$T!s+$U!s+$!wR%W!s+$!z7%Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ai3^3HH!#WL$^i3_2H!%jS$_i3`2H!xU$3`!%uM=!+4D$!#T@$!%sL$!#5:$G!&>D~!&>D]!s+$b!sd&c!s+$d!s+$!t|%!&:R$g!s+$h!s+$i!s+$j!s+$k!s+$!&=H$!&=2%!s+$o!s+$!&>3$q!s+$r!s+$!&;o$!&?;$u!s+$v!s+$w!s+$!&=g$!+w|$!+4m$!&;rW!&95~!&95'!xv$FpB013!va$!&8I0!s8$!w3$3!w?$!&87&!s+$!&81Yi3a2I!sh%a!s8$9f0!w}&9o").
Qed.

Ltac close_cmem := unfold cmem; split_conj; assumption.
Ltac close_smem := unfold smem; split_conj; assumption.
(* [comment removed for export] *)
Ltac close_sregs1 EL := unfold sregs; cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low tr_st1]; rewrite ?EL; split_conj; zreg.

(* [comment removed for export] *)
Definition Kst1 (pc : Z) (brk : bool) (st : ItSt) (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R' M', cregsN R' [] -> sregs (tr_st1 X st) R' [] -> zget_l R' [] kS8 = tr_hb st ->
    mpost R_segs M M' (sp + -136) (sp + -104) 0 0 -> cmem M' -> smem (tr_st1 X st) M' ->
    tr_brk X st = brk ->
    realizes R_segs (zcfg R_segs pc (zupd R' []) M' MD) T.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> zget_l Rb l kS8 = tr_hb st ->
  cmem M -> spure st -> it_trip_ok X 288 320 1444 st = true ->
  mem_arr 2 R_segs M (sp + -136) 16 (arr_get (t_count st)) ->
  mem_arr 4 R_segs M (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
  Kst1 97188 false st M MD T -> Kst1 97380 true st M MD T ->
  realizes R_segs (zcfg R_segs 97060 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#;u:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4g08n=S10g01S<S11g002]S12O1g01SiS13g00>=g01TIS14Q12O2S15O1S16g01TnS17g01VQg01WGg00;mS18g01XkS19g01YMS1:g01Z0S1;g00F1S1<Q!s%1g007@S1=O1O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1D!th$ZNf1!s/$[ES1EQ1DO1O3g0901S1Ff5f4O2g091hS1Gf7f6f5O3Q18Q12g01[gS1Hf7f6g029VS1IO3g0;XWS1Jf8!sn&3^S1Kf6O1g095Sf:O1Q18g00;MS1Lg0=3Og09<Yp,2tyg09>QS1Mp,2lfO1p,8lens_ofsp,2nxg08:n!sB$!s@05codesp,4bitsO4S1Ng07;M!sO;O3S1OO6S1Pg006bS1Q!vb5FVS1RQ!v^%SO1S1TO1S1UO1!s$%S1VQ!s]4!s%$R!s+$!wE&WO1S1XO1S1Y!s^'Z!s,%[!se-R!s/1RQ!s^%\O1S1]!sU%^!tG'O1S1_f;O5g02YVS1`O3g02GgS1a!sx'!tJ&bg02AjS1cf9g000MS1dp,2spg02D<S1e!u&1!y:$fO1S1g!t5'hO2S1i!s|$!yS$jg000jS1k!xi$0IhS1lf<O1O2O6Q!tM&!vN$mQ1cf:Q1dp,1p!vE1!uX+RQ!v6%n!uO,!tD%oO2S1pQ1_Q!t7&=5JS1qQ1Pf=O2O2O6g0>^2S1r!v`@R!s21!vj$sO1S1t!t7'u!s,%v!s6'w!tR'g06mfS1xf>f;f:f9O6Q!t;<R!uR1t!uD1!s$,Q1`f?f<f;f:O6p,1Cg05CNS1y!{\$!{8=2nx!{=&p,2cfp,2wfp,1pp,2pb!x=$p,3ret!zK=!x|&zO1S1{O1S1|O1S1}!s<%~O1S20p,2zcO>Q!t\m!sz&g02INS21Q1cg02K6S22p,2fxQ1c!x'=<Q1uO1S23!vX%S24!ve,S25g02L[S26fAf@O2f?f>O6f=O3f0!yD$3G9S27g02?hS28g00?=S29f0O2S2:g03GTS2;f0g05E@S2<O2O2Q27Q28Q29!uo$f1O1O2Q2;!s4+!vz:!s%/BO1S2=!xa1S2>O1S2?O1S2@O1S2AO2O2pB1000i201ipB1120Q1!tO%:Q!tf&FgS2B!tf3c!tf0c!tfK!s%42@!ts1!s$3S2CO1S2DO1S2E!t~,!ty:HO!tv3w!tv0!s4%Q!up/!sp&!sV&!yz+O2Q28Q1d!#7T62Q2<!sF%29!s;/8!s3'Q1VO2!tk1!sN,O2S2F!sS$2lf!t01f1O2O1S2G!vh$!#3;'!|@%2HO1S2IO1S2J!w},11s!u8$!#:a$5J6S2K!#:W%5L2O3!v&%!tg,!s~%SO1S2LO1S2M!vM%18Q12!|Y&Q1QQ!t;%NO3!u<$F!ub$GQ2N!vT01!vd,Q18Q!tG,MnO3!tD3AO1S2O!sV+28!s<$=O1!#;l&!v_%!tP%2J!v~,2nx!wS,2nxg05Oj!t8$!xF%BO2g03LiS2P!u='2pb!#8;%g05QgO2!#>_&!sA2SQO2O3O2!#>|&5U<S2Q!#8s$jO2Q29O3Q2;!tU$1p!tT,!sc$U\O2S2R!#4Z$!to,zcQ20O2p,2s!sX+g05W!xB%!}N$SO2S2T!s_,!sR$!|KT2D!|HCUO1S2V!uU'Q2Q!t7&!uQ,P!w'$Rg05Y1!w8&T!ua%!v3,0W9S2W!#7|&!#=<$!#3`$2!s;%!y{'!vE$!s7$!||%!#8U=!uRD!u1$X!uWAO!u[$YO2O2g05Z\S2Zg05\FS2[g05]nS2\g09B6S2]frfqO2S2^O1Q2[Q2\!v1&1Hfrfqg057OS2_O3Q1NO3!sJ;3jS2`O3Q1O!sJ<1ffS2aO3g007eS2b!ze'!sV;7B6S2cO3g09Cm!#;2%1pO2S2d!sZ=CZS2e!sZ$E\!sZ0f!sZ<20>S2gO3!}&'!sO=1bS2hO3!xW$!sO@3FS2i!u`$C_S2jg02[_S2kQ1bQ1NO2!t8+2S2l!sl%!si44jS2mO3Q1iO3O1O2!s$3Q21Q1cQ!#=:,25Q26!x;%fpfoO6fnO3flQ2^!t&,sfrQ!x:+!s=,tfsQ!x,+!s=,uftQ2aO3Q!ws-!sD,vfuQ2cO3Q2d!s=/wfvQ2eO3Q2f!s=/xfwQ!w+1!sB,yfxQ!vw1!sB,zfyQ2iO3Q2l!s=/{fzQ!v>+Q2Z!wN3|f{g01]NS2nO3!#4'$sp!t-$~!w>%oO3S2p!x/5!s_%`VS2qO3p,3vgp!xV7!sM%b:S2r!sM%t!sM>hJS2s!tU$!#H57!#G|'S2tO2S2ug055NS2vQ1b!#<d/O2S2w!t5=kRS2x!ud&!t2&ZO1S2yO2S2z!s^=m6S2{O3p,2pb!zL4!sI%nZS2|!t%1!u5+!#I0'{O1S2!#F&$2~!s,$30!s,%1O2S32!{/3!{%;|f{O2fzfyO6fxO3f9Q2p!t_,}f|Q!wb/!s@,~f}Q!wU/!s@+p+01@f~Q!wK$2w!s@2A!sE$Q!vY$2z!sC2B!sH$Q!v>-!sE0C!sJ$Q!v:$32!zH7p+01D!sQ$g09GKS33!~v$4oS34p+01EO1O3S35!wc4!s_/7>nS36!s_$K]S37!s_+!s\@55kS38!s\$`]S39!s\I9HoS3:!s\$dDS3;!s\I1eBS3<!s\$UES3=!s\Jc^S3>!|$&pQ2vQ1mg00]5S3?!sh'2O2!slCinS3@O3Q2kQ1bg00^iS3A!sf,!{92!sa/282S3BO3g09JSS3Cg00bQS3D!sc'1!#6{4!zt:!s|,O2p!yO+O!s>$@O3f|Q35!tQ0E!sX$Q36O3Q!x@%F!#5P/!s8$!sO$Q38O3Q!x-%G!sJ4G!sO$Q3:O3Q!wt%H!sJ4!sO%Q3<O3Q!wb%I!sJ4I!sO$Q!wU3Q!wP%J!wP'!sZ0J!s_$Q!wC,Q!w>%K!w>%!sR0K!sW$Q3BO3Q3CQ!w&%L!w&%!|E+g02@DS3EQ1c!sU%2j!#7`$20O2S3FQ20O4S3G!x~+!sQ,!#4G:!#As1HO1S3!s'$I!#6s%3J!#Ak/3KO4!z,,aQ1b!t[,uQ1[!#^'$6!sI:32Q1V!#X[&9LB!#TM=wfO4S3LO2S3M!sv,g02F@S3N!tC,z!wU/!#Ii%O2S3O!tv-!sV-!#;2-!uo+s!uU,PO2S3Qg09N5S3R!#=n&!sqM!#]z$3S!s,%TO2S3Ug09OcS3V!st5!v<0g09QQ!#Bt-3Wg099:S3X!s`&g00Ai!s2$Q!v8%Y!v8%!so5S?!so0ZQ!sj/D<!sj/[O6!#Ax4!}}>L!{%%!}}$!{H%!}}%HO3p+01CQ3G!z6,K!z6$3KO4!tq0L!yC0!sA0M!y;&3MO6!w4,NQ2zQ3OO4!s9,OQ3QQ!wi-!s@,PQ3UQ!w5-!t-0QQ3W!v+,Q3Y!tN2RQ!vL/Q3[O6!#:U-g06g=S3\g003;S3]p+01VO1Q3LO3S3!#JC'g09TmS3_Q!#Ph&!~0&V!#X9%R!s%u2IO1S3`O1S3aO1S3b!}l/c!s,%dO1S3eO1S3f!~4/!s$9S3g!#N^,!u7,O2Q2;!uF12?O1S3h!yT&1!|<,!uw/9!sW'29!#5S'!s;,1NO3!sb0!tD&?!tD+!s@-!~F$!sB8!#Y0/Q1j!~k%i!u=,1kQ12Q1lp+01XO1f1O3S3j!uJ&j!#Z~/i221jpB112!t-<_!t-%k!t-2g00mLS3!t31m!t3&mQ!#\}3!t--8!se$6cUS3n!tx,!w=%1j!#=D0!sH%3!sH/_!#L~6!~+>Up+01T!~+%S!{f$!~+%Q!~+%KQ3^Q!{,5WO1Q!y47W!y41!sM$!y++!x|6X!x|7X!x|-!xt0Y!t+%!xl0Z!um%2Q!xR;]!wE'o!th&o!#`R4!sg%!x33!vw&^!sg'p!sg&p!x-6!wW0!tG+!wy&!wt6^!wt+g09VRQ27!v<&!#[m'!#=C3!s%5zO1S3qO1S3r!}v62S3sQ3W!#Z:$1dQ3WQ2vQ1b!#53+O2S3tO2S3uQ!#ZV$O1S3v!tZ03sQ3Z!si,ZQ!sW%w!sW-x!xs-WO2S3y!s7&3u!#]>%S3z!sJ-ZO2S3{!sJ'w!sJ+|!s9$;!sJ$!tp,!sK$!#74'1VO2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O!}Y$3vQ44!{_>`p+01_!{_%^!wv%!s>$\O3f0!sd'7Q3xQ43!sm>dp+01c!sm%bp+01a!sm%`!sm%!sd%7Q3yQ4!}=?hp+01g!sm%fp+01e!sm%d!sm%!sd%7Q3zQ41!sm>!yr$k!sm%jp+01i!sm%h!sm%!sd%7Q3{Q40!sm=20p+01o!sm%np+01m!sm%l!sm%!sd%7Q3|Q3~!sm>4p+023!sm$2!s'$1!sm$20!sm%|Q3~g0=7>Q1PQ1VQ1[Q1_p+028!t:%6!y#$!yN+!st$8!#3g'!s5'!y&$!xa%!sR%!#Y8%!#JT$!sW'8!s5,Q2J!sW129!#4#$!sR-!s5'!sk/!sY0j!sv-!sc-S45!#IZ$!sr-A!tF?=!uK1!s5'!#4Q%!sO-?!sO-!sg/;!sg1;!sg6!sR&g0196S46!sW0!s5+!sW897IS47!sW17!tq9bg009[Q1PO1S48O1S49Q!sa22j!s8&9O1Q49O2g0=98S4:Q48!~8%4;!#lS+!~j%j!#[\$!uv,g09k_S4<!vJ-!wF-O2g014bS4=!xu,!wU,O2Q!s?-45!s8$1_O!#o,+g0=;3S4>!uZ+9O3g06kbS4?!#7l&!u9'g00MP!ug&@!#=-$!u&$1d!z[&:!#Cr%!#cQ$4A!#r9$2!#9Z1]!sQ'4AO3S4B!xO21dg00[=!t6&CQ4BO2S4D!wS&DQ1[!wL-!uQ'!#?j&YI!s^&EQ4DO3S4FO!zR$4F!zK&!s$%!#:g'000Q10!$-P$<GS4Gg01E^S4HQ1P!ul%2g01:iS4If0!#QP$PQ!v8,Df1O1!#>9$2:!#X+%!sD,?!sD%?!sD-!ub61<_!u&$Q3Df2!vW%J!uc&J!#BM&4K!s],!xU,!sU%!}%%f2!|~+S4L!s:$!tF$;!tP$!sP%!up3i233st'pB1123O2!s$9!t~0!xU%9O!#4A/9!#4AC9O!#4A/9!#4A>!sR,!s5'!sk/O!#4A69!{y+!sJ$S4M!{j&!sr,A!tF?=!uK1!s5'!#4A99O!#4A8!sg,;!sg6!sR'!#4,$!sR+!s5+!sR87!sR17!tg84!sO4!#3}':!#3}%Q!#3mB9O1Q!#3h'!vm2!#3J0!vw-!#3c1MO!#3c3Q!#3^$9!#3^%Q!#3Y1!tm$!#3O7;!#3O0N!#3O=;O1Q4NO3S4O!v]21dQ4CQ4OO2S4P!va&P!#3E=Q4EQ4PO3S4QO!#3;$Q!#3;AQ4GQ!#31':O2Q!#3+D;!#3+?;!#3+-!~S%!~'/<!~'>!}|?!#@@=!#9@%2p+02!w[$6!#@@$5O3f0!{I-!w]'O!~W-;!~WD<O!~W0<!~W?!sR,!s5'!sk/O!~W7<!zh+!sJ$S4R!z^&!sr,A!tF?=!sR-;!s5,!~W:!sO&!~W4!sg,;!sg6!~W1!sR+!s5+!~W=!sR,7!tg84!sO4!~W+=!~WK<!~W/!vm2!~W7!s?64RO!~W;<!~W:=!~W<>!~W1S!~W>>O1Q4SO3S4TO!~W8TO2S4U!va&U!~WCUO3S4!t;$8Q4V!~WO=!~WH>!~W@>!~WA?!~W\!}N9=!}N1=!}N?=!}N1!sk2O!}N7=!y_+!x6&W!yU&=!}N1=!}N?=!}N1=!}N<=!}N:=!}N1=!}N?=!}N1=!}N?=!}N1=!}N<=!}N4>!}NK=!}N/!vm2!}N7!s?64WO!}N;=!}N:>!}N<?!}N1X!}N>?O1Q4XO3S4YO!}N8YO2S4Z!va&Z!}NCZO3S4[O!}N%[!}NO>!}NH?!}N@?!}NA@!}NX!#<}=!#7-%2p+02!zt$:!#<}$9!#<},!~%1?!~%1?!~%?@!~%1@!sk+@!~%<@!z:+!sJ$S4\!z0&@!~%1@!~%?@!~%1@!~%<@!~%:@!~%1@!~%?@!~%1@!~%?@!~%1@!~%<@!~%4A!~%K@!~%/!vm2!~%7!s?64\O!~%;@!~%:A!~%<B!~%1]!~%>BO1Q4]O3S4^O!~%8^O2S4_!va&_!~%C_O3S4`O!~%%`!~%OA!~%HB!~%@B!~%AC!~%Z!|s4A!|s1A!|s+A!|s<A!y++!sJ$S4a!xz&A!|s1A!|s?A!|s1A!|s<A!|s:A!|s1A!|s?A!|s1A!|s?A!|s1A!|s<A!|s4B!|sKA!|s/!vm2!|s7!s?64aO!|s;A!|s:B!|s<C!|s1b!|s>CO1Q4bO3S4cO!|s8cO2S4d!va&d!|sCdO3S4eO!|s%e!|sOB!|sHC!|s@C!|sAD!|sV!#;t=!#6-%2p+02!#Gm%!#CE%!#Qs09!ti'!}N-C!}N+C!}N<D!y_+D!x6%f!yU&D!}N1D!}N?D!}N1D!}N<D!}N:D!}N1D!}N?D!}N1D!}N?D!}N1D!}N<D!}N4E!}NKD!}N/!vm2!}N7!s?64fO!}N;D!}N:E!}N<F!}N1g!}N>FO1Q4gO3S4hO!}N8hO2S4i!va&i!}NCiO3S4jO!}N%j!}NOE!}NHF!}N@F!}NAG!}NX!|>4E!xO+E!v~%k!xE&E!|>1E!|>?E!|>1E!|><E!|>:E!|>1E!|>?E!|>1E!|>?E!|>1E!|><E!|>4F!|>KE!|>/!vm2!|>7!s?64kO!|>;E!|>:F!|><G!|>1l!|>>GO1Q4lO3S4mO!|>8mO2S4n!va&n!|>CnO3S4oO!|>%o!|>OF!|>HG!|>@G!|>AH!|>T!#:d=Ep+02D!#:d$Cp+02B!#:d$A!#:d-!|q'G!y&+G!tm$!xu%G!|n1G!|n?H!|n1H!|n<H!|n:H!|n1H!|n?H!|n1H!|n?H!|n1H!|n<H!|n4I!|nKH!|n/H!vj+H!|n;!s?6!wQ+!se4!}+:H!}+:I!}+<J!}+1p!}+>JO1Q4pO3S4qO!}+8qO2S4r!vw&r!}+CrO3S4!$qF%4s!}+OI!}+HJ!}+@J!}+AK!}+V!{e4I!{e1I!{e<I!{e:I!{e1I!{e?I!{e1I!{e?I!{e1I!{e<I!{e4J!{eKI!{e/I!z~+I!{e;I!{e>!se4!{e:I!{e:J!{e<K!{e1t!{e>KO1Q4tO3S4uO!{e8uO2S4v!vw&v!{eCvO3S4wO!{e%w!{eOJ!{eHK!{e@K!{eAL!{eR!#9i=Ip+02H!#9i$Gp+02F!#9i$E!#MO1=!te'!|@-K!|@<L!|@:L!|@1L!|@?L!|@1L!|@?L!|@1L!|@<L!|@4M!|@KL!|@/L!{Y+L!|@;L!|@>!se4!|@:L!|@:M!|@<N!|@1x!|@>NO1Q4xO3S4yO!|@8yO2S4z!vw&z!|@CzO3S4{O!|@%{!|@OM!|@HN!|@@N!|@AO!|@T!{71M!{7:M!{71M!{7?M!{71M!{7?M!{71M!{7<M!{74N!{7KM!{7/M!zP+M!{7;M!{7>!se4!{7:M!{7:N!{7<O!{71|!{7>OO1Q4|O3S4}!{79}O2S4~!vw&~!{7C~O3S50!{7%50!{7ON!{7HO!{7@O!{7AP!{7P!#8O=Mp+02L!#8O$Kp+02J!#8O$I!#8O$!{j-O!{j:P!{j1P!{j?P!{j1P!{j?P!{j1P!{j<P!{j4Q!{jKP!{j/P!{'+P!{j;P!{j>!se4!{j:P!{j:Q!{j<R!{j051!{j>RO1Q51O3S52!{j852O2S53!vN%53!{jB53O3S54!{j&4!{jOQ!{jHR!{j@R!{jAS!{jR!zx4Q!zx1Q!zx?Q!zx1Q!zx?Q!zx1Q!zx<Q!zx4R!zxKQ!zx/Q!z9+Q!zx;Q!zx>!se4!zx:Q!zx:R!zx<S!zx15!zx>SO1Q55O3S56!zx96O2S57!zx&7!zxC7O3S58!zx&8!zxOR!zxHS!zx@S!zxAT!zxN!#7b=Qp+02P!#7b$Op+02N!#7b$M!#I31;!ta'!{S-S!{S?T!{S1T!{S?T!{S1T!{S<T!{S4U!{SKT!{S/T!zl+T!{S;T!{S>!se4!{S:T!{S:U!{S<V!{S19!{S>VO1Q59O3S5:!{S9:O2S5;!{S&;!{SC;O3S5!%LK%5<!{SOU!{SHV!{S@V!{SAW!{SP!zJ4U!zJ1U!zJ?U!zJ1U!zJ<U!zJ4V!zJKU!zJ/U!yc+U!zJ;U!zJ>!se4!zJ:U!zJ:V!zJ<W!zJ1=!zJ>WO1Q5=O3S5>!zJ9>O2S5?!zJ&?!zJC?O3S5@!zJ&@!zJOV!zJHW!zJ@W!zJAX!zJL!#6u=Up!~}$2p+02Sp+02!$xF$2Q!#6u0!zn%W!z}1W!z}?X!z}1X!z}<X!z}4Y!z}KX!z}/X!z>+X!z};X!z}>!se4!z}:X!z}:Y!z}<Z!z}1!$f~>ZO1Q5AO3S5B!z}9BO2S5C!z}&C!z}CCO3S5D!z}&D!z}OY!z}HZ!z}@Z!z}A[!z}N!yt4Y!yt1Y!yt<Y!yt4Z!ytKY!yt/Y!y5+Y!yt;Y!yt>!se4!yt:Y!yt:Z!yt<[!yt1E!yt>[O1Q5EO3S5F!yt9FO2S5G!yt&G!ytCGO3S5H!yt&H!ytOZ!ytH[!yt@[!ytA\!ytJ!#5q=Yp!~M$2p+02Wp+02V!#5q$U!#5q17!t]'!zO-[!zO<\!zO4]!zOK\!zO/\!yh+\!zO;\!zO>!se4!zO:\!zO:]!zO<^!zO1I!zO>^O1Q5IO3S5J!zO9JO2S5K!zO&K!zOCKO3S5L!zO&L!zOO]!zOH^!zO@^!zOA_!zOL!yF1]!yF4^!yFK]!yF/]!x_+]!yF;]!yF>!se4!yF:]!yF:^!yF<_!yF1M!yF>_O1Q5MO3S5N!yF9NO2S5O!yF&O!yFCOO3S5P!yF&P!yFO^!yFH_!yF@_!yFA`!yFH!#4m=!vP$\!#4m$[p+02Z!#4m$Y!#d;&!yy+_!yy4`!yyK`!yy/`!y:+`!yy;`!yy>!se4!yy:`!yy:a!yy<b!yy1Q!yy>bO1Q5QO3S5R!yy9RO2S5S!yy&S!yyCSO3S5T!yy&T!yyOa!yyHb!yy@b!yyAc!yyJ!xg7a!xg/a!x$+a!xg;a!xg>!se4!xg:a!xg:b!xg<c!xg1U!xg>cO1Q5UO3S5V!xg9VO2S5W!xg&W!xgCWO3S5X!xg&X!xgOb!xgHc!xg@c!xgAd!xgF!#3`=ap!}<$2p+02_p+02^!#3`$]!#3`$!yB4c!yB/c!x[+c!yB;c!yB>!se4!yB:d!yB:e!yB<f!yB1Y!yB>fO1Q5YO3S5Z!yB9ZO2S5[!yB&[!yBC[O3S5\!yB&\!yBOe!yBHf!yB@f!yBAg!yBH!wC1e!wC:f!wC<g!wC1!$eU>gO1Q5]O3S5!$eU85^O2S5_!wC&!$eUB5_O3S5!$eU%5!$eUOf!wCHg!wC@g!wCAh!wCD!}]>ep!{n$!}]$cp+02b!}]%a!}]$!wv/g!wv:h!wv<i!wv1a!wv>iO1Q5aO3S5b!wv9bO2S5c!wv&c!wvCcO3S5d!wv&d!wvOi!wvHj!wv@j!wvAk!wvDg02[AS5e!uE$:!%dn$!vZ$1!uH$!%~A'!#Bg%jO!#By2kO1!%~g,2f1!t4'i241zpB0124f!%RY,g0=<d!sU'6!t27i!t24j!t21!%SN-!t:%g077_S5f!u<$!#7e2!u&%12!#8X5k!#8X-k!#7q'k!vN%S5gf0!#8F9!sS2S5hO2S5i!#8L%!um&6!%p,-!tV%S5jg0=>YS5k!s=-!v$$!tl4j!tl/j!t?+!sn$O2Q5j!tj:!sQ4!#:2&!v?%5i!v'9l!t=/l!sj+l!t=&!uA/!s:&!v<$!uf-0!sK&!v'%lQ5kQ5h!uS15g!so0!w0&Q5l!sp&g09XNQ!%bl1VO2S5mO2S5n!~24Lf1O3S5!%^D%5!%^D6g02N@S5p!%j$$2jQ1i!%oK73qO1S5q!%gL%5rO2S5sQ29!t<$2!&EQ$0ES5tg02OmS5ug05>8S5vg05>dS5w!&;8$?MS5x!sT%;GS5yQ5yg03;fS5z!t#%{O2S5|Q!sV$Q!sQ$Q5yQ!sD$2S5}!s9'zO2S5~O3S60O3S61g05A@S62O2g02C\S63Q5uO1O3S64Q1!s3%g05AlS65Q12Q!s+-g02PYS66Q12f2O2S67f2g02^HS68Q12O1O4f2Q!s2+S69f1!s5/:g02Q7S6;!s8$g02QUS6<g02R9S6=!s;'RdS6>g02SCS6?Q6?g02ScS6@g02TCS6AQ!sQ&Q6>Q!sG$Q!sB%gS6B!ts%W_S6C!s1%URS6D!w=$Q!%a`3!%au4A!w{&6EO1S6F!%ak2S6GO2Q!sv%2SO2O3S6Hg02V5S6Ig02V\S6J!t;$?O2S6KO4g02W?S6LO7S6MQ1EQ6?O1Q6<!u:7Q!uQ9Q!uL$Q!uG$Q6K!tM'0O2S6NO3Q6IQ!tC&=O2S6OO4Q!t>%P!t>,!t#@!sv%9O2S6Q!st$!t8%O!s@&1h!u_%R!t#&O8O8g02XB!sz,@O2S6Sg02Xdf0f2g01EDS6TQ1LQ1`O!%f|$Lg02Z6f0f2O2Q1`O3dg02Zb!tJ%f1O3O4S6Ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#3M$9S6V!u5$2Q28Q1dQ6G!wz$S6Wf1!#<V$1df!vg'X!s:'29!s=%1hO2S6Y!#;258!s+$9S6Zf!&Qq$!&R+$!%aN%21O4i2:7__arith!tu$:Q!#;_$!#4`$!tS%[!tg&5sf0!#5O&S6\!w@$!}:%!}B'Q!|~%1O2S6]Q!|J&!yYYO!xM$!x^%VO2S6^!yC+_!yCJ!y215r!y2%`Q!{f$\<S6a!yj,1bO2S6bQ1CO3S6c!yV+Q6SQ6U!xQ%!xE%!x<%!x4%S6d!v:%f0!tt&e!ws&1!t>$Q6[!#7>/8S6f!wP$!wK$1oO2!w;&2Yg02\_S6gO6!vs5!#4D$!vn,!ul@!{~%Q!u8&!u6;!yV&29O2f0!tS%S6h!xk&!x`&:!xY%!t^hc!t^I6[!t^,Q2YQ6gO6S6iO:g02^fS6jQ17g02DZS6k!#:z%kf0Q1iQ!#:U&O7i2;1M!u1$;!s?05g02`QS6l!s_'!sD06g02b<S6mQ17Q!t'+l!t'5<1X!t'$<!#=c$2g0;b3!#?p+o!#He/6n!|48!|&Cg03EnS6o!|FV!#97'!tO&p!wE$!#6h+q!}-NJO2S6r!sa+sO7S6t!}3,!tmWQ!}4$3<ES6u!t>'pO3S6v!t5+w!siBv!tp$!te'!}[GxQ1!#L<1f0O2S6y!}p&!u^$zO2S6{!#BK+2jf!x80|!#6s$6|!#L_%!~51}f0!xo%30O1f`!~7'!#M\3!#6V$6nO2S6~!sx&~!%|H%!#PC%op+02nO2Q11!uz%!}K%1H!t+$!sH$Q1|O3!s;$8Q12f0!&8v'32O1O1O3!}p%p+01Ug02ccS70!t+%!sg&O2Q1|O2S71g02eHS72!t'2O6!#N:%71!t',!#?A$3!t_01!s_$Q3q!t_1!#Fp,33O1O2!tb/WQ!t]+!se%O2Q3qO2S73Q!tX%!s|-!tX,!&<%/!u`$2!t[2!sb%Q1S!t[11!&=<234!#JD%!tc-Y!tc,!sm%O2Q1SO2S74!tc&!t+-!tc,4!t+63!t+'!tk03!sj$Q1X!x%2=p+035!w|1[!t[,!s]%O!s_$2S75!t[&!st-!t[,5!st&4!wm44!sZ$Q3`!tK2;p+036!tK1]!tK,!s]%O2Q3`O2S76!tK&!st-!tK,6!st&5!tK45!sZ$Q1f!tK29p+037!tK1_!tK,!s]%O2Q1fO2S77!tK&!st-!tK,7!st&6!tK4!sq%Q2H!tK2!}c$8!tK1a!tK,!s]%O2Q2HO2S78!tK&!st-!tK,!%Kj%!uA%!tK0!s=$6Q1A!tK2!v_$9!tK1c!tK,!s]%O2Q1AO2S79!tK&!st-!tK,!%cJ%!uA%!tK08!sZ$Q1@!tK2!{]+S7:p+01e!tG,!sY%O2Q1@O2S7;!tG&!sp-!tG,;!&O/$!t@/!wI$8Q2I!t@0!&Ov%!tB'<p+01g!tB,!s[%O2Q2IO2S7=!tB&!sr-!tB,=!&Pj&!tD/:!sU$Q3!xP22z!tB,>p+01i!tB,!sY%O2Q3!xL$?!tB&!sp-!tB,?!&RK$!t@/!{N$:Q1{!t@2w!t@,@p+01k!t@,!sY%O2Q1{O2S7A!t@&!sp-!t@,A!&T&$!t@/<!sS$Q1W!vx2!&To$!tC'Bp+01m!tC,!s\%O2Q1WO2S7C!tC&!ss-!tC,C!&Ud'!tF/=!sV$Q1>!tF4g!tF-Dp+01o!tF,!s\%O2Q1>O2S7E!tF&!ss-!tF,E!&WF'!tF/>!sV$Q1!&nw%!w,1o!tH,Fp+021!tH,!s^%O2!s`+2S7G!tM&!sz3!tR,G!sz$!tO0?!sX$Q1]!#9A1i!tJ,Hp+023!tJ,!sY%O2Q1]O2S7I!tE&!sp-!t@,I!&_v$!t@/@!sS$Q1n!ud2l!t@,Jp+025!t@,!sY%O2Q1nO2S7K!t@&!sp-!t@,K!&aO$!t@/A!sS$Q1Y!uZ2!&b;&!tE'Lp+027!tE,!s^%O2Q1YO2S7M!tE&!su-!tE,M!&c2,!tJ/B!sX$Q2L!tJ2!#BO%3S7N!tM'Op+029!tM,!sa%O2Q2LO2S7P!tM&!sx-!tM,P!sx,!tM0C!sX$Q1?!w32f!ul,Qp+02;!tE,!sY%O!#Y$%7R!tE&!sp-!tE,R!&fS$!t@/D!sS$Q1RQ3HO1S7!#@212d!tH,Tp+02=!tH,!sa%O2Q7SO2S7U!tH&!sx&7!#?v/U!&h4$!tH/E!sS$Q1\!t@2!&hz+!tG'Vp+02?!tG,!s`%O2Q1\O2S7W!tG&!sw-!tG,W!&is/!tN/F!sZ$Q1z!xY2O!tG,Xp+02A!tG,!sY%O2Q1zO2S7Y!tG&!sp-!tG,Y!&kS$!t@/G!sS$Q1T!t@2N!t@,Zp+02C!t@,!sY%O2Q1TO2S7[!t@&!sp-!t@,[!&m+$!t@/!tE%Q2}!t@2Jp+03J!#>#/3@!tD,!s]%O2Q2}O2S7\!tD&!st-!tD,\!st&IO1O3g02g2S7]!#sz,fIQ63Q15O1S7^!u2,p+03Eg02h[S7_Q1;!&|3$7`!|#$!#b;-!'34=!#b\1!#ga$c!#bQ2!s$=S7ag02i>S7bg02iZS7cQ7`Q7aO2d!uB$j=S7dQ!tn&WO1S7eQ1QQ7SO1S7fQ7bQ7cQ7eQ7f!sX$S7gQ7_Q!sK%1zO1S7h!sK-h!sK&i!sx'{O1S7jQ1Q!u+$S7k!sS'jQ7k!sS&lg0>_gg0>a[g0>cOp!{J$!xR%!#BX$JO1Q1!$&t51dQ25Q1mO2Q26fJQ5tQ15g00>]S7mQ14!y#$<!&TD$7nQ1d!#6b,2S7oO4Q7^O!&AT$!y$'!{l%!yL'g0:ZXS7p!tA,!&J0024O1S7q!w5,rfI!tU%Q!tP+!tH$!u@/!tP,s!tP&S7t!yN2!w+$!yA2R!yM4R!y231!ye17SO1!s$KS7u!wc'`Q7u!y7&61eS7v!xb-]O1S7w!xb-w!x5&x!sK-TO1S7y!sK-y!sK$Q7gg0>eCg0>g7g0>hk!xZ/!#TX&!xX:7r!xX3!w%,1sg07ZkS7zQ7`Q4=f0Q2Q!w<,K!w<1{Q2O!#tY$O4!ws67{!y-'!y0A67mS7|!y06RQ!y$,fIQ1sQ!tf'!#W4+QQ7s!tU+S7}!#fv&j!y?/!#XR'7~O2S80Q!y=4g07[RS8!vS$7}Q80g0>j_Q7~Q6xQ!#Xj,KO1f{!#Xj+O4g0>lPg0503S8!|u-O1S83Q80Q2!}=$JQ26!{751sQ80O4Q7tO3S84O2S85Q!#5P3!}x8!#[&'!ud1!%=6/O2S86!#va$8!#zt%f0!vG%!wA'77DS8!sr'80!sS&!#XK'!uD+2O2p-0Q!#a@V!#_L;qg03LES88!sE7f3O6S89O7!#jHIQ!#a[08:!#_:Bi2=4__p!#o3$=S8;!uV&27Q6y!#n^+f1O2S8<!#nP3=S8!|'$8Q86Q3hO2Q86fKO3!y/%g0>nLQ1bQ7~!w~-!#hT`pg03FRS8>Q6b!#hYC;!~c,b!#h^,8;Q!u,'!yF,2JO2!{D0!u;&S8?!x_C!#clA8>!wY,!wTA!w@$;Q2j!#Gg,2S8@!#qe$1128!}8/O1!}6&6O4g03=SS8AQ83O1S8Bg0=h8!w;-8?!'Jy$3<hS8C!{E$BQ2!$N]$g05;jS8DQ29!{R/S8E!sH$g03>3S8F!}a$!tn$12f0i2>1x!u+$>!s9%!#~t$>XS8GQ2;f1!|r$1i2?1y!sM$?!sS&8BQ8Eg03@cS8Hg03AHS8I!t&&12Q8AQ8A!#QR$!sV%!s1-8IQ6T!sK%f0O1!}v&>S8JQ83Q8EQ8H!sD$!su'82!sd0A!s:$DQ!'GV$!s<%g05<i!vF-!ze-!t8$!v-0KO<O<Q2OQ2O!sE&2OO2O<g05=V!v\2Q2P!$7O%!s>2!#D3$8E!s;-3!#h+'!tM,29!sR/29O!$Iw$!wl/!%Fu$12p-0!s%%!um&!$&1+!$%~&!|p%f!s632Q69O4S8LO4!#o-DKaS8M!#50N!#5$94O6S8N!#n{Bg05BJS8O!$#M%2LO2S8P!#mA'!tBR5O6S8Q!#p?C8O!#vn+S8R!t7$!$%uB!tVP6O6S8S!tVA8P!#o}1!#8IIOQ8>!#rN&OO2!$%o,!#3z@!s+$9!#8N$i2@4__p!|&%@i2A4__p!#@/$A!y|3!{F$f!#M8'f1O3S8TO2S8UQ27f3!#QU+9O3S8!&Gl&f5Q28f!#tB$O2Q2;f!t~%!$%%:!#9]$!s+$@!s+$Af!'Ie-!{q&!%EE%8!s5,!|O%!}5/!sJ%!s2+f1f2f}O7!#6B$i2B2z!#8@$Bi2C2H!s2%CO4g0=i?S8W!#:f%1Q!#UM$8X!#|=c!#:bJ29!#:]/S8Y!#?kr89Q6s!z$Lv!#yP+8X!z$-!y~F=S8Z!#?H'f1Q6zO!#w3&8X!#w10!#?F&[!x^7K!x:-!#=D/O5Q28!#CA+!tn$2!vMw!#|jJ3hO2S8\!~+_AO2S8]!#4F'^!w0I!w,/!#>v$!#z:%;f!$ov$S8_!w65!w31!#G}1L!#G}2`O2Q8`fL!wD'i2D1H!s1$Dp+03DQ87Q2]Q85Q7^O2S8aQ!$QT'1H!s=%!'H'+S8b!sE7!'H3&S8c!sE7!'H;1S8d!sL7!'HC&S8e!sE7!'HK&S8f!sE7!'HS/S8g!sJ7!'H[/S8h!sJ7!'Hc&S8i!sB4!'Hh&S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2S8pO2S8qO2Q8!t-5nO3Q2oO3S8r!tM7!'D1,S8s!sH7!'D9,S8t!sH7!'D>&S8u!sE7!'D@&S8v!sE7!'DB+S8w!sD4!'DA&S8xO2S8yO2S8zO2S8{O2S8|O2!#`7'fIQ84Q1!#ln&S8}Q7F!sD&2oQ7F!#B}&!vQ$~Q70fI!sU+2S90f:!#_u'1!$F_'4kPS91!t$/2f0Q90i2E1en10112>00021012E0!#n}$e!sl&8}!s5&70Q85!t:/2Q72!t~2!tJ4Q91Q7^!s\/3f0Q92!tC41!t4&8reQ87Q8sQ8|!v43>O3S94Q7!#XV%!xa%Q7D!v2%!xp&2S95!v5&>O2S96f;!td8!sw%!u~$6!uy5!ye'!u|'94!s8,!v#&!t+$7!uz,>!uu>!sR$8f0Q97!up5!t$,8s!us%tQ8{!us3WO3S99Q7B!us,tpQ7B!us,t!us$:!us&WO2S9;f<!us<W!us%;!us9t!us/9!s8,!us&!t+$<!us,W!us>!sR$=f0Q9<!us9!t$%8t!us%uQ8z!us3{O3S9>Q7@!{q'wQ7@!{q'wO2S9?!um&{O2S9@f=!um<{!um%@!{]7w!uj->!s5&!ug&!s~$A!ug,{!ug>!sR$Bf0Q9A!{N7!s}$8u!ud%vQ8y!ud23HO3S9CQ7>!ud'zQ7>!ud'zO2S9D!ud%3HO2S9Ef>!ud;3H!ud%E!ud7z!ud-C!s5&!ud%!s~%F!ud+!$#T/!ud2!sR%Gf0Q9F!ud7!s}$8v!ud%wQ8x!ud22IO3S9HQ7<!{?'2pbQ7<!{>'2pbO2S9I!uh%2IO2S9Jf?!uh;2I!uh%J!{=72pb!uj-H!s7+!ul%!t&%K!ul+!$'^/!ul2!sR%Lf0Q9K!{;7!t#&8we!{13@O3S9MQ7!$KM&32Q7:!#TB&2O2S9N!{1&@O2S9Of@!{1<@!ua%O!xK632!u_-M!s5&!{1&!s~$P!{1,@!{1>!sR$Qf0Q9P!xK6!s}%8xeO4!s$,Q8a!x[%bQ8q!ut3TO3S9RQ7Z!s?'NQ7Z!ut&1NO2S9S!ut&TO2S9Tf1!ut<T!ut%T!ut61N!ut-R!s5&!ut&!s~$U!ut,T!ut>!sR$Vf0Q9U!ut6!s}%8b!s&&7Q8cQ8p!uh3zO3S9WQ7X!s?'OQ7X!uh'OO2S9X!uh&!~8$Yf2!uh<z!uh%Y!uh7O!uh-W!s5&!uh&!s~$Z!uh,z!uh>!sR$[f0Q9Z!uh7!s}$8c!s&&7Q8dQ8o!uh3\O3S9\Q7V!#4m&!$g1'7V!#4t&!$fv+S9]!uv&\O2S9^f3!uv<\!uv%^!#4{6!#GO+!u}+\!s<1!v+&!t4$_!v+,\!v+>!sR$`f0Q9_!#516!t+/8d!s&&7Q8eQ8n!v327SO3S9aQ7T!v3'dQ7T!v+'dO2S9b!u}%7SO2S9cf4!u};7S!u}%c!u}7d!uv-a!s5&!uo%!s~%d!uo+!$&r/!uo2!sR%ef0Q9d!uo7!s}$8e!s&&7Q8fQ8m!xu3?O3S9fQ7Q!uh'!s2$!uh&fO2S9g!xg&?O2S9hf5!xg<?!uh%h!uh7f!uh-f!s5&!xY&!s~$i!xY,?!xY>!sR$jf0Q9i!uh7!s}$8f!s&&7Q8gQ8l!#:h2LO3S9kQ7O!s?'!#P{%7!#e'&!#ip+9l!#:n%LO2S9mf6!#:n;L!ur%m!~S7!#Nx&!uw+k!s:/!#:t%!t0$n!#:t+L!#:t=!sR$of0Q9n!~]7!t&,8g!s&&7Q8hQ8k!xk3YO3S9pQ7L!s?'!#PO$Q7L!v%'!#y\'9q!xu&YO2S9rf7!xu<Y!v%%r!v%7e!v%3p!s:/!y#&!t0$s!y#,Y!y#>!sR$tf0Q9s!v%7!t&,8h!s&&7Q8iQ8j!v%3nO3S9uQ7J!{n'lQ7J!{n'lO2S9v!uw&nO2S9wf8!uw<n!uw%w!{n7l!ur-u!s5&!um&!s~$x!um,n!um>!sR$yf0Q9x!{n7!s}$8i!s&%!u_2]O3S9zQ7H!s?'iQ7H!x]'iO2S9{!u_&]O2S9|!+<O$!u_8]!u_%|!xX7i!u_-z!s5&!u_&!s~$}!u_,]!u_>!sR$~f0Q9}!xN7!s}$8j!s&$!#@l-!#@r%1FQ85Q7^O2e!#WV533O3!$Kz%JO1O3S:0!#V35!'l]+!sL'1!sL7!'l_'!sL'2!sL7!'la'!sL'3!sL7!'lc'!sL'4!sL7!'le7!#~e&S:5O3S:6!s_7!'lj1!#sd%:7O3S:8!sT4!'ll-!sQ$1S:9O3S::O2S:;O2S:<O2S:=O2S:>O2S:?!#Xx4AO3S:@!s9$8!#k\$!w>%KO!$>3+:A!s\&!wY+Q:A!#HA&!wl+2!z[&AO2S:BfA!z[<A!z[$:B!z[6!xb-!zb':@!s<1!zi&!t4$C!zi,A!zi>!sR$Df0Q:C!zi6!t+0:0!zN$:1Q:?!#:=2HO3S:E!vI07!vI4!#\[&!#wV+:FQ8K!#:L%HO2S:GfB!#:L;!#P~$:G!v:77!v:5!#xz/!#:P'!t4$H!#:P+!#Q4=!sR%If0Q:H!v:7!t+/:1!v:%2Q:>!y]3fO3S:J!v:09!v:4K!v:'!}D'Q:K!y]'9!y]3fO2S:LfC!y]<f!vI%L!vI79!vI5J!s<1!y]&!t4$M!y],f!y]>!sR$Nf0Q:M!vI7!t+/:!#5,$:3Q:=!vI23`O3S:O!vI0;!vI4P!vI'!#4A&Q:P!vI';!vI23`O2S:QfD!vI;3`!vI%Q!vI7;!vI5O!s<1!#Wz%!t4$R!#Wz+`!#Wz=!sR$Sf0Q:R!vI7!t+/:3!vI%4Q:<!yl3XO3S:T!vI0=!vI4U!vI'!#7>&Q:U!vI'=!yl3XO2S:VfE!yl<X!vI%V!vI7=!vI5T!s<1!yl&!t4$W!yl,X!yl>!sR$Xf0Q:W!vI7!t+/:4!vI%6Q:;!vI3SO3S:Y!vI/!#9x4!+#1$!$`j+:!#VD&:5Q:!#VD&:5!vK+SO2S:[fF!vK<!#M`$:[!vK6:5!vD-Y!s5&!v=&!s~$\!v=,!#M`=!sR%]f0Q:\!v=6!s}%:6!v6%8Q::!||3qO3S:^!v6/!#<O-!+&;%!v-'_!v-'7Q:_!v-'7!|v+qO2S:`fG!|v<q!v-%`!v-77!v--^!s5&!|h&!s~$a!|h,q!|h>!sR$bf0Q:a!v-7!s}$:8!#E23|O3S:c!u}/!#>x'KO1!|]/d!uz'9Q:d!uz'9!y&+|O2S:efH!y&<|!uz%!#o}6:9!uz-c!s5&!y&&!s~$f!y&,|!y&>!sR$gf0Q:f!uz7!s}$::!#EM1Q1G!|Y$!#At$O3!vA32}O3S:h!vA/!$SS$!#3s/i!s\'!$Td&Q:i!#Hq&J!#3s12}O2S:jf0!#>+;}!vJ%j!vJ6!$Um,!vQ+h!s<1!#>+%!t4$k!#>++}!#>+=!sR$lf0Q:k!vX6!tB6!#ED'1IO3!sG1!yx2sO3S:m!v]/86!vV'!v@&80!$9p'!yL3s!v$$!yy%sO!#u540Q80!v$-m!s5&!yS&sO2S:!#TQ+1s!yS>!t8%:!#TN6!t1/!uo'g026NO3!sB%fn!$|`'1Ff0Q7^O2!yn&Lf1!ym$!se+f2!vU2MO1!sE/3!t'%;:S:oO3g0;\XS:pQ12Q2Og0>19S:q!#8M%NO1!$&Q4!&XF/O2O4!$\]'!sl'Q!sg+O!#J;$rg00f!$'J,!sq'!&Q$0:!vl$tO4!x:+!sx6P!sx%u!td3P!$+71:vO4S:wf0!xy+!tr%!s]%!t9%x!t7-w!t:-uf0O4!yY2!sD,rQ:xO4S:yO2Q:tg0=mNQ:s!$P\1PO1p+01A!$P_,6g00SK!v7,!uz,O2g0>o3!sA9!yf+:yg0?0oS:z!sB'3S:{eQ:{g0?2d!v>,!tt$v!$J1-!vJ2Q!vJ3|!$LW$:|fQ!$3|'4Q!$QA':!&et%:wQ:vO2!%KA'!wd5Q!yG$:|!x2/1Hf7Q7^Q:oO3!wU,f2Q!u?%QO1!#mB-Hf6!sS'!sG,O3!t@<R!za7R!uW3}!t_%!%KL%8!#<{'!sX+!&Gd0:~O2S;0!$SV+f1!t[&RO1f2!'xB%!v:%!s='!vA&!s5'Q:}!$F\$W!z-$~Q8XQ8YQ8ZQ!$8M8!&C9$!s2+p+01E!$8P0;0Q1QQ2>O1S;1O2Q1dQ2WQ2j!tB&T!u8/!v;&!s{%!sF+O2!+1+$jbS;!s='!&;6%2g06kBS;!#3-&!sC03S;4Q4?Q;4!sj$!sK2!+5B&S;5!sK$5O1!v=,!tp/W!tp6W!w6$;6!v\%;6!s=/O2!%\7'!sg,!t8%7!~+'9!xE'!t<'8@!si&Y!t$%!&K^%;8!s=/!xE'!#I7/XO1!y:2!sX6!$<fs:Q89O7S;9!%9rB8:!$=8GO!%92K!s+$!$<B+Q2:f!vP$:Q27Q8<Q28f1f!uq&!$<B6;!v>,Q2A!x@+YO1f}O3S;;!z{%Q2Wg0;ZI!xi+1S;<!w9,O2g0?4[S;=!s:-1O6!xa&XO1f0O6i2F2E!$RT$Ff0!%^~$;7O1Q8!z#7X!~'0;>!t</S;?!y$&?!s=/Q!#=A$!y`-!$UE%!$J4$8Q29f2O2S;@Q8<O2S;A!%a?%2P!vJ$:!$\E&Q2Wf2!vU/S;BQ;A!sC,3f!%`J,g0>U<!t8%f0n20010!s#$12!s-%0i2G1b!un$Gi2H1a!s1$H!t|&;B!wT$G!s+$Hf0!ux,Y!|y6YO1!$L\+!{#4!$SL$]!%V#/;C!$a8Z!$``E!#ZR$<!wl+D!$D<&;EQ!$aU/!$TQ98NQ;E!{LLB012@!uu,;:Q2Pf3!x:$!{D5!$NY$!#<%%9!vt,!&Aa0;F!$NL$!v|%Z!{l1ZO1f~O4!#7f%!#7n$Dg0?5>Q!zN/!#3UZg079=S;G!v89RO6S;H!$U>B!#3y-w!$S[I!#35&8Vg05C1S;I!{K'J!#3<$f2!{o,jf!#v7,!$Rm;!#@1%!zv,!#=01Y!#EE12!sQ,f1f6!w&'!#7?[!u}-!$h&D!u{0;:Q!$gf6Q!#5P&O4O4i2I3N!#4h%If0O1i2J1n!~H$12100021112E1112J!s\$!#<&9U!~/6U!zE%K!#4~%K!s=/O2g08\DS;L!#=<0!s=$fS;MQ;5g00GYS;N!sH2S;OO2Q!s=+!#<c%2Q1LQ;M!#<~/!+FV11L!+1F$RmS;Pf1O1!#@1%!|/,;FO2S;Q!|],O2S;RQ29n!#5O&20000Q2WQ1dg0?74S;S!sp%!#yl';T!s}&;F!t$,O2S;U!s}1VO2O3f1!u#0!&F>&S;WQ!$rp$!t8$!#Bi'!t4+Q;VO2Q29g0>@@Q;V!+Sf$!u\,Q;PQ1`O1Q!u4<Q;S!sH%!u0-X!s}$O3e!#:g1W!%Lw';!%^j$!t7%!v[-[!#ML$!u<%!&Gz0;Y!{y+[O1O2!#L`3;U!sz/f0!sS/!vi'Y!t6,!st1!#Lt1!v5$;Qg0>[Y!xF2O6!sp$<!sJ&=!vT%6!vT4x!vTDx!vT1Z!vT0!|S&K1rn10212G12K!|U6G!s+$K!tL%g0?7QS;[!{L+!t9';O!t9/f!uf$S;\eQ;\!%nO%1l!{j'!#4<$W!#SR$2!%?s$!s:%!#Dg%!#DBUt!#C{e!$YK'1jO2S;]!%V:L;^!si${!#Cv&;f1!+VI%!%UV/;_!#R4'Y!#K_$JO!%UY2!%qw'!vN%X!vN+XO1O3S;`!#;q$;`!%r-%g0;eZS;aQ!%~1&!#850S;bQ!#H4q!veMVO2S;!%`b&S;dO7S;e!%[`d!%f2,pO3S;f!$dU'!sa?;f!$^t,E!$bx+!xLFgQ12Q!%va/d!%[</;h!w[&h!+U@48S;i!#}$'Z!xd%O!xd-!|e'9ES;j!x,';bO3S;keQ;kg0?;8!tH-O!#:B$1O!$jC&!%we&3X!%bb-Q6VQ!%l>4^p+02_!#>#&!#5+%6[Q6\Q6dQ!%hD-2]O!%hD+Q!%h?$hQ6iO:Q6j!%d'-3Y!%d'2!vT$!%e'1Q!%d~&3Y!%d~0Q!%dy03Z!st8<!v7%2!+e/+2]fB!$an$;lO!+t|2!sA$Q!,03=!sF%!,0/<!sF%!$at1!sM;!$au&!sF;!$av&!sF;!,/RA!sK%!,/NA!sK%!$ay&O1!sC6!,-|P1!,G9923O1S;mO1S;nO1S;oO1S;p!%3G&S;qQ26!w`&!x=$!x#%6!#4o$3fAQ;l!tg,C!wm0!s>,D!we0!s>,E!w]7!sE,F!wU0!s>,G!wM0!s>,H!wE5!sC,I!w=5!sC,J!w50!s>,K!w00!,/n5L!sG$!$ea';r!x95!sI%!,/T?!sI%!,/P?!sI%!$eg&!sF;!$eh&!sF;!,-E;!sE%!$ej&!yi1!yc5!y+%L!y++dp+03c!y+%bO3f9Q;r!t&,M!uw3!sA,N!uo3!sA,O!ug0!s>,P!u_0!s>,Q!uW2!s@,R!uR0!x36SQ!$:>0n!#=0$s!vd5!sP%!$:B+n!}t9!sM%!$:C+!sM@!$:D+!sM@!$:E+!sM@!$:F8n!x@&!s]<!$:D2!sW%!y<3!sR%!$:B/!,6[$!#433!yJ;S!yJ+kp+03j!yJ%iO3fQQ;s!t8,T!w/2o!}f1U!w#140!sE1V!vw141!sE1W!vo142!sE1X!vg=4!%lR+!sU+Y!v_74!%n%$!sM-Z!vZ445!vZ%Q26f[!#;B%t!%r]3f\Q!#|N$!%Pp/!sj+8!#~h-f!%^Q%!sZ$O!%rK%;uQ72!sl,!#K>';u!sl,7!tX&!tC+]!t|$!%r<<49!#Lq-f!%^M%!s]$!%r4&;vQ72!so,!tF,v!so0!+`#$!tI-^!tx$!%r&B4:!wP'!tQ&!%^^%!se$O!%qz%;wQ72!sw,!tQ,w!sw69!xI+!tY+_!s`$!%qp64;!w<-!%^b%!sU$O!%qh%;xQ72!sg,!tI,x!sg&:!w71`!vF$!%q^64<!t9-!%^N%!sU$!%qV&;yQ72!sg,!t9,y!sg&;!t91a!tc$!%qL64=!t9-!%^B%!sU$O!%qD%;zQ72!sg,!t9,z!sg&<!t91bQ7^!%q:84>!t9-!%^3%!sU$O!%q2%;{Q72!sg,!t9,{!sg&=!t91c!tc$!%q$64?!t9-!%]}%!sU$O!%px%;|Q72!sg,!t9,|!sg&>!t91d!sP$@O3Q7:f!%]U%!s;$O!%pP%;}Q72!sM,!sw,}!%pK0fe!uU$IO3Q7<f!%],%!s;$O!%o~%;~Q72!sM,!sp,~!%oy2ff!xo$HO3Q7>fE!sr&f!y>&HO2S<0Q72!sM,!sr+<0!%oQ0fg!u/${O3Q7@fG!sp&g!uV&{O2S<1Q72!sM,!sp,1!%o%0fh!sI$WO3Q7BfI!sp&h!sp&WO2S<2Q72!sM,!sp,!$wd&!ss-i!sL$>O3Q7DfK!ss&i!ss&>O2S<3Q72!sM,!ss,!#?`+!ss+j!sL$!%m~'7FfM!sx&j!sx&!$}5'<4Q72!sW2!t&,4!%m[0fk!sN$]O3Q7HfO!sz&k!sz&]O2S<5Q72!sM,!sp,5!%m30fl!sI$nO3Q7JfQ!sp&l!sp&nO2S<6Q72!sM,!sp,6!%lc0fm!sI$YO3Q7LfS!sp&m!sp&YO2S<7Q72!sM,!sp,7!#GT,!su+nQ7^!%l1$7OfU!su&n!zt&LO2S<8Q72!sM,!su,8!#Hh,!su+o!tE$?O3Q7Qf!&+S%!s;$O!%k;%<9Q72!sM,!su,9!%k60fpQ!$f#$3Q7Tf!&'`%!s;$!%jc&<:Q72!sM,!sp,:!%j^0fq!t;$\O3Q7Vf!&&u%!s;$O!%j4%<;Q72!sM,!sp,;!%j/7fr!sP$zO3Q7Xf!&&I%!s;$O!%id%<<Q72!sM,!sw,<!%i_0fs!sI$TO3Q7Zf!&%n%!s;$O!%i<%<=Q72!sM,!sp,=!%i70ftQ7^Q5!#={1:zp+04P!#61,!%yP%!sU$O2Q5qO2S<>Q72!sg,!t2,>!sg&O!uu1u!xz$!%jE64Q!t9-r!t9&u!yc&}O2S<?Q72!sg,!t9,?!sg&!tz$Q!%j3,;qfJ!%[Y$4Np+04Mp+04L!%c[6!%iv=!%cg,!,FI'<!,mG?S<A!%cJ+<A!%cJ%?<mQ!%i--2}O1S<B!%b}+<B!%cJ$<C!sK$j!#k9'!%h{'!#]/'!sM$Dg0?=Yg0??Mg0?AAp+04!$T4&!wB%QO!%cN;;q!%cN'K!%b\5;Sg0000S<EQ2Qf0Q2!~{$FQ2Q!td+!,c{$O1!%i5-4O!w2$O6!w4$!#j7'!%b~9!#V],<GfJ!tF%Q!tA$!u7-!tI%H!#u7,1Q;S!#q3'!sJ%9O2S<IO1S<!x_7!v26!yQ%!sn/R!sn+KO1S<L!tZ%!%YI-!z^,Q!#s:&!tL+!#rV1!s>'3Q<IO2Q<K!#ry44SO!#ry/;[p+04UO1Q2WQ;Tfp!#JU,;Sf!um&<E!sd&!'N]0<MO1O3i2L2EHpB112L!#r504!'Of&S<N!t>8X!t>%g08TPS<O!t39Pg08U2S<QQ2;!sH7Q!$6q,!sE+O2Q<MO3S<R!u3,!'IF0<SQ1LQ!s|/!$,t0<T!t#5!$-#$<U!x7,!#sr$Sf1O1O3f1!ss,!#jU0<V!%b%bQ8OQ6p!%N@B!tf%!u''!tN'3!%b+'!u-3!s-$!#qx&Df0O1!uk5!$6n$<WQ!$,t<!uA%!%ZR+!%Zh?1Q6]O4O4!$-P-O4S<X!#mZC!v@B!$-;'!#<[$Y!vK'!&[\^<Y!%Y`0<Z!%M'Ip!s^0!$'LD!s[$y!#:;%!|D'[!x?229O3!$'44!#;}'[!$&X%3!x\<x!x\2n200212G!#x>%11000!s'$i2M2b!yL%M!s+$G!s[$L!s+$E!#{g&<NO1!~78Z!#3O%<PQ<RQ!|y+<TQ!|K0x!|K1<V!$+[9!y2b<YQ8>!|L-!$0NB!$148<ZO6!%_IY!#t3E!zm,!%pQO!~t/O8!$2KQ!&k|$!#6F'<[Q!$2U'<\Q27Q;@f3O2S<]!wz&29!#3Z+!zF2!$2Z<4[O!$2Z24!$%`/O!$2Z'!{$'fxO5!{&4x!#4`:<W!%]udO!&\lE!uz+29!#6Q7x!|sS!|m:J!s[$!$%{9fl!%pY%!$&#&<Hg0<`]S<^!#>C-!$f6$2Q5tQ5uQ5v!&o+3{O1S<_O2S<`Q60O3S<aQ62O!}2+O3!#83O!s667O4!&nm0O4!}|c!%]@';1O2S<b!#80J!$HG^!}O+!t6/!$$\d!#E7$!&f2'7S<d!%ivJ!xI&28f1!v#$!$IM-2O2S<e!s:%;@!%i%%YO!$=<<9!$S934!$Sk2<f!yp&RO1fnfo!$A4+O6!#Lg-<G!&,t47nQ<J!&1`&<gp!#M'P!&1`1!&1]33d!#Lr2h!#M,2!sA,i!#M5,i!&0b%dQ7xQ<CQ7lg0?C5g0?Dig0?F]p!#LEN<G!#LE<1sQ7o!&0:7<L!v6+j!#L8?g0609S<k!&6G:;oO1S<l!u`,m!&2D6Q1d!u@/!$7,'<nO4Q<gO3S<o!weX!#Qm-!w}12=!wT;!s$1S<p!wb-p!wb&!&68,5qO1S<q!#Ql,q!#QE%rQ!&;w+zO1S<sQ2O!sN&!s2$!sN&tg0?HQg0?JEg0?L9!xN/!{\%!xN?m!xN=3r!&62'2O!&zS$!&5q5!wE/R!wE1uO4Q<jO3S<v!xtC:CS<w!#R37!xl/x!xl5!ts$!u^-2OO2S<yO4Q<oO3S<z!xgL!}B2!xm5!s/'2LO1S<{O1!s$GS<|!xo-|!#Wb%>:8S<}!&;a,SO1S<~!xt-~!xL%=0Q7xQ=0g0?Mmg0?Oag0?QU!xR0=!xRCx!}z>XQ2WQ<uf0!xJ7!v{/R!v{&O4Q<vO3S=1!#WJ@!~3;!~6%nO1S=2O1S=3!vH'!~86!tk%n!uY,O2S=4O4Q<zO3S=5p!#6r_R!xV1<Q!,qO-!s$?S=6!xB,=6!xB&9eWS=7Q7xQ<rQ7_Q<sQ1QQ3`O1S=8!}n,=8!xH&9g0?SIg0?U=g0?W1!xB%!#Zy9!vE,S=:fJQ1sQ4<Q2QQ<yQ2YO2!s}$S=;!,go&7!vO-<Q!vH5!$Jh$=;Q=<g09l?S==!#330!$DH~!$DHGQQ2CO1S=>O2S=?!#?3+=@!#P~G!$DP/=>O!$>j1!#v+'RO1p+02C!$o[,4Q!&IP,!w4$!#5I4=<O4Q=5O3S=A!zDFR!z/4!zV2!s5$!-9+$!s$AS=B!z:-B!#>''=0Q=0Q<Cg0?Xeg0?ZYg0?\!t`$!#>'K=:!#3/?!&F,$!$N<$<u!}K&R!yz%C!&Bj%!#8m6!zQ/!sU$!sL6XQ=CO4Q=1O3O3S=D!#d-U!|6%2O1S=E!vL,FfJ!u20=4!u~,O2O2S=GflQ!x35!|/&GQ!$nq04!$t6/!#4G-!s}/S=Hg07[nQ=H!&0x+!#K|A!s%$<_O1S=IO1S=JO1S=KO2S=L!sR&<`Q5~O3S=MO3!#L?$!ss8=JO2S=N!s:1IO2S=OQ6!v~$!#L|1!#L~4!#Ln?4!s656Q12f4O2S=P!%+n$!#^X34!s6;!sa$3O2S=Qf4!#Mg-!#MkG!$n5_!$fL$sO2S=R!#Lw5!#`8V!#`2$nO2S=SQ6IQ!#O-b;E!$N%ADQ6IQ=S!u5M!vP:!&:lA=RQ8>Q!&-|'!#P>D!vEA!#80$e!#80%TO2!$Pz/;DO3S=U!#WZ'!tg@UQ8>Q!#8n,!#[p$!#P|Hi2N4__x!#3\$Ni2O4__x4!s4$O!#\</1!$pz-!$vg$!$ox$Q28f4!#Q`'!$q%$!{3$VQ28f3f!,o/$27f7Q2;f5!'z_0=TQ1df4f5O2S=!'d5%=W!#:K2!#\x<!&<C$N!s+$O!#]2-!+e$&!#6l$Q<f!s5,!#Hw,!#5+-R!#5+5!sc$flfnfop+027O9!#;h,!#fK$lQ=GO3eQ!#I1,=F!#CN6flO4Q=AO3S=Xp!#H_P<!#<%6!#C>-^O1!s$GS=Y!#<#,Y!#S+-!#HU+nO1S=Z!#HU+=Z!sN&xg0?^Ag0?`5g0?aip+04KQ=XQ16!#|z&!'QJ$!#<E6F!#<E'L!#MT7f0!#;j/S!#99$[!#;o8fn!#<S7=[!#<D7!$am$!xS%S!#N\/=\!xV&S!#=%8!#Ir-S!#Ir+!tH6\!#UZ7!#xY-!#w@%!#z{,!s$+S=]!#>&&Pp+04O!#>&$!&m0'!uw6mO4Q=DO3Q16g0?c]!#GW8!#>B'!w;:Q1iQ!w&&=]O3S=^!tR,!tP$!zW:!z?2!#Cc,3!&e,?S=_!z>-_!yn%<C!z>'jQ29!$$#+29!#JC%`!yn$j!$c0-!ww%!w`,g0?eFg0?g:g0?hn!|h+FQ=^!z]-!ug$!y}/T!xu%aO2S=b!sI$8!$CY+!sQ1!$ql$=cO2S=!&un'!sY$!#v6;7!$}+/=e!#h~I!#8R$Rg05hQS=f!s4$b!#8`%gO3S=hQ8OQ=h!#iGA!#84-S=i!ty&!#sx%d!&la%hO2!u\%f!uT$jO2S=kQ=kO3!#6c-S=l!#JK'UO1!-l1%!#5a$!~<$b!wt$g05i4S=mQ=bO1O6i2P2zL!sL$PQ;^Q!$h_+4!%5@$2E!sk+!wm&!|g5b!~^8o!}<9a!~^DT!~^1!#S]&T!~^ET!~^@n!~^DT!~^=!}}$Q7zQ1;!/'G$=ofmO!%7[$?jbfn!s4$!&Y|&fn!%=L$!x8%7zQ=ofnO2S=pfn!&Yv-hfn!sL+=pQ2jfn!#<j$!'|n%!su'o!su-f1fo!sj1o!sA,Q2jfo!si+!sI&1e!-GE$=qf2O2S=rQ28f2fpO!%7m$!t1%p!t1/2fpO3O2!&T0/!#I;0g05@6S=s!s1&_!sK$!w{,tQ5|O3S=uQ60!#I?%S=v!#IB+S=w!}@+!}'/!#D<P!&ZvCQ8OQ!%-|+=x!#F_^8Q!#D}g=qO2S=y!%8_/!#I}F!u=+O7S=z!&Y_P!s+$@!x<08U!#yT%!-@;%!y''3!#ng>!#CC$!s+$@f0Q2;fr!%0g$!s0$3hO2frf4f1fqO!tZ%!'Ty$!$-T%!zm'p!y},Q2jfp!zm,!z#7Q!'f>'!z'$Q=tQ5}O3!#Pq%{!#P43!yme!wS@8\!wS0!z?G!'Q$$;DQ8]O3!#K`4=z!#szP!ve'!|v$|!#;T'2j!&So%!~W-=q!sL%}Q<e!%6K59f0!wv%!$-,&!wt,n2!#{f$!#{t0!y?$}!#u=$oO2O2!#dl><Q1RQ;mO1S=~O1S>0O1S>!#?M+>2fQ!#7525qf!#l$;!#>%1!$7n$>3!#ES9s!sm8>3!#9sCX!#9s/>4!#9s%X!#9sDX!#9s>>4!#9sCX!#9s>O3S>5p+04Up+04Tp+04S!#rzZ!s22}O1S>6!#DA>!s$/S>7!#DM+>7!#s/'!#gr$7eQ2M!#K]+2M!sF&!#h4&!t;%!#h4,>!#h4%>9g0?l\g0?nPg0@0Dp+04RQ>5!#DH,!w\%Q!#L+9>2!#L+'S!wm8!#s$$>8!#s$;5qf4!z<J!%4v$>:!z<:u!xr9:!z<DZ!z<1!%@O%!t=%!z<AZ!z<@;!z<DZ!z<C<!#Lm&Wp+04!+R/$4U!#Lm:5qf3!vjJ!$@'$>=!vj:t!uH9=!vjDY!vj1!%C`%!t=%!vjAY!vj@>!vjDY!vjAQ16!#pM:!#5v-?fSQ3rQ1eQ2XO1S>@Q>@Q><!wI,!wG$!%8K%>@O2!$+7-!sd$!uY5>@O4S>AQ><O3S>B!sr3!$R?P!#3l03e!#3=>!s$'S>C!#3E,C!#X++g!s%$lg0@28g0@3lg0@5`p+04TQ>B!#K?+>A!z%65!z%J[!xy%D!z%:v!x_9D!z%D[!z%1E!z%&[!z%E[!z%@E!z%D[!z%A!z'%!$$@7!z-%0O1S>!'}['fU!t=6!%<}%!t@'\!t@+S>G!ul,!tx+!wg86!wgJ\!v_%H!wg:w!vE9H!wgD\!wg1I!wg&\!wgE\!wg@I!wg8>G!wS:O3S>Jp+04Yp+04X!}5$!$'oZ!s5-2LO1S>KO1!s$GS>L!}8-L!#Z~%}Q=0Q7gQ=0g0@7Tg0@9Hg0@;<!~|$Q>J!#UQ5!y25]!y2-M!y2K7!y2J]!x&%N!y2:x!wh9N!y2D]!y21O!y2&]!y2E]!y2@O!y29M!y2<!#8f>!}Y+S>PfW!u9,!wD/^!wD-Q!uI/RfyO!$OE&^O1!td7R!wjA8!wjJ^!t?%S!wj:y!vH9S!wjD^!wj1!&0/%!t=%!wjA^!wj@T!wj9Q!}v>Up+04!vi$Zp+04Yfw!#Ls-!wd$!uB5!wB+O4Q>UO3S>V!sm2!#<jQ!sG7!#I;NW!~b-W!#I;'7gQ<CQ>9g0@!~g$>dg0@@Xp+04XQ>V!#a56!uR'_!uR$!vj5!zb2_!zb-X!#3$J9!z<J_!y4%Y!z<:z!xr9Y!z<D_!z<1Z!z<&_!z<E_!z<@Z!z<9X!z<<!#=e@!xs$!#Sr$[O1S>\!x]'fY!t564=f:Q>8!vJ9!xC&`!xCI`!xC-]!xCK:!xCJ`!w;%^!xC:{!vy9^!xCD!%[F0>_!xC&`!xCE`!xC@_!xC9]!xC>O3S>`p+04]p+04\p+04[!#>UH!#HZ9!s>+5qO1S>aO1!s$IS>b!~v-b!#Hl1<rg0@BLg0@D@g0@F4p+04ZQ>`!#>Z84=f;!ywCa!ywIa!yw-c!ywK;!ywJa!xo%d!yw:|!xU9d!ywDa!yw1e!yw&a!ywEa!yw@e!yw9c!yw@!#?B>!#3-'S>ff[!wE&4=f<!x+$S>g!#Pl$2vQ1df<!uJ,Q1Q!#QQ%hO2S>i!td7g!xk>b!xkIb!xk-j!xkK<!xkJb!wc%k!xk:}!wI9k!xkDb!xk1l!xk&b!xkEb!xk@l!xk9j!#3dAmp+04_p+04^p+04]!#_9%2vf<!$\%%!}_$!#yt,!x\%=!x\-!xT%!'gn%>@!%A0+Q1!'Vn\!#|%%!+L}1!vW,oO3!s;&!tM%pO3S>qQ8O!sZ&!sf&OQ>p!sP,!tj$!#|hG!uf07o!t3&rQ1dQ2vf0!s6$!ub+!$Gv$f=!'Wo&Q>gg069ZS>s!|:$!$i9c!$dJ'!#64%!u6?!$5V%>8O!'H8'!$`[2!~+$!yC6iO4Q>mO3S>t!y,3!#E[D!#EX4<Q3!#9WCS>!'j|,>u!#9O+_Q7eQ!$PE'!s2$!#g7%vQ>vQ<Dg0@Ghg0@I\g0@KPp+04\Q>t!#g=+!%AW$c!#g?=f!#g?']!|a4A!$&B%Q!#3\2!vP/!{r%>!{r2!sQ84=f>!#;;Bd!#5NHd!#5N,w!#5NJ>!#5NId!|m%x!tw9p+01@!#4/8x!#5QCd!#5Q0y!#5Q%d!#5QDd!#5Q?y!#5Q8w!#5Q?O3S>z!#i0&ap+04`!#i0$_!#i0:7nQ>n!xJ;=!xJCc!xJIc!xJ-{!xJK=!xJJc!w?%|!#:r9~!v}9|!xGDc!xG1}!xG&c!xGEc!xG@}!xG9{!xGB!#@a;!#@d$[O1S>~!#4/'?0f]!~M%!#38%!ze$!%1T'?1Q;j!s='>z!yD,!yB$Q;aQ?1Q;gQ!%q1+4e!$56$Z!%q12!so-?!&SY$!#79+!tT$!uy3A!sX,O4Q>zO3S?2!tP3!#UuG!s/$!$pO=?3!#7++?3!#7+'<C!$pO&@MDg0@O8g0@Plp+04^Q?2!#UM6!u&'e!{V:!#61$?!#61I?!|eCe!|eIe!|e,?4!|eK?!|eJe!y?%5!#61<A!sp8?5!|hDe!|h0?!&GP%!t@%!|hAe!|h??6!vS8?4!|hB!$EI%6Mg!#JO8!|d+f_!vn5Q1df@!uD/!#f^6!yU'f!yU=?7!yI@@!yICf!yIIf!yI-8!yIK@!yIJf!ux%9O2S?:!yL;B!x&99!yLDf!yL1!#~k&f!yLEf!yL@!#~k8?8!yLDO3S?<p+04cp+04bp+04a!$J|<!s2/!s;8!#X:,2}O1S?=!#5/:!s$3S?>!#5?,>!$R:&Q<CQ=`Q?:g0@R`g0@TTg0@VHp+04`Q?<!$Jd>g!w'%?O2S?!'$h/!sQ5h!wG$2S?A!#?J'!#};$?@O!t%$?@!z1$Q=mQ?@O1!$;2%Pg039U!&$D$4cQ3FQ20Q?:Q5{p+03I!$B#1g06ThS?BQ5~!$;1,~Q5|!$:p%O2S?C!$Ag,?D!$:x~1!%B]&!$Ad+?EQ8NO7S?F!%:iI!+e/'NO3S?GQ6I!$Lo+!$@<O!vH+!$F=%!#=|$f!x/$Hf!v8$IQ28!$;9%0O2S?J!x6$df1!$ME-!sP$KO2S?L!$;D6!$\y-!y;+!+&w,4g!$M]%p+02X!&/J'!xz%!$IJ$~O2S?M!$@^'@Q?MO3S?NeQ?N!&lp&!$Rp,g!&6z&!zM$3S?O!sa'p+01@Q?OO3S?PeQ?!&}n&!$lD1hO!$^>4!zm$!sF,O2S?Q!s}/DQ?QO3S?ReQ?RQ8C!vq$d!{^6i!{^'SQ8A!%9U$?TO2S?UQ1d!{6%O2S?VO!%Nn$dQ?S!+tn$?WQ!s<$!+';+!|j%!x=$>!s4%Q12Q8G!$>y$0O2O!+1y$!+'+&?UQ?Wg03?6!sQ&!s%0d!st/!s1:d!sS&!vU$g03?\!s7%g03@?!y0$!$~y$O2i2Q1m!s]$Q!s+$JQ?SQ?S!~B'SO2Q?TQ1bQ8HQ!++YKJQ5{Q1b!w|'bO2O<OBQ?VQ?!'Mu&?VO2O<!{C,!~/g!$LpB!$k>$!+pZ+?XO7S?Y!~/J!#Z@$hQ6bO3S?Z!$is+?G!~C$!~:bf!%;G%2JO2S?[O2S?\!yp'L!vb$!s1$J!z6$!}wC!{|&!{1&!,9?$!s2+!}|+[!%;?'4i2R6heq_v!#[T$Ri2S!s6$c!#Z+$Si2T7!s6%s!s7$T!ti':Q?TO!x=%eO9!#9m&!#AW9g!#H-?A!#H-IA!#AcBg!#AcHg!#Ac,!#rGK!#G<9@!#AF:C!sV9?!#AFCg!#AF0^!#56%g!#AFDg!#AF?^!#AF8]!#GlIV]Q1cQ1bp+04eQ!$cm4!#6r%_Q?A!#?#+Q1dfB!uD/`p+04[Q=iQ!$`6,i!$`62!$_h0i!#QX2<!/~f'g03AgS?a!tc$g03CMS?bQ?AO1g03E1S?cQ82Q1bO1Q?`!%aG$iQ1jg06XHS?dQ?_!tz-?`O3O6g06YmS?e!ud,f!0#o2Q?SQ?cQ5{Q1dfC!yW-2S?fp+03D!$Vb/!s%+!$\%26[ZS?g!s1%\CS?!'&?$bO2S?i!%#Q/=KO1S?!,AR$3S?k!$U`&NQ60O3!%#E9=NQ<aO3S?l!sE8!tG$Q?iQ=LO3S?mQ?l!so:!sP+!ta%?j!tT%nQ!%$h'S?o!s[4kQ61!sw1?o!%$S-!yt,!%$[5=P!%N,-!%$,33!%#u/5O2S?pf5!%#u0!#9AY?EQ!#8l$q!%Xpy8>!%$Y&>O2S?!#:2&!+9s:7O6S?s!%$wb!#nW$!tE%!%|~'?t!#n6&bQ?rO3O3S?u!%&I,\O2S?!,+G&!tNaQQ6IQ?t!#<n'w!suD_!t?aH!t?$!u3i!#>&$vQ!,A:'O!s}4o!y8o!#JO-S?x!#t$AhQ8>Q!%T,-?y!tGX!#@g$!so+S?z!uMR?!,2XA?t!tx2!tuYu!tu0!&q1;!|\98O6!t,G!#Nn+!s$,8!s$/!#CpK!+pT$Oi2U4__x5!s4$U!#D2%B012@S?{!#8{827Q?HQ!#D>$!0&p+f4O2f!'#q%1df4!#OI%5O2S?}!sA,29!s9%~!%-p$2!#Ks%6Wf9!sb+:Q20!sX'!,\B01df7!#PO-8O2O2S@!+YX%@!%zm$!$pe+dQ@0!#E~$2!/Sa1!t<%;f9!sX3f9!t%&:!t%%!%zE$Q2Pf=Q28Q@1Q@!+[3%!s$%!%0,=!%0?NU!$l$-S@2!#GZ%!#Ol6!,W/%S@3!uQ%3ZO2Q3}!0f[$!#>K,Z!#H,6p!,ag&dp+02h!&H5'lp+03mO>!#@V$g06\lS@4Q?SQ8Ag03IUS@5Q1:Q1;Q1?O1O1S@6Q?fO2!t8&tO4eO:!#A4'Q!#A/$fQ?bQ?SO1Q?fO3!0A+5!#@[-g!0Al2Q@3!#@[+D!#@[/@7p+03FQ?{Q!vJ@!,\l&@8!vJ&W!vJ9W!sV,!vJ+\!vE+mp!,90&!vE%!&LD$!vJ&Q@4Q@3Q8AQ@5Q@6Q@7!v3%W!v3;gQ?bQ@3O1Q@7O3!0DY5!v3/h!0F%'Q@8!v+,E!v+1!'Yk$!%ChA?m!#B]+5~!#B{'S@:!sP4n!sP'OQ=M!#CM2!sV5!%Cj'<`!$rq,!t1$S@;!t6+<!sg'<!t?6!sN+!#Bh6S@=!%+E7!#Bv0!%C<,f3!#BQ-S@>!#BRB!#B3E!#>6f!#@N%SO2S@!%>i&S@@!#>De@?!#>D4S@A!#?Fft!+KA&KO2S@B!t3%!u5-C!#B`b8>!#B`,@D!#@KB!#?,<!#>XS!#A#E!u{31O2S@EO3S@F!#>$&!sl@@F!#?Cf!xS&F!#G>+;c!|$%G!#?\H!%G~A@G!#?DE!#?BR!#\@2!s%%?|!#\D%VO2S@H!#><%5O2S@I!#<r%6!#>?$3O2S@J!s:+3KO2f7O2S@K!#?Y%!s3$L!#>c56!#>c-7!#5{$M!#>c%M!#>1%S@N!#>f,M!#>f+S@O!sy2f8!xf&!0%L%@P!#?O4P!#9o%1!uM$QO2S@R!#>z':Q28Q@RQ@M!#>zU!%H5C!#;A7!,mn%S@!#g&$Q32O2!&ry%1p!sJ,!&r\+!#:y+p+03op+040p+041O;!#;0,8!#;0,9!#;0$2Q@Q!#;07hQ?bQ@8O1Q@9O3!0Yk-!#;%-i!0ZG,Q@!#Wf,F!#;'0Tp+03M!yd3!#8h,!#84~!#84+!#7TD!#6tD!#61D!#5\~!#5\e2tO2S@UO3S@V!#5\HV!#5\mV!#5\+!$Ef%[O2S@W!#5g$X!#5ghX!#5g~!#5g2@HQ@IQ@JQ@KQ!#5#$!#4K$!#486!wB%Y!#48%Y!#484Y!#48&!v4$ZO2S@[!#481[!#48~!#482m!}x'\!#6b%u!#484m!#48,^!#436p+042!#48/S!#48,TO2O1Q2uQ@Z!#487iQ?bQ@SO1Q@TO3!0g@0!#4:%mp+04jQ!1G2,Q1q!-,5$4m!u6%]Q@\!#4M+G!#4M0^p+04_!#4M~!#4M~!#4M~!#4M~!#4M81oO2O3S@_!#4JH_!#4Jm_!#4J&!tW%m!,{r'1_O2!#4O$`!#4Oh`!#4O~!#4O^1oO2S@a!#4O%a!#4O4a!~}$m!v1$S@bO2S@c!#4O1c!#4O~!#4O2!&{B%S@d!#zs%p!#4O4n!#4O,_!#4J6p+043!#4O/\!#4O,^O2O1Q1pQ@b!#4O+m!#4O+jQ?bQ@\O1Q@^O3!#44%@]O!$&M,!#p4;OO3!#oW,@e!sP=NO3!#ob3@e!#Sx0!#SoCQ!#Sc-!s2/S@fO4S@g!#5=~!#5=X!#4Q;?z!%koP!|:%!|$3!#L0$!/8M%1df5!#L,'!#Ka54!#Ka$?}O2S@!'>D%@h!|3+!|0%h!#KT+!%kHN!'=S%!zq&o!zq-`!#<82!,$6%g03H0S@iQ@d!zl,!#;%'H!#;%-O2O1O2S@jeQ@j!uv&!,29-:!#u-C!#Y8D!-2=DP!xDC!#9;b!$ck'3T!#9;$k!#9;Hk!#9;3!#8|Ek!&,;+1?O1S@lO2S@mO3S@n!#8t/!&PHM!%PV&!-+a$6Wf!~t$o!zZ&3!zZ%!s:$p!#7b23!uk$S@q!zU&q!zU2qQ@l!zUA!%Q0,!'Dv/!#5{/5!#5{&iQ3U!sy$S@reQ@rg03TMS@s!$BB%m!#7R450!#7R&t!ze,J!#Bh0u!1&z/p+03Mg03V:S@vQ@t!#7;,u!#Qv$UQ@lf1f!,3U0!$7cO!$Ax,!#=d:!,8<A!x]%!#=d-!%[D`?IQ2Pf4!#;9'f1!xI$!x-%?LO!$6m=!s+$@!#;u<51!w/%!#VU%U!y5%!sA+!$B>,51!#40,b!xe'!uR$3N!#;B+mQ?bQ@tO1Q@uO3!10#3!#3o~!#3o~!#3oLP!#3o$w!#3oHw!#3oVwQ!#3\$x!#3\e@oQ!#3A7PO2S@y!#3A%y!#3A1y!#3A\3p+044p+045!#3A/Q!#3A%zeQ@zQ!#3<'o!zq62!~z'{!#3<+L!#3<0|!17R/p+03PQ@vQ@{!#37,|!#37$QQ@lf3!#37~!#37Ex!#37~!#37$P!#37i3!#37/Q!#37-3!#3703!#37,d!#37;oQ?bQ@{O1Q@|O3!1<R2!#GW:=O!#sk+S@}!#F}&}!&96=@f!$7G67O4S@~O!&^h`6K!~h$!-Dk&!#4=C!~BE!,K`%HO2SA0!#rk+K!t0nOQ!#r]&A0!s}h!$9'$!$3|~!$3|$!#6p12yO2SA1O3SA2!#6sGA2!#6sUA2Q@m!vM%!#6p3!#K5X!,Kp$!$/Y&X!#K$$8Q1df!#wD$!s7%;!&7c%!#7I24!un&!sK&A3!#7I0A3!#7IC!#K;<sp!#S7'p+045p+047p+048p+049!#K5&Q@iQ2z!#7^$A4eQA4!#7^'51!#3@5!-;U%SA5!#7^+N!#7^/A6!1HE$p+03SQ@vQA5!#7W+A6!#aN$zQ@lf5!#7W1!#3'7!#S2'<`!#S2/!$`5+A7!#``M!#Q0:EQ8S!|JE!#`8O!#9>9?s!~8H!#^~&A1O3!zt+!#9T/!#\=]!#9d4!{5&7Q?H!#S>,4!$\o$A8!-V[,4!{?%5O2Q2Pf8!#:>+5!{4$!zq%!s8%3!-Vo$A!$7$&4!y7%:!#?XD!{/%!s+$O!#:rI5!z>';!#TY%z!#:u-5!#:u%!#\4155!#:~,f!|,-9!#;0851Q?bQA5O1QA6O3!1Po&g03J5SA<!|G&2QA;!|,,O!|,1=!1R<%p+03WO7!1RU$!t+&2!t+$;O1QA=O3!1Re+!t$+3!uo6!1T8%SA>!tB,P!tB1?!$b&$p+03Y!tA23!tA$>O1QA?O3!$bR%4p!1Tb%54!t?67!s}'@!t?,Q!t?1Ap+01!$4n0!$NW%!$kE3=OO!$kE'AB!sM=N!sM+!#>^7!#]|f!#]ZO!,crP!~QAR!~;0!sSA!$aL%`!#;@+8Q!~mZ!#g~0?|Q!#WE$3O2SACQ28QA8f!w]$D!&5-&8QA9QA:!#:A+:!$al&f3!-^v$2!$Cn$!~=L=f0!#_w0!z&1!1<r%SAE!tB,E!~?&9O!$%x&!sS,!~'+ip+04:p+04;!#;2&O5!'tX155!'uN9!|%%4!|%$@O1QAAO3O2g06^Q!s`'!tU$dfR!$\`,AF!vn0!#:6-g!#:6]Q!#:6E!zwO?x!yCf!#8x$3O2QACQAD!x-&A:!xhS!#7F&9!#7F-!s:,!x=+j!x8$p+04<!x='!t^,!#>q:!$x$$0O!&3w]!$l$-!x$:!#X&+?!&83R!#OS+\!#i,%!#:y$6!#~p%!&8&$!#hI+!vt@!$k]65!1:p$!vn::!#O7'6g06`?!#8d+5!{a$EO1!#80%AFO2O3QAEQAFO4!sK&6Q?b!}i6!'e'&1!#8l+S!#i,/3Q1DQ19Q@6O1!uB%Q17!#~_'!}I%1jQ?d!$fs-5;!u@-;!$fm$U!s}-3O6SAGg0@X<!$48$f1!sn9<!sn-<!sn%V!sn/!sS%g0@YkSAH!sX+SAIf!wt$3!+gb'!+=7%G;SAJQ;N!sz&>!${~$g0@[`!tD,>!wX+!1-f$2g00H6SAKQ!wQ$1W!%G7,1SAL!u%0!sy%3SAM!+840SA!#KQ$8!}H$Q!+8e&Nf!uV'?!u0%OQ1dfY!#4X-P!t-0?O1f2O3SAQ!+9<2AO2SAR!'P#%!s3$S!%CL+!u|%j!tQ,!sP$!tT&!v1/!t-%2QAJg00?[SATQ!,q'&!tq%Q<E!sQ-!$T=%Q!v;+X!v;/Q!tt8!td+;Lf!w0/!'Nl+!s=03Q;N!sN1SAUO2QAO!'N|-f!'t9%5@!#3<$!w-0f!yQ$\!vt/V!vt0BO1f5O3SAW!t~6!vG9!sY%2SAXQAJQ!vE/B!vE1BO!+9S&!vF/[!vF1!tF7!+CK+f4!sr&A!#M\$Y!''_-!t/%!{S$!ul,df^!ud/Z!y$&[!uB9D!{n%!u?3!0m]$A\!uB,D!uB+SA]!uE/]!{z1^!v|0!t,%3!uY8i2V2H!1kK$V!y,$2!#?I+!vm/2;!vm4!u{$LQ1`!s+$!{<%!uW0f0Q!tt%!t]4!uW-3!z`=Gg0:Q6!tX,!0qJ$<Q!tm0C!tm1C!$y;%!vg0!0qj$3QA\!'SY&!sg-E!sg1!0c|%!#31-dfa!x;/_!zT51`QAJf1!wo,G!vD&SA`!z61`!wo1a!v80G!v8+G!v8<f1!u40F!v2%O!tF4b!'V9%!s>1Q28Q1j!t3-2QA`O3SAc!u2,H!sj+d!'W$+!sA%I!sA+e!sp0I!v8%f!vS0e!vS/g!{h&h!vV5Q1`!+]M$!vD,d!%Lk,AiO1SA!$zt/5K!vG+K!}H%k!vJ<!u1'J!u1+!,M[&2QQAi!te&!+wl+!u3&f!u3,!sI&nQ!#7w3!s]/An!+Ln,!&X%&!uB%!&Vy,e!s8$!&X//!s8%!sG+!ux+!&PF+!t-&Q2Q!sC&e!%5},!u`&d!t?,e!t?/!1ic%!t?'!sG$f!sG/g!s8$!#7Y/dfh!ut2!tI,g!tI4SAof0!t$&h!t$/!sV$!'qi'p+0!#;F-2QQ7o!t&2k!xd/!&S?$SAqO3i2W3c0s!vz$WSAr!%3y%!s^+!'g%,SAs!te%2fk!+f=$X1B!s_$Xi2Y1A!s1$Y!%6,$!+c|'10!+X`$000i2Z2H!+k8$Z!&U-/!ve%!vt+!wO+2!&QJ0!sO%f!v|,!sO&f!sO&Q!vK%!sO'!vK-!sO&i!sO'!zb&!uW&!v&%tQArQ1!%iF\!#^n%v!$==%>o!&Tc$3!%i$+!%@u'8]O3SAuQ>oO3SA!$wX'!#H~?!xL,1dQ8@Q2v!y]'!u6&w!#^,$2j!#AY%!#Dz-!#Hr$f0!xw$!%i;'!su+AsQ!se'At!#EZ/!+wF$1dQAp!sI$SA!+|L,AS!y=,l!zy2SAy!~-3q!s`+f0Q!sE-!z/%Aq!zl%Ax!sf$g0@]SQAp!u[/3O6!uX%!{6%!u[1f0!%Gs%Z!z[%!zV%!zQC!zK,!&W]'1!&W]0QQAm!t`'^8!#5'$!%l]C!'\39!yV@8]!'ak06!x~;!~C'AQ29O3!'ZT'!%lz/Ajg0@^YSAzQAi!+ZO,!#8q9Q1!#<8%jQ!#8<9ei2[2H!%BY$[!'gQ'j!#8N+O2SA{!+nHC!s+/!vR%f1Q;C!'g60!&pf/A|!#vL_;]Q!$j<+YO2SA}!#tNJ!#XX8!-5iBA}Q6!-@d88N!#TDI!#j63!w1$f0O2Q?\f4!#T'9!#hh+!#:r-!#=o-L!#=o'LO1O3!#9Y'~!#T]4!0e}$!s2+f1p+03=!'_~1!yc<x!ycC!y],!'^]-1!'^]:i2\2H!}b%\!z:%;!#C$+!#Eh%bQAcQ!#B3'AeQ!#Ag'!tu9x!#AM&!tt<f1QAl!{8=!zWbA}Q8>!'bV,!zLY!#:0@pQ6IQ!{W,!+v~0!zL];f0!w;%?I!zLF!yu%!ya+!$'[-LO1f5!yp0SB0!w|A!#4XE!#4R,A{Q!swE!zls!zf,!sUH!#Q`+!1@V'!#Mj$g0@`P!s7-1!#:s%Vf5f0f4O7i2]2Ej!s:$]!'qK&AYO1Q;L!s]&!#Tv%!'~E+!s=/3QAX!+rq$!t2+f6O!+rp0!s@%DO1f7!#FD/!#3\,FO1f9O3SB!#?o%B!#N|/f1!#T#2!#Mk%E!}x-!#S|%B3!#Km-_!#EO,B4O1SB5QB1!#VI?!sy&EO1f8O3SB6!#eq5={!#}N2B7!#:DE!s6+]!'iK0!%BR/!s[58L!'ipcA}Q!-Ut'>KO2SB8!#3:I!#?lVB8Q8O!#3:+!'uK,!#37K!#g{38T!#C}%2f!w6$9!#@B+4!#gpC!z28GO1f:O3SB:!#D4$!~75!z0/!#T9'!~F$aQB:!y\9:!sV,f1f!$>Q'!uE$!'{<'B6O!-^q&B2!#PO'!{[1Q1xQ!{3$!zq=!#3[$!'rK21!+uH:i2^3N!~J&^!s[K!2Bp-!#b;$p+03Q!#D;'!u$,UQ1df!&Mk,SB;Q!#fc3B<!w3+AN!u='!#ht&0giSB=!t=0!vl&>O1QALO4f1O3g0@a2!sK:f!sM$5!tl/B<g0@biQ1bO1SB>O!xv-!t:>KQ2j!#i,2!sF,O3!#[k-!te%QB>O!-5w,2Q!#kr2>!#AE,>O1QB;f1O4Q!ta1!#kk$!#jB%!sy'!#7X$!s+$2O9i2_2Hq!s4$_i2`2M!s2%`Q17QAG!#n9+!#mI&AIO6!|&-`f0f1fBO2!sP5!tQ/;!uR$6QAz!#6I%U!#6I-?O!#6+&!vH5!1}@'5<!vH3!wV$?!#81%@!vK,4>!s_'B@O3SBAeQBAQ;2p+0!3;a%!#O{$!,DM&!s>13SBB!|d$B!sK4W!sK/C!sK$CO1!+m4JvO1SBDO1SBEO1SB!&^C+BGQ26fxQ!%]D3QAP!%[K5!%_t%5?!%_t<AP!%_h?Y!%_hA!t%<!%_h05?O!%_h'B!$^}-!%_h?!&WH6!%zM5!#qW%BI!tw9p+01!'Gc6sQBI!%`&B!u-$!#3_,J!%`&$!t@%!%`&?!uh%!%`&:BJ!vS8BH!%zJEO2f5!|7%6p+05:!0$&+p!#rD/3SBK!#bM/Y!#_i-Z!s8$O3O2SBL!#]9/Y!sJ,!}8&Y!#6-%O2SB!#r3&!#p4+3fY!t2,Z!t2/[!s8$!s^%N!$#O;=uQ!'4=,4O!']DI9!#@Y1!#S},!$KH`!#St$gO2SBO!+3k/SBP!#S}Z!'<_GBO!#S}4!s]F!tn-Q!#@sZ!wv%!+Am,SBR!-m5-!#zx$BS!xI+!,A<+3!$&,D!y0$\!y0$!s0$f]f3f1!#@0/\!#e%3Z!y],!zE&Z!zE-T!#ZKI!yL&!s<1;C!#ZC/BU!+Bn0!yaO!y%\!#_4@\Q6I!x~,!#RZj7NQ27Q=|f2O2!#Z$Jf!#y6+!x{']!wV&\!wV&!xB%!x@8!';U9!#3e&!t$+g06l;SBV!#;^%xQ1cQBGfz!#;/51df[!#79-W!#;>=A!#;><BW!&RS$BX!#;A:[!#;ABA!#;AHA!#;A,Y!#;AJ[!#;AI!1wN$BZ!#;A<]!#9w8Z!#;ACA!#;A0[!#;A%A!#;ADA!#;A?[!#;A8Y!&6eFB\f!t0$!tX$<!&6b?!&DZ?!0&^4!s$5SB]!&6K+B]!&TM$B^g06nFSB_!+\J+!'Zw+e!xW$!sN$`Q!+1Q$3qO1SB!3VU$UO1SB!&h8&BaQB!&h8$SBcg0@dQSBdg0@fESBeg0@h9SBfp+05;QB\!&7H+2vQAV!zy&gQ!#7a%LQ;PQ;N!#]p%SBhO1Q1x!&]>+LQ!#k?%LQ;Pf0!sD&!s8%f1Q1`O3SBi!$8T&!s<$0!s<$!s[,1!sy+1000SBjQBi!sD,2!sD0g074Tf0O1!,[F8!td$GQ1LQB!$,5$Gf0Q;N!{>$df!%}6,!u]&k!$&T%!$A%&!tD&N!#p#$SBl!ty%B9!u7-2!sC$3SBm!sU,!0$w$Bn!sU$!u>'oQB9!sI,3f2O2SBp!sI-g0756!,]e>!uE$!&/y%SB!#s-$2QBo!uQ$Q!s+$JSBrf0!x&$Z!uK&sQ!$mR$!$N$%CQ!$N1;u!$N15SBt!#A^-!+'BCBQ!#?8H!&bA%!+UJ'Bu!#9`B!}u$!+]y&!x0%1!x04vQ!+Tm/!&b-$_f4!%}w'!'M^$\!s6&\Q2QQBgQ2YO2g075VSBwQ!{T%!$E;8hQ!&dW&Bx!'RD+!#E$$!vH^!$e-[>qO!$PSF>q!%r%2By!w6J!$6H'B!1\B%Bv!$c$2!w+%]f2O!,wV,!s0$P!#3X&!#;}9B!#:w9Bg!#;r:\!#;rBB!#;rHB!#;r,z!#;rJ\!#;rIB!#:g${!#;r<^!#:P8{!#;rCB!#;r0|!#;r%B!#;rDB!#;r?|!wN9z!#;rCSB}!#9&,!$$v&\!#Wy,!#XZ$~Q12Q8!#[%$!$D{'!#vK%1!$0`,8@!#^}%9O3SC0i2a2c!#5P$a!$0B&9!#IT&3O6!#YO%!#k[$!#^R&!s:+!sl&1Q;!#kj,!,Mg$!,w-'!s>03SC2Q4?QC2O1!sK5E!sK+3!sK$3!#Y_@RQ!#YG,C4!/`h$1@!yo5Q1df`!xE-C!&Ww6!|B'F!#EA<C5!#YY?`!|JCF!|JIF!|J,C6!|JK`!|JJF!ux%7!|J=!'o36sQC7!|JDF!|J0C!,zs%!t@%!|JAF!|J?C8!vS8C6!#YYGSC9f<!}V%6p+05A!0Z`,!tK,!z4%:Q!#L#'`Q1cQC4p+01!w46QA_!yX>G!#`3=_!yX@a!yXCG!yXIG!yX-;!yXKa!yXJG!xM%<!yX=c!x69<!yXDG!yX1!,|d%!t@%!yXAG!yX@=!yX9;!#KpFC>f!tS$C!y[$!#KpH!s%8!sG-!,%<@!s$1SC?!#L++C?!#K/$C@g0@imSCA!+V:%!+/=%WO1SC!,%P,C!,%P%CCQ7_Q!#L+$3JO1SCD!#L++CD!sK&Eg0@j_SCFg0@lSSCGg0@nGSCH!|G$QC>!&zS,!w<$H!#9S+LQ;NQ!,$v$70p+01CQ1zO!$|\&SCI!#HX%!#:=-O!sc02Q!s|&IO!&,'%<FO2SCJ!s`5!tL8f!/fs$O!sb$SCKO2SCL!tDD!tA+f0O2SCM!sW/BqQBr!&Ec&!$LG$!sc%2Q!#}D,!$c|D=x!#Ea'=x!%9DO8TQBS!#_x4f0Q1!$O5&JO1f!zf$N!#HQ0QCKQBw!u$&!$D<>!#d/P:!/K@0<d!#FfF27Q2:!/J[%!+Nk+!y1'O!#Fh0Q1Op!37~%!#Fl%SCPO6!y6,H!y6&SCQQBw!x{1!u_Vt!uCR6{Q!u%4!y8+p!033$!u0,RO6!{w&B!,9\$CSfj!s:-2HO2SCTfz!#II'!|u&!#9S9H!#9S<1dfb!#Np1!#9_:b!#9_BH!#9_HH!#9_,U!#9_Jb!#9_IH!#8T$V!#9_<d!#8=8V!#9_CH!#9_0!,zh%!t@%!#9_@H!#9_?W!#9_8U!#I]DC!+?H,!~]&!z+$!$'S'Bh!#[b$!~U,!/0w$C!1H5$!#|-%!49`&!4#@0!sD&3]!s`'!yb%JO1O3O2!,[%&5JO!$+T2!s>+!#5j'!$7;'I!#I`'!$6d0!s>&3!#6[/!sP$O2QCYQ!$7>4K!sX'!uh2;NQ!$y>$2SCZ!#]Q%O2SC[!ucNM!uc+M!uc2M!uc:!sN$!$711L!#DQ'\!#M;%!sR,!$U`$!$0g'C\!-5O'!#X445}!+'J,!&8q+!#[U,C]!#oe78L!$Jx/2!#o>L!$6<V;D!$7R+1UO2SC!0`R'C_!,+oDC_!$6lh!,'O'C`QBS!$6cK!yV+!yK$!,$Y$2SCa!yLNN!yL+N!yL2N!yL:!sN$!#='+NO1f1f7!#pV/!,%I60!$5G7!#Sf$IO1!/3C-!{|-!sF+!#d~$!~u/!2CI%2SCbO1SCc!~x+4EQ!0~r$!u^/I!u^+I!u^'SCd!sq,!ua8!sQ$!$0F%g0A0;SCe!%xV$5IO!~d-O3SCfeQCfp+05:!#TL%D!#8^4Q1dfd!#74-!'MI6A!#4a,!#;E9Cg!#;9?d!#;9BJ!#;9HJ!#;9,h!#;9Jd!#;9I!$W$$Ci!#;9<f!#9o8i!#;9CJ!#;90j!#;9%J!#;9DJ!#;9?j!#;98h!#MrGkO2SClf@Q!/bW$C!,YR$SCmQ!/'N-!s=$!/bW,Cn!sE7!/bW'Co!sE7!/bW2Cp!sL7!/bW'Cq!sE7!/bW'Cr!sE7!/bW0Cs!sJ7!/bW0Ct!sJ7!/bW'Cu!sB4!/bW'CvO2SCwO2SCxO2SCyO2SCzO2SC{O2SC|O2SC}!/bW1!sj&!,{t'C~!tM7!/bW-D0!sH7!/bW-D1!sH7!/bW'D2!sE7!/bW'D3!sE7!/bW,D4!sD4!/bW'D5O2SD6O2SD7O2SD8O2SD9!/0],!#3y$Ck!&d&'3SD:!/bZ28~!#H\%D!&dQ,D;ft!#6{+!-id,!ss-2f0QD!/\X5!/bH/D:!/bH+Cl!t0/<!0Dc$!to2!tC63f0QD!/\T5!t#&C~eQ87QD0QD9!up6>O3SD=!/b>595!un,>O2SD>fu!ui<!/b3$D>!ud5p!/b31D=p!/b3-Cl!t+&?!ue0!/b688f0QD?!u`5!sx,D!/2i$D1QD8!uc6WO3SD@!/b-59:!uc,WO2SDAfv!uc<!/a{$DA!uc9!/a{-D@!/a{/Cl!t+&B!uc0!/a~8=f0QDB!uc9!sx%D!/2:$D2QD7!uc6{O3SDC!/av29?!u`,{O2SDDfw!u`<!/an$DD!{'7!/an,DC!/an+Cl!s~&E!uZ0!/aq8Bf0QDE!zy7!su$D!/1H$D3QD6!uW53HO3SDF!/ai29D!uW+3HO2SDGfx!uW;!/aa%D!/7a6!/aa-DF!/aa+Cl!s~&H!uW/!/ad9Gf0QD!/7K6!su%D!/0V$D4QD5!uW52IO3SDI!/a\49I!uY+2IO2SDJfy!uY;!/aR%D!/aRDDI!/aR-Cl!t&&K!u]/!/aU9Lf0QD!/aJ>D4e!z`6@O3SDL!/aM29N!z`,@O2SDMfz!z`<!/aE$D!/8'4!/aE0DL!/aE+Cl!s~&N!z`0!/aH8Qf0QDN!x/6!su%D5!/a=0Cm!x?$CnQC}!ug6TO3SDO!/a@29S!ug,TO2SDPfk!ug<!/a8$D!/bx4!/a80DO!/a8+Cl!s~&Q!ug0!/a;8Vf0QD!/9k4!/a0&Cn!s&%87QCoQC|!u[6zO3SDR!/a329X!u[,zO2SDSfl!u[<!/a'$DS!u[7!/a',DRQ!/a''Cl!s~&T!u[0!/a-8[f0QDT!u[7!su$Co!s&%87QCpQC{!u[6\O3SDU!/`~99]!ub,\O2SDVfm!ub<!/`o$D!/:[6!/`o5DU!/`o3Cl!t4&W!up0!/`r8`f0QD!/:S6!s|0Cp!s&%87QCqQCz!uw57SO3SDX!/`j29b!up+7SO2SDYfn!up;!/`b%D!/fY62!/`b,DX!/`b+Cl!s~&Z!ub/!/`e9ef0QD!/fQ6!su%Cq!s&%87QCrQCy!xT6?O3SD[!/`]29g!xM,?O2SD\fo!xM<!/`U$D\!u[7!/`U,D[!/`U+Cl!s~&]!x?0!/`X8jf0QD]!u[7!su$Cr!s&%87QCsQCx!#9\5LO3SD^!/`P79l!#9_+LO2SD_fp!#9_;!/`C$D_!}k7!#Ld&!ue+^!s:/!#9e%!t0$`!#9e/!/`F8of0QD`!}u7!sz,Cs!s&%87QCtQCw!xL6YO3SDa!/`>79q!xQ,YO2SDbfq!xQ<!/`1$Db!uo7e!uo3a!s:/!x[&!t0$c!x[0!/`48tf0QDc!uo7!sz,Ct!s&%87QCuQCv!uo6nO3SDd!/`+29v!uj,nO2SDefr!uj<!/_|$D!0/o7!/_|,Dd!/_|+Cl!s~&f!u`0!/`#8yf0QD!/>h6!su%Cu!s&%!uR5]O3SDg!/_w29{!uR,]O2SDhfs!uR<!/_o$D!/k@6!/_o-Dg!/_o+Cl!s~&i!uR0!/_r8~f0QD!/k86!su%Cv!s&$!#?>-!#?D%1FQClQ7^O2!up'!#Yy+1!#SO0!#_6$E!#_65A!#_#>K!$,s=!#_#@e!#_#BK!#_#HK!#_#+D!+-MKe!#_#IK!#Sa$k!#_#<!v;7sQD!+-PC5!0g+0D!+-P%!t@%!#_#@K!#_#>D!+-P8Dj!$4MHDmQ7!-RY%!xO,!#YJ0!sI&6!/9X$!sA7!-NE'!sd=!-NI'!sI=<O3!xx-!sI8!-NQ7!va&2SDn!s\9!-NX1!xS'o!#s9+!sQ+!-N\-!sN$1SDpO!2O@,!$G@$0124!#^W533O3SDq!#uu-SD!#`x636O3SDs!#f4,3SD!#`Y638O3SDu!v|&!sO&v!sO7:O3SDw!w&&!sO&x!sO7<O3SDy!#i',3SDz!sO7>O3SD{!w66J!w6'|O3SD}!sb7@O3SD~!w<0!#hj$E0O3SE1!sW4BO3SE2!wB,J!wB$E3O3SE4O2SE5O2SE6O2SE7O2SE8O2SE!#`98AO3SE:!s<$8!%GM$!{@-!x&&!-wX%!wn+!#{u'!#881!/iL$!#8h'A!/L37!x]-!#8I&E:!s<1!#8P%AO2SE;!#8P/!/iY7:Df0QE!#aQ4!#|h/eQD!#C>$DtQE!#`H52HO3SE<!v#/!#5;+!v#&SE=!#8w3E=!#zC/!v=%!#Cl'HO2SE>f|!#Cl;!#Y$$E!#`x5!{U/!vG+<!s<1!#Cp%!t4$!#a$/!/if8:If0QE!#a$5!s|1D!#@}$DvQE!#a+6fO3SE!/p=09!vG4!/p='!}A'QE!/p='9!vG51fO2SEBf}!#?+;!/ia$E!/p@79!vG5@!s<1!yh&!t4$C!yh0!/id7:Nf0QE!/p87!s|/D!0?9$DxQE!#ah53`O3SED!vG0;!vG4!0vy'!#49&QEE!vG';!vG53`O2SEFf~!vG;!/i_%EF!vG7;!vG5D!s<1!#_x%!t4$G!#_x/!/ib7:Sf0QEG!vG7!s|/Dx!vG%zQE!#bX51XO3SEH!vG/!#:x,!#420!#7-'!#42:X!#420X!#428[!v#5H!s<1!yH&XO2SEI!yH0!/i@7:Xf0QEI!#426!s|/Dz!v#%}QE!#c$51SO3SE!/sI/Dn!yA,!,ah&D|QE!/s;&D|!|T/SO2SELp!4lY$!v?:!#U}$E!/s:6D|!v--J!s5&!v#&!t%$M!v#0!#U}7:]f0QE!/r|6!su%D}!ux$E1QE4!|B6qO3SEN!ux0!1E^+E!#SZ&E0QE!05#&E0!|,/qO2SEPp+01B!|0<!/hq$E!#a&6E!/^=,EN!s5&!{z&!t%$!#a&/!/ht8:bf0QE!#a&6!su%E1!#N#6|O3SER!uo0!1Iq+ES!uo'3QE!'rZ&E3!xi/|O2SETp+01C!xi<!/hf$E!0F,6E3!uo-R!s5&!xi&!t%$U!xi0!/hi7:gf0QE!0E}6!su%E4!/h^2!$-J'JO2f0O!0+?,DqQ34g0A1nSEV!sK,SE!/5M$!sN,sQ37Q!s<4uQ39!s<5wQ3;!s<5yQ3=!s<5!#CQ2!sH%!&'I$!sL,!#C;+!sF'!#GL&!#B}&!s>%1!#G<2eQ1GQEW!#CW$O3!y$62}O3SEXQ!y$-1J!#953!%zX&!sA%JO1QEY!'w}&J!#9542}O2SEZfi!#?w;!/kV$E!#`v40!sw-!yA,X!s<1!#?w%!t4$[!#?w/!/kY7:lf0QE!/v:41!t:7!#F}'!/gw+!sG&fBQ8!&Bx%f@!&Be&Q2!s9+!&D;'SE\!x'$!%@X&@!'/c/SE]!sD2!'=;+SE^!sw$N!s]&!&F:$SE_!s</!&ZZ0SE`!sC0!&g0/SEa!t:3!'RY2SEb!sF0!'V-2SEcO2SEdO2SEeO2SEfO2SEgO2SEhO2SEiO2fCQ87QE\QEifD!s1$]QEhfM!s1$^QEgfN!s1$_QEffE!s1$`QEefG!s1$aQEdfI!s1$bQEcfOfP!#Y:4Kf@O!#|#$!tz-!%DN4!zE$O6!&~h'f@!'3c75!2:D$6f>fL!x1%!s|:1l!}#'!sz<3!sI,O2eg0A3aSEjQEWf@!#[8+!$I4+L!$I-&N!#VG,!$G0%!$Ve;!sJ%f4!$Tv'!sp+CZQCY!sa&e!$>C%J!$k_,L!$>]/!$:F&!$JQ04@O2SEk!sl+!s^$g0A5VSEl!vO,!sD%O9i2b2E!,X+$b!$QU$!s+%ODi2c2L!1wT$c!$Fz':O1Q!%1r0!$dq&!$_+1C@Q!$]Q$CCQCEQCFQCGQ!$\VICI!%%I-!#4Z%!$Zs,CJ!sF5!sm7L!smBM!%&X/2Q!%$B-Bl!%&W$4?QB9O1SEm!%$A%4?QBmO1!sM'n!%&I-EnQE!%$T&Bp!%&E08\!%$$C!+2I%SEo!t\&EnpB1!s>$1!s>$p!$]A8!$Jq,!$]AD!$JM9=xO6SE!&Np+Eq!$]]OC`QBS!$IF'!$I84Q!$]S6CPO6QCQQCRO6Q!$Y+%!$Xw5!$S?$!/?l+!2GP+!u}%!$u~&SEr!'PJ$E!/2t+!&LU%!$G81ErO3SEt!%P=$!sN%!&M$+!$JQ-EtO2SEu!$}N$Eu!2Ge%O1!sY,!$w$'!$KA1EuO3SEvO2Q28QEv!2Gq&!#>L$!/>:BRQBEO1SE!5`p'SEx!#gu%C!#gu51df!+s9,SEy!#h+=I!#h+<Ey!#h+?c!#h+BI!#h+HI!#h++E!$~wKc!#h+I!&3J$E!$~w=!#hv8E!$~wDI!#h+/E!$~w&IO!#h+CI!#h+>E!$~w8Ez!%P-H?p+05E!$uP$DO3p+02Rf5f2O2QEs!{e6JO1!|M,J!|M/!&-?,!{n4!sh/K!sh/K!sh3SE}!|<&}!2P{>!$TRFL!t7/L!t73O3SE!2',%E~!/NV'fQ3\!$[_,3!~`0!+L9$!sv%!3]U0F0O3!#hD%Hf2Q3Lp+03g!2O8%!2Hl+!se,M!vX4!tI/N!tI&!vk>!tZ/!0+v0F1!vf$F!vY$;QF!'TK$!tl4h!/}]-!vc8LQ!uM%SF!&oV%F!3ND'!t{/O!t{/!wlN!u8/!0-=/SF4!wg&F5!wg%F5!20h'!u:0i!u:+!y4PLQF!$Wr&F!'{[%F6!xq-12!snL!tx$SF7O3Q12Q6{!#>K$f0!'_2$F7O1SF8g0A7ISF9!s;+2!u-4F!/}?%F!3Iw&!#?V&!v@'!-8{012Q5!+H/$4f7!#7@%Q!/WN$!xF$;!s:,!2Wg$!st2R!st3!zf1f0O3SF:!#pV&f4!su&!-@p$1i!{?5!sF+!{2%!t<1S!t<4!z69F:O2SF!3Dz%F;!zv/!tR,S!tR%j!z}F!sW+!wk%<!t#&<!{++!tu1T!tu9!s9&!x'&;O1SF=!ws&=!zU/4f!#wG&!0-?%k!xT3!si%!t{@T!#Td%1SF>!t3&>!y$'!,A:,Exp+01O!#=b8o!#9],F?!#=b=U!#=b<F?!#=b?o!#=bBU!#=bHU!#=b+F@!#=bJo!#=bI!-$9$FA!#=b;21!sp8FA!#=bCUO!#=b-FB!#=b%U!#=bDU!#=b>FB!vS8F@!$^iFFCfKp+05Qp+05PQ7!-QwL!%RX1RQ6EO1!s$ESFD!%,N+FD!,Fa+iQ>vQ<tg0A9?g0A;3g0A<gp+05OQFC!$zZ5!zv%p!vq/E!zv>V!zv>E!zv@p!zvCV!zvIV!zv-F!zvKp!zvJV!ux%G!zv=!yT:G!zvDV!zv1H!zv&V!zvEV!zv@H!zv9F!zvFQ16!,u98RQ!#L-+p+01!,ty32HQ4=!y%&W!tm<!yr%q!um/I!yr>W!yr>I!yr@q!yrCW!yrIW!yr-J!yrKq!yrJ!0>o$FK!yr=!,mj8FK!yrDW!yr1L!yr&W!yrEW!yr@L!yr9J!#LNF3SFMfMp+05Sp+05R!#5lWR!s>33`O1!s$KSFN!#5{,N!#5{$=7Q7iQ7iQ=9g0A>[g0A@Og0ABCp+05QQFM!#5{5!{U/X!{UBr!wP/O!{U>X!{U>O!{U@r!{UCX!{UI!,}&+SFP!{UKr!{UJ!-$Q$FQ!{U=!,z,8FQ!{UD!-$T0FR!{U&!-$TD5!-$T?FR!{U9P!{UH!,1g>!#[^$DO1SFSO1SFT!za,Up+01S!yx$<Q2Q!y~,!,wM&SFV!%Ag$=8O2SF!5P3&!sK+O2SFX!zo6FV!z`;s!v[/Y!z`>Y!z`>Y!z`@s!z`CY!z`I!,yb+SFZ!z`Ks!z`J!v[&[!z`=!,vx8F!-NcC5!,}40F!-Nc%5!,}4D5!,}4?F!-Nc8FZ!#77I]fOp+05Up+05T!-dK%FWQFXQ=!z5-!'-;/!s%%!%5A$=vQ=wO3SF^!%}]?5!s<17!+`Q-!sC,!sS+?pO4SF_O!-bO/!sw9!s6+!-c$$!t82=Q!t83!s2'O4SF`O4SFa!#k%Cd!&F0v8PQ8O!-`o,6SFb!t6C!/Bg-!&/GVO!&fS,!$3%$TO2SFcQ6p!+u2'SFd!&%Ov!%j}$F!'}{'?sO7SF!048+=@O!'};`!+Ya&!zg6!#qz$2f3f5!&bW,SF!&Y`%f5!%c]$Fg!sN'Q!'tE$!#aG+SFhQ27Q?~f9O2SFi!s3%!-a0$!-`dC!%:\6!+WQ5f!0W+$4p+05Z!#[o&1O!#xl%Z!&@q'!s0$!sL+!}X%ZO1f8fCf!2Sk$p+03O!'|h&O2O4!,j_-!#9T&!#8l5XO4QF]O3SFj!~s07!-`VL!#:}01RQ!,4qHSFk!#Bu,k!,S4+!%X:&2J!%}@,J!sF&ig0AD7g0AEkg0AG_p+05SQFj!#z+,!#\#$!,S&5FU!,S&&p+01U!v,6!-`L,!w'%!-/r$Fl!#7/62HQFl!s=8!#=S'[!#DSAu!#8l-m!#<q=[!#<q=m!#<q?u!#<qB[!#<qH!-0R+SFn!#<qJu!#<qI!w,&o!#<q<!-%v8Fo!#<qC!-3|0Fp!#<q%!-3|D5!-3|?Fp!#<q8n!#<qGO3SFqO3O2fQp+05W!#r[$V!$$x+!yi4!zS/!-@w9!z7/Z!z7B!&v9,SFr!z7>Z!z7>r!z7@t!z7CZ!z7I!-BR+SFs!z7Kt!z7J!-Ey$Ft!z7=!-7;8Ft!z7D!-E|0F!/&A%5!-E|D5!-E|?Fu!z79s!z7JQ16g05aJSFv!#[87!#K[+!#5{<Q32Q!#5j%FqO3SFw!{-&!{+$!%j]<<!#925!,w^>SFx!#8q,x!%i8$Fy!#Th&`!+fV+!#5|'g0AISg0AKGg0AM;p+05Uf_QFw!,Fu/32!|_0!-<?$FzO2SF{!sI$8!#ut+!sQ1!-6^$F|O2SF}!$3@1!%bv2!-jFQ!'mu'EO3Q=gO3SF~Q8OQF~!&,v'!$1CK!$A1%d!#:p$31O2Q=jO2SG0QG0O!-j1/!$`I']O1!63N$!#?'$Q1dQF{!$9U$=mQF{!,I:+!#BO5!#J&,!#H+f!#G>f!#FSD!#Eb,;e!#Eb~FfQFgQFhQ!#Du01V!#Dut\!#Du3\!#Du'\!#Du'\!#Du'\O1f:fEfHp+023!&eL$!#Du%SG1p+02_!#@[,G1O2!|['!~w4F{!#:37Fz!#:J@\!#:JAv!#6E,G2!#:J=\!#:J<G!%jI@v!#:JB\!#:JH!-Im,G3!#:JJv!#:JI!#4T$G4!#:J<!-?g8G4!#:JC!-Ip0G!3-$%5!-IpD5!-Ip?G5!vS8G3!#:JI!#nY=!#:J$SO1SG6!#:O-W!z$6!#}w1]O1O3!zh9}!s=9|!s=8!{#+]!{#B!,u-,SG!,a_=!th$!vO72vQG!,a_@w!{#C]!{#I!-Kb,G!,a_K!-Q#8!{#5!#<&$G9!{#=!-@R8G!,a\C5!-Ke0G:!{#&!-KeD5!-Ke?G:!vS8G8!{#LO3SG;fSp+05Yp+05X!#~TY!/V`DSG<!#Ac+G<!#~J-!#SY$!-h'%=!0-r'!s7,!sS$g0ANog0APcg0ARWp+05WQG;!#8:8!|b2^!|b<!#Ay4!-Lm$G!-cQ72HQG=!s=8!||+^!||Bx!xw/!,~h6A!tV-!xL72vQG>!||@x!||C^!||I!-QB,G?!||K!-Tq8!||5!w,&@!||=!-E38G!,Qj7!||0!-Pw0GA!||&!-PwD5!-Pw?GA!vS8G?!||N!#q5;RQ!#8w+SGBp!&oP$!yn$!{22_O1O3SGC!|',SGD!vy&GCO2SGE!z^6GC!zu8!{e5!-N>$GF!{e;F!s=8!{e+_!{eBy!w`/!$,e6A!tV-!w572vQGG!{e@y!{eC!-REH5!-RE,G!&xuK!-Xl8!{e5!w,&!&xu<2!-Fy8G!&xuD!-RH0G!&xu&!-RHD5!-RH?G!&xu8GH!#9cOKfUp+05!#YX$!$c4&vQGC!$n1%!{;-LO!#P:,!vZ%!{q2`!{q%MO2SGN!']-,1!-@ZcbQ6O!'V/$!-@''!3`@%bQ1;!tq%3!-@-V!2xW$!-@#$GLO!'Uh,QGM!'Uf'GDQ>sQ!~B,!'REC!#oOE!09lD!$Fi%!wH'!'Q}/!#ku,!#4L&!~d5GEO4QGKO3SGO!xV0!#ku[2~O!#?>AO1SGP!#?@,P!#kp41QQ1\O1SGQ!#kx+GQ!#kx,TKg0AV?g0AX3p+05YQGO!&4y,w!s+$!#kx5GB!#kx-[!v06!#kx,!zz2a!zz%RO2SGS!#6k:S!s=9R!s=8!#7r4!-Rt$GT!t,;T!s=8!#7r'a!#7rA!-;;,SGU!#3;5A!tV-!#3B62vQGU!#7r?{!#7rB!-V{H5!-V{,GV!#7rJ!-],8!#7r4!w,&W!#7r<!->48G!&x}6!#7r0!-V~0GX!#7r%!-V~D5!-V~?G!&y_8GV!#7rMO3SGYO3O2fWp+05!6W^$5\!#m;=GN!zE9M!s=8!{55!-a|$GZ!{5;Z!s=8!{5+`!{5B!$fi,SG!$/c6A!tV-!v]72vQG[!{5@z!{5C!-f'H5!-f',G\!{5K!-jY8!{55!w,&]!{5=!-Z78G!&}t6!{51!-f-0G!,r|%5!-f-D5!-f-?G!,r|8G\!{5PQ16Q!#n47<Q1!$JF/!#878Q2wQ!#7p%GYO3SG_!|#&!{}$Q!#m--!,@[,!$ZJ0!#8]$`g0AYgg0A[[g0A]Op+05[fdQG_!#m</2w!#9P8b!#9P$aO2SGbO2SG!1x+/1dQ2u!s_'!$[o>c!sm%dO2SGeO2O2!#me11!'4\;7f1Q=Q!&C^-!#muK!#m{'UO3SGfQ=gO3!,lV,tO!'q}/Gf!#C6,!s8$;D!sK&!#BzI!#jL-!uN,!#n],!#=X%tO2SGgQ=jO2Q?KO!sC$Gg!ve+!0=H$!vC'!#j02f0QG!w0/p,1pO!0OC'dQGc!#o,'Gc!#o,+!t^-!w4?!$9&/!$9J4!$9i'F`O!,s]Z!#E4E!/oiO@W!&y\+Gh!#p{oGh!#p3^!w93!$f~,f0f1O2SG!5tJ%G!5tJ'!#pK$!sP/3f4O2SG!6wt%Gj!$h5'!#pKP!&^`$!#p3$b!#p3'bO1QGa!yd-f>fKfNO8!yf%SGkp+056QG`QGkO2!#3;&!#4_3Gc!#<38b!s=9a!s=8!#=:4!-kR$G!$3X:G!$3XAb!#=:A|!#95-!$3X>b!#=:=!$3X@|!#=:B!-oYH5!-oY,G!$3XK!-tW8!#=:4!w,&!$3X=!-a{8G!$3XD!-o\0G!$3X&!-o\D5!-o\?G!$3X8Gn!#=:O!#=<$!%:C2!&\Q<dO!&\Q%GqO!&\QPd!#yy'dO!&SF0d!&Pc2!$q+E!sj$SGr!x}%s!#<9'!&\y'cO!&\y8!s>&!&\y,!sP'O2QGq!&\y5eO!&\y5!&\_Og!uq+g!uq'SGt!t,&g!utV!sm&SGuO1SGv!&]23f!u%&SGw!$$//!'Sc45}!+T%<!#;V/!#;L/!-0@']!,lc0!s?,!sO+@~!s?:!s6C=Q!%D+'!'T`^!'mz-3`!|Z$6LO7SGx!$NpYGxO6!$My_=S!'<5/!sr+8QO!+[;d!#El%f!%P0'f1f3!$L@,!$L,'29O3f6!#<1K!&_1<`!~fRh!{s+h!~f2h!{pV!sj'1SGyO3!#=v+h!#=v'hO1f1fQfT!+]''B0!&er,Gw!1Bt$3\Q3LQ3\!u\6!4J%$!uWE!$5p'!uODQG!+82&HQ!%,;&GuO!#36,p+04!%_C,!#3z$aQ!#3<<QGv!'q1:0!'pT;!vJ%cO1fO!t:2!%JT-!-qN&!#8W/c!%JW%!xl-!&b,7c!x]+c!v42c!x]9GeO1SG!&HU,!%Z\'cO2QGzO3SG{eQG{p+05U!#aa%^Q!#A:4Gs!#AQ7!#OO-GrO2SG|!#B::!$+68Gr!s~;!#CA1!-yE$G}!t,;!$,T8!#CA'd!#CAA~!#?<-!-tn6A!tV-!#>i62vQG~!#CA?~!#CAB!-}LH5!-}L,H0!#CAJ!-w98!#CA4!w,%H1!#CA<!-hh8H1!uO8!#CA-!-}L0H!-[c%5!-}LD5!-}L?H!w79H0!#CAQO3SH3O2SH4fZQ!&d\$H!sh$2SH5Q!%~@-!s=$!&d\,H6!sE7!&d\'H7!sE7!&d\2H8!sL7!&d\'H9!sE7!&d\'H:!sE7!&d\0H;!sJ7!&d\0H<!sJ7!&d\'H=!sB4!&d\'H>O2SH?O2SH@O2SHAO2SHBO2SHCO2SHDO2SHE!&d\1!sj&!&d\'HF!tM7!&d\-HG!sH7!&d\-HH!sH7!&d\'HI!sE7!&d\'HJ!sE7!&d\,HK!sD4!&d\'HLO2SHMO2SHNO2SHOO2SHP!&'I1^QH3Q1!&d\'HQ!&d\;!3F>-HRp+01O!%g%7!sv-2f0QH!2bZ4!&d_0HQ!&d_+H!3Hj,SHS!%f}%!tr1!tC63f0QH!&Pj4!&d_&HFeQ87QHGQHP!us6>O3SHT!&d_>!3F:%HUp+01P!ul<!&db$H!%n}4!&db3HT!&db/H!3HT$SHV!uh0!&db<H!&Pk4!&db,HG!uf%HQHO!uf6WO3SHW!&db>!3F,%HXp+01Q!uf<!&de$HX!uf9!&de-HW!&de/H!3HG$SHY!uf0!&de<HY!uf9!sx%HH!uf%IQHN!uf6{O3SHZ!&de;!3F%%H[p!7Ri$!uc:!&dh$H!2e<6!&dh-HZ!&dh+H!3H7$SH\!u]0!&dh<H!2e46!su%HI!uZ%JQHM!uZ53HO3SH]!&dh;!3Ew%H^p+01S!uZ;!&dk%H!39Q7!#C<,H]!&dk+H!3H,$SH_!uZ/!&dk=H!39;7!su$HJ!uZ%KQHL!uZ52IO3SH`!&dk=!3Eg%Hap+01T!u\;!&dn%Ha!zu7!&dn/H`!&dn-H!3G}$SHb!u`/!&dn=Hb!zs7!sw&HKe!zi6@O3SHc!&dn;!3Ea%Hdp+01U!zi<!&dq$H!3:S4!&dq0Hc!&dq+H!3Go$SHe!zi0!&dq<H!&P74!&dq&HL!&dq0H5!xE%6QHE!uj6TO3SHf!&dq;!3EW%Hgp+01F!uj<!&dt$Hg!%yk6!&dt,Hf!&dt+H!3Ge$SHh!uj0!&dt<Hh!%y]6!su$H6!s&%87QH7QHD!u^6zO3SHi!&dt;!3EM%Hjp+01G!u^<!&dw$H!2h{7!&dw,Hi!&dw+H!3G[$SHk!u^0!&dw<H!2he7!su$H7!s&%87QH8QHC!u^6\O3SHl!&dwB!3E-%Hmp+01H!ue<!&dz$H!3>66!&dz5Hl!&dz3H!3GX$SHn!us0!&dz<H!2hb6!s|0H8!s&%87QH9QHB!uz57SO3SHo!&dz;!3E2%Hpp!7pZ$!us9!&d}%Hp!us7!&d},Ho!&d}+H!3G@$SHq!ue/!&d}=Hq!ue7!su$H9!s&%87QH:QHA!xZ6?O3SHr!&d};!3E$%Hsp+01J!xS<!&e$$Hs!u^7!&e$,Hr!&e$+H!3G6$SHt!xE0!&e$<Ht!u^7!su$H:!s&%87QH;QH@!#9q5LO3SHu!&e$@!3Dg%Hvp+01K!#9t;!&e'$Hv!}w7!#M3&!uh+u!s:/!#9z%!t3$w!#9z/!&e'<Hw!~%7!sz,H;!s&%87QH<QH?!xR6YO3SHx!&e'@!3DX%Hyp+01L!xW<!&e-$Hy!ur7e!ur3x!s:/!xa&!t3$z!xa0!&e-<Hz!ur7!sz,H<!s&%87QH=QH>!ur6nO3SH{!&e-;!3DX%H|p+01M!um<!&e1$H!3CN6!&e1-H{!&e1+H!3Ff$SH}!uc0!&e1<H!3CF6!su%H=!s&%!uU5]O3SH~!&e1;!3DN%I!s3$N!uU<!&e4$I0!xD7!&e4,H~!&e4+H!3F\$SI1!uU0!&e4<I1!x:7!su$H>!s&$O!&2v1!&e4$H4Q!&e4-GsQ1!&e,6!/He32H!#hoEeO1O3SI2O2O1SI!$^2;!#bq'I2O2SI4!#aj9I4!s=92!s~;!#bq1!/N,$I5!t,;5!s=8!#bq'e!#bq@p+01!/Kl-I!%%C6A!tY-!#^D62vQI6!#bt>!t4%!#bwA!/R:H5!/R:,I7!#bwIp!/`V;!#bz4!w6&8!#bz<!/2#8I!$qQ6!#bz0!/R=0I!0w\%5!/R=D5!/R=?I9!vV8I7!#bzSO2SI:Q!&hW0!{t$!|j0!sI&!&hW6!sA&!&hW+!sd<!&hW+!sI<!&hW+!sI<!&hW8!vo%2SI;!s\9!&hW2!xa&<!#~o+!sQ+!&hW/eO1O1SI=O!&hWD!#`C$33O3SI>!$%7/I?!#a2536O3SI@QGsO3SIA!sH78O3SIB!vu&!sq&C!sO7:O3SI!&Ys&!sO&E!sO7<O3SIF!#m,,3SI!#d#63>O3SIH!w/6d!w/'IO3SI!#c[63@O3SIK!w50!#ll$ILO3SIM!sW4BO3SIN!w;,d!w;%OO3SIPO2SIQO2SIRO2SISO2SITO2SIU!#d,7AO3SI!2bL+!#x;'!ye$!w{&!&hP-!tg$!t_'!#;T1!&hP-^!&hP@d!#@~-IV!s<1!#;l%AO2SIW!#;l/!&hP<I!'1~6!s|0I?eQ87QIAQIU!#Ff5HO3SI!&OW/I3!ux2Gs!uq;!&gp%!#G4'H!uq8Gs!uj-X!s5&!#FY%HO2SI!#aJ/!&gl=I!#aJ5!su&IA!u\%CQIT!x]6fO3SIZ!u\/!#42,!uc%SI[!s_&!|V+QI[!&ge/!xs%!xW+fO2SI\p+01X!#A`;!&gh$I!'2Y6!}e-!v<+Z!s<1!y$&!t7$]!y$0!&gh<I!'2g6!s|0IC!vJ%EQIS!vJ53`O3SI!3HH/!#73,!vJ'!3H@&!#3Q'QI_!&gh/!vJ13`O2SI`p+01Y!vJ;!&gk%I!3HT6!#4`,!vJ+^!s<1!#bx%!t7$a!#bx/!&gk<I!3HZ6!s|0IE!vJ%GQIR!yn6XO3SI!1%h/!#:4,!#3M0!#6I'!#3M:X!#3M0!&gk>!v#1b!s<1!yK&XO2SIc!yK0!&gk<I!'3W6!s|0I!#mx$IJQIQ!v#6SO3SId!v#/I;!yD,!#H[&IIQIe!v/&II!|Z/SO2SIfp+01[!|Z<!#Xk$I!'2p40QII!v--d!s5&!v#&!t%$g!v#0!&gk<I!#b,41!su&I!#hz$IMQI!#sZ53qO3SI!3KM/I<!ux,!,bb&ILQI!3K?&IL!|0/qO2SIjp+01\!|0<!&gk$I!#aA6IL!ux-h!s5&!{z&!t%$!#aA/!&gk=I!#aA6!su%IM!#Pa6|O3SIl!uo0=!uo,!3{e&IOQIm!uo'O!xi/|O2SInp!8<K$!xi:!&gk$In!uo7!#d2,Il!s5&!xi&!t%$o!xi0!&gk<Io!uo7!su$IP!&gk;dO!&gk1I>Q34Q!&gf'dO2SIpO!#E{/I@Q37Q!s<4BQ39!s<5DQ3;!s<5FQ3=!s<5!#Bg2!sH%2O!&gf/!#BQ,!sF'!#F[&!#B;&!s>%1O!&gf6Ip!#Bm$O3!x{62}O3SI!,L//!&db$!#93/r!s_'J!#93'r!&gf/!#9302}O2SIsp+01D!y8;!&gi%I!#b06!sz,!y?,q!s<1!#?t%!t7$!#b>/!&gi=I!#b>6!t:6!#F>'!&gi,!sG%f\Q!&gi'Z!&gi4Z!&gi+I!4Mr$!&bu&Z!&gi0Iv!sD2!&gi,IwQ!&g6'Z!&gi'Ix!s</!&gi1Iy!sC0!&gi0Iz!t:3!&gi3I{!sF0!&gi3I!}M$!w2$~O2SJ0O2SJ1O2SJ2O2SJ3O2f]Q87QIuQJ3f^!s1$vQJ2fg!s1$wQJ1fh!s1$xQJ0f_!s1$yQI~fa!s1$zQI}fc!s1${QI|fifj!#[o4KfZ!&gi2ZQ!&gi4!zH$O!&fm,Z!&gi8d!|0$6fXff!&gi1!s|11l!}&'!sz<3!sI,O2eQEjQIpfZ!&gdGe!$Qs+!&bx,EoQ!&a0,!sJ%fNO!&gd6Gq!sa&!&gd&dO1f!$-}&!&gd0!$=\&!$Ud04@!tL+!{f%LQ!&g\'d!s?'!-6k%!&gV0I!$em%!~T%ZQ1{!+U{$N!$f/&OBO=!sX0B!sf>TQ1!7^c$1K!sfJBi2d2W!/i2$di2e2W!v?%ei2f2W!%W}$fi2g2W!%+u$g!sP%!s+-e!sJ%!w<$d!s+$!$HP$!s8%g!/j6%!&j>,h3N!&j?%h!,G+&1121!,:G51i2i3EC!%+a$i!sn3j3C1!/j`$ji2k2C!,V|$k!,<x'KO1Q2PQBLQBMQ!6%q'2QQBX!&+D$29O3O1fYQB!+ae$;p+01[!,&~-\!s8$!6,[-2QQBk!+A\$J4!sh&SJ5!+}[']!se/_p+01^!,e\-_Q12!ss0>r!tZ/SJ!,I:$WSJ7!,5{%_!z,&!,5Q,!s9$3SJ8Q4?QJ!8Jb$!sF/`!sF&9!sF$9O1!t@02v!#cl%!,pg,Q>hO2!v30!,/W,a!su&:!}@0!tx&a!#8=&!,6e7!s%~!s%E!8fFF!s$cSJ;!v<$!&Y6%J;!v&$2p-0f0Q;Ig0=CLQ;In011240003!,bB'00!&n|$ESJ<Q7b!4|{$6!sZ$5:dQ;If0O2SJ!}r%[!sQ$\!x65!wS$!x4<ep+01b!,cu'!3>z'J:!2q<'!x|+!+F`2SJ>!zj&8V!/|B%4SJ?!$Y_%!+m|7Bx!-49$5~O3SJ@!+<q2JA!+J\M!3KPE!$]18BQO6SJB!sdD!3I7+!so;uO6!$\{K!$\o&;JQBR!&%q+JCQ!2@n+vQ!-JJ$!wu2!,e{-!$\y?!,2H+c!+hj$JD!s3$f1f:!x0$!,_f'2QQJ>!+UA%^!s1%!w~0ABQJAO3!wUp!w9E!&0BC>Q!4r~'!x,NBy!%hRM!wn-JC!2:`$3!wL$7Q=V!1K8&!$vr$!wv%4!{}4E!$w$$JE!-WWL=f0Q!ws-f5!wu%!tm%:O3!}V&I!#;UBf`!,nyQ!,8C$BT!uL&!,8F$[!#:}+!+o\%[!,3n%Q!#:g$!sO']!#:g+!sO&^!sO'!#3C%j!#:,%!zL$FQJ7!#3\-Q1dQJ!&U},SJG!+p1$!{^$!#3Q'!#3T=<`O3QJ@!$kdH8L!/u72!s2'!{CC!zyF!%$QU!1SP$!+IX'Q8N!-c;aC^Q8OQAu!|1J!&;\@\Q!/Yg/JH!#5eB!%KgF!-b\$vQ8]O3!0df$!,ta0!%s3S!$lF,7N!$l-+27Q=rf!-&~'f3!3[}$!zE%IO3!{%%!sG,!zN,2jf4!zC%!~5,!zR,!#72D0!$m35!-Eg$fap+01`O2!s/&f7f_f1f!/-o'!#=I%JG!#=<+g0A_CQJG!,BE:!#7<CJH!zwZ89Q8^!-inE!#7X?!0jp'RQ2>!#AC$J!1z#$!-$B,!$tE?vQ6IQ>o!%1-'!#7kQ!xT%0O2!07Y$8_!#7e'JJQ1dQJI!#4'-!3^0%JK!$%Y,2!#<Y>8Q29!xB&!x@%!#HK$!07O'2O6!#77X!-#29!#Cc3fZ!#Cb=!+vQ1BGfzQ!,=S1B^Q!,<4$B`QBcQBdQBeQ!,;90!,:W6!,:4'f!,9i$SJL!}-&!s<%0!,:z,!,:W'!,8?+JMQJL!sD,2!sD0g078;!,:WFJM!wO$!,:W%!#N%$2!#U&'2QQBs!v+'Q!'720!#@[O;H!+hhF;JQ<\!y;/!tQ%!wk%_!y{/N!#>c%!+p;$!,6~<!s+$!,3+&!,,`-B~QJ?!#Oa%\!#Oa4\!#NJ%PQ4?QJP!#Oa3]!sF&Q!sF$Q!#Oa2!#=[%!%YD'!,-1+!#OY0^!sm&R!#OY/4?QC0!#J&%!#O^,3fO1SJS!#Lv/SQ!#LD1Q!#L8>j!%[%/!tc/e!}%$!#L05R!#L0'B4!#?2+!#6AT!#FWf!#JjD!#6G@v!#;m7!#FLS!#K0+jf!,er,SJT!#K'W!3_\$!#5P$1f7!#5R$!#K$,B!#<7%<^!s1%!wF~!wFB!+vQ<!#;'G!6;eD!26x0!weG!w\,!2^j-AO2!#K$-JT!#Ji%T!sA&!w`;!-<H$!wM-!2^c,!t>$!#JX00!#JX4!,8}14?QC1!,~H$!s?%D!#c]'!$3F&!s>03!#d/+!sP'!#d1$!s:%!-N6&SJU!%8J/!sD%!,65%!+nE2f1!%&&/H!%&&IH!%&&'HO!%&&0H!+e-9!sN$!%8''!tb%!,1?%3SJ!2ru&!,}}48!y$$f!s6EBU!#j}%!%6b^!,|H$!,J7+JW!#3}C!#3r8JWO!,}+,9!#3QJSJX!v$&8VQ<\f!,bT:=SJY!%4v41`QCcO2Q!+i[H!wK&I!,|7%!3|{&B0!%3Z,JVO!5\&/!+y:$!sJ$!,{];0!3r#7!#zT+D!+je'D!#]$$ZeQJZp+056Q26f~!$Ff4QJN!$I5=E!$H/9J!1Sh84=f_!$I&BE!$I&HE!$I&+J[!$I&If_!$I#I!8Bq$J\!$I#;1!,:18J\!$I#CE!$I#/J]!$I#%EO!$I#CE!$I#>J]!wN9[!'2`FJ^O2SJ_f;Q!%+m$J!3Qc$SJ`Q!$B]-!s=$!%+m,Ja!sE7!%+m'Jb!sE7!%+m2Jc!sL7!%+m'Jd!sE7!%+m'Je!sE7!%+m0Jf!sJ7!%+m0Jg!sJ7!%+m'Jh!sB4!%+m'JiO2SJjO2SJkO2SJlO2SJmO2SJnO2SJoO2SJp!%+m1!sj&!%+m'Jq!tM7!%+m-Jr!sH7!%+m-Js!sH7!%+m'Jt!sE7!%+m'Ju!sE7!%+m,Jv!sD4!%+m'JwO2SJxO2SJyO2SJzO2SJ{!$Gf,f~QJ!3M7,SJ|!%+j7f~!%'Z,J}!+M09!sp-2f0QJ!$]e4!%+d0J|!%+d+J_!t0/~Q72!ti2!t@63f0QJ~!$'z5!s|%J!+Om$JrQJ{!ug3>O3SK0!%+^:f~!%'R$K1!+M09!si%2f0QK!$]k4!%+X3K0!%+X/J_!t+&2!u\,!%+U<K!5P05!su,J!+3T$JsQJz!uZ3WO3SK3!%+R:f~!%'F$K4!+Ls9!si%!uZ$4!uZ9!%+L-K3!%+L/J_!t+&5!uZ,!%+I<K5!uZ9!su%J!+OW$JtQJy!uZ3{O3SK6!%+F7f~!%'@$K7!+L`9!sf%!uW$7!zh7!%+@,K6!%+@+J_!s~&8!uQ,!%+=<K8!z^7!sr$J!+57$JuQJx!uN23HO3SK9!%+:7f~!%'4$K:!+L\9!sf%!uN$:!uN7!%+4,K9!%+4+J_!s~&;!uN+!%+1=K!+;/6!sr%J!5O7$JvQJw!uN22IO3SK<!%+-9f~!%&|$K=!+w-9!sh%!uP$=!zQ7!%+$/K<!%+$-J_!t&&>!uT+!%'}=K>!zO7!st&Jve!zE3@O3SK?!%'z7f~!%&t$K@!+vh9!sf%!uK$!5T96!%'t-K?!%'t+J_!s~&A!zE,!%'q<K!5T-6!sr%Jw!%'q0J`!x,%aQJp!u^3TO3SKB!%'n7f~!%&h$KCff!u^<!%'h$KC!$=j6!%'h,KB!%'h+J_!s~&D!u^,!%'e<KD!$=Y6!sr$Ja!s&%87QJbQJo!uR3zO3SKE!%'b7f~!%&\$KFfg!uR<!%'\$K!+;86!%'\-KE!%'\+J_!s~&G!uR,!%'Y<K!+;#6!sr%Jb!s&%87QJcQJn!uR3\O3SKH!%'V>f~!%&B$KIfh!uY<!%'P$KI!#3\6!%'P4KH!%'P3J_!t4&J!ug,!%'M<KJ!#3j6!sy/Jc!s&%87QJdQJm!un27SO3SKK!%'J7f~!%&D$KL!+-E9!sf%!ug$!+:D6!%'D-KK!%'D+J_!s~&M!uY+!%'A=K!+:A6!sr%Jd!s&%87QJeQJl!xB3?O3SKN!%'>7f~!%&8$KOfj!x;<!%'8$K!5Y&6!%'8-KN!%'8+J_!s~&P!x,,!%'5<K!5Xw6!sr%Je!s&%87QJfQJk!#8u2LO3SKQ!%'2<f~!%%z$KR!+vS9!sk%!uW$!%KB6!%'+3KQ!%'+1J_!t0&S!#8~+!%'%<K!%K?6!sw-Jf!s&%87QJgQJj!x:3YO3SKT!%&~<f~!%%n$KU!+v^9!sk%!uf$!%KA5!#Mf+!uf+T!s:/!xI&!t0$V!xI,!%&u<K!%KB5!sw/Jg!s&%87QJhQJi!uf3nO3SKW!%&r7f~!%%l$KX!+v]9!sf%!ua$!%K<5!%&l/KW!%&l+J_!s~&Y!uW,!%&i<K!$hg6!sr%Jh!s&%!uI2]O3SKZ!%&f7f~!%%`$K[!+v69!sf%!uI$!%Jz6!%&`-KZ!%&`+J_!s~&\!uI,!%&]<K!%Jw6!sr%Ji!s&$!$Mj2!%&]$J_Q!+hk4EO!+hk3C9Q!$yC0!:6x$!sI6!$yC6!sA&!$yC+!sd<!$yC+!sI<!$yC+!sI<!$yC8!,s~$2SK]!s\9!$yC2!,up$K!5#T-!sQ'!$yC/FO1O1SK_!$yCE!#Tq$33O3SK`!#`[,3SK!#Zt636O3SK!#^]-3SK!#ZX638O3SKd!v|&!sO&!#ZC63:O3SKf!w&&!sO&!#Y|63<O3SKh!#aT,3SKi!sO7>O3SKj!w66!8xH%SKkO3SKl!sb7@O3SKm!w<0!#a;$KnO3SKo!sW4BO3SKp!wB,E!wB%qO3SKrO2SKsO2SKtO2SKuO2SKvO2SKw!#Xb4AO3SK!/'z+!$yG'!yi$!x#&!$yG-!/=G$!t\&!~;2!$yG&f~!$yD@E!#7J/x!s<1!~P&AO2SKy!~P,!$yA<K!%<S41!sy1K!#G6$KcQK!#Ni3HO3SKz!uv/!yz%!uv-SK{!~t4K{!#j9/!v4%!#=H$HO2SK|!,?@9!tA%2f0QK!%;k6!{F-!v>+z!s<1!#=L%!t4$}!#=L+!$yt<K!%;v6!sy0K!#E2$KeQKv!y63fO3SK~!v>09!v>3L0!v>'!}+'QL0!$yx/!v>-1fO2SL1!,@#9!tA%2f0QL!#\a5!~5/!v>+~!s<1!yV&!t4$!#\i,!$yo<L!6,s6!sy0K!#CJ$KgQKu!v>23`O3SL!4:w4!v>1!+BK'!#3s&QL4!$yl/!v>-3`O2SL5!,@d9!tA%!v>$5!v>7;!v>4L3!s<1!#XR%!t4$6!#XR+!$yc<L6!v>7!sy/K!#A:$KiQKt!yV3XO3SL7!v>/!#:Q,!#3f0!#6_'!#3f:X!#3f,!$y]>!uv17!s<1!y6&XO2SL!#]r,!$yZ<L!#]r6!sy0Ki!uv%lQKs!uv3SO3SL9!uv/K]!y/,!#Y@&KkQL!1UU&Kk!|9+SO2SL;f{!|9<!#Nx$L!,Sp6Kk!uz-9!s5&!us&!s~$<!us,!$yN<L!,Sc6!sr%Kl!ul%oQKr!{|3qO3SL=!ul0^!ul,!#`}&KnQL!6-f&Kn!{g+qO2SL?!+q~9!t+%!ul$?!ul7n!ul-=!s5&!{Y&!s~$@!{Y,!$yB<L@!ul7!sr$Ko!#G:3|O3SLA!uc0!1y9'SL!%Y'&KqQL!66{%QKq!xQ+|O2SLC!+qB9!t+%!uc$!#\;6Kq!uc-A!s5&!xQ&!s~$!#\;,!$y6<L!#\;6!sr%Kr!$y6;EO!$y61K`!$y6/EO2SL!|-$!sI-bQ37Q!s<4dQ39!s<5fQ3;!s<5hQ3=!s<5!#BS2!sH%!$y61!#B=,!sF'!#FN&!#B#&!s>%!$y68LE!#BY$O3!xo32}O3SL!1]7$8!$y3-!#8R/G!s\'J!#8R'G!$y3/!#8R,2}O2SLHfd!#?&;!$y,$L!,Se40!st-!y3,F!s<1!#?&%!t4$I!#?&+!$y&<L!+p{6!t76!#Ev'!$y&,!sG%f=Q!$y&';!$y&4;!$y&+L!%Ak$!$t6&;!$y&0LK!sD2!$y&,LLQ!$xO';!$y&'LM!s</!$y&1LN!sC0!$y&0LO!t:3!$y&3LP!sF0!$y&3LQO2SLRO2SLSO2SLTO2SLUO2SLVO2SLWO2f>Q87QLJQLWf?!s1$KQLVfH!s1$LQLU!+aL$LMQLT!,l}$LNQLS!+e]$LOQLR!+bL$LPQLQfJfK!#R<4Kf;!$y&2;!$y&5!{z%!$x-,;!$y&8E!{|$6f9fG!$y&1;!$y&2L!szB3!sI,!$y&%LEf;O2e!$:w+E!$:w9!9F_'JU!$:h-!/Cw'!$:e$JV!s[$L!$:M$Cb!$wq%!$9C1!9=M&SLXQJXQ!$5v'L!$5p%!+aM$x!$5N'JO!53K0!$5N/LX!$5N%LQ1x!$5G90!$5G?!$yr,E!$yr2i2l3E!+[[%l!s+$!$vO,m3HNZ!s5$mi2n3N!$vP%n!$wLDo2EC!s2$oi2p4Hcn!7ey$pi2q5Hcnt'!s5$qi2r2M!$wt$r!s+$Di2s3HA!u4%si2t2W!7f|$ti2u2W!7fv$ui2v5Hnex!s{%vi2w4ZRg!$z-$wi2x4HslD!s4$xi2y4ZRg!t2%yi2z4Hsl!+e>$zi2{3ZR!$z_${i2|3ZR!$y5$|i2}4Htb!v/%}i2~5Hlen!sC%~i305HworkpB2130i314H!tZ&31i325Hbase!s5$!$OC$!u+%!vv+!s40!$|{'Q70f\!#RR$T!$}AJ!sDIQ70fR!#co$@!t$,i333HSRpB2133i344HS1!sC$3!zD%W!'#24>2Q26fN!$;[57zQ=o!}]+p!46Z%37!s0&O3!$7M9=!2QR7!+=x9=c!$9DB4!+D~0L!52{%4!+D~D4!+D~?LY!$9D7!$<n,4!+HP+!$9X82p+04Rp+04Q!2=l$PO3e!wv0H!wt,K!#c_$;!xv/Q70fJ!4P_$LZf1O6OBO=OB!s=%1XO2fFO6!s6'2HO2fC!s6$!sS,!s1+i352L8!xZ$5i362L!~j$36i373LA7!s3$7i383LT!|F$38i393LA!{4$39i3:3LT3!s3$:i3;3LT!yI$3;i3<3LS!sM%<i3=3LS!sM%=i3>3LS!sM%>i3?3LS5!s3$?i3@3LS!u{$3@i3A3LG!s3%Ai3B3LT!s3%Bi3C3LA!~A$3Ci3D3LA!t%%Di3E3LA!t%%Ei3F3LA!t%%Fi3G3LT!{;%Gi3H3LT!sg%Hi3I3LA!s@%Ii3J3LT!sZ%Ji3K3LS!sM%Ki3L3LS!uz%Li3M3LT!uS%Mi3N3LS!vI%Ni3O2R!sL%O!4r'7;tp!0[D&2!xl%1!&Pe%3N!s+$M!s+$L!s+$K!s+$J!s+$I!s+$H!s+$GO4!s-$F!s+$E!s+$D!s+$C!s+$B!s+$A!s+$@!sR&?!s+$>!s+$=!s+$<!s+$;!s+$:!s+$9!s+$8!s+$7i3P2HP!s2$P!#:,%si3Q3HST!uV$Qi3R3MX!#3=$Ri3S3ESY!s3$Si3T3H!%0i$3!sS$2a!s+$Li3U2HL!s>$Ui3V2!1tu$3Vi3W3I1!x#%Wi3X2I!s}%X!s+$!wc%Xi3Y2EI!s2$Y!te$6!s+$5i3Z2HS!s2$Zi3[2H!u{%[i3\2R1!s2$\OCO=Q!6@k$OBQ!6,N$OBi3]3LS!{e%]!s+$!x5%!s8%!{q%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!~>$3!uA%J!s+$K!s+$!v8%M!s+$Ni3^1!u|%^i3_2P!sC%_p!wO$!s2$Qi3`3HWr!s3$`i3a4Ff!7{G$3!w6$3ai3b3Fwm!s3$bi3c5Fcont!v1$ci3d5Flook!s5$!2#Q%n21!/+a&!$hk0!yu%a!$i9'!sL?b!srCi3e2Fw!sR$e!sxCi3f4Fmin!sT$f!sTEg5Fused!sU$g!sUEh5F!#>|$013h!sUEi5Fhuff!sU$i!sUEj5Fcurr!sU$j!sUEk5Fdrop!sU$k!sUEl4Fle!v7%l!sTEm4Fsym!sT$m!sT?2!sT$n2X!#4>$ni3o3XB2!s3$o!$o%1!t56p3XB!}'%p!sSEq3XA!t$%q!sSEr3XA!t$%r!udEs3XS!t$%s!zLEt3XS!t$%t!sS?212D!#7{4!:g''!:iD%!$kR$p!%Yn$p!/Az$ei3u2T!#7{$ui3v2C!s2%vi3w3HT!y7%wi3x3HC!s3%xi3y3NX!td%yi3z3NX!t~$3zi3{5DROPR!s5${i3|4LOW!s4%|i3}2W!#9-$}!#8H%!u}%!#H~$!8A#$!78b$v!s>$!u{%~!s+$u!s+$t!s^&!#:-~!#:-U!s+$PO4i3~5Hret!uM%~i404Hre!}x$40i415Hpro!{N$41i425Hspal!s5$2i434Hs!70I$43i445Hz!sR'4i453Hs!}3$45i466Hpcei!s`%6i473Hp!vJ$47i484H!s{'8i493Hpb!s3$9i4:5Hro!sz&:i4;3Hn!w5$4;i4<6Hbits!tN%<i4=5!s6$!s5$=i4>4Hty!vV$4>i4?4Hty!v^$4?i4@7Hlens15!s7$@i4A7Hcode!ss&Ai4B6!s7%!s6$Bi4C5Hof!sE&Ci4D4Hof!sC%Di4E3Hwf!s3$Ei4F3Hc!s3%Fi4G3Hl!s3%GfHfGfFfEfDfCfBfAf@f?f>f=!;az$f9f8!;kR$f4f3f!/1j$Ii4H4C_lfi4I4C_cfi4J4C_wfi4K5C_ofsi4L6!s/$2i4M7C_!u&$i4N8!s1&2i4O8C_!uc%i4P5C_tyCi4Q!s/$Di4R6C_bitsi4S7!s0%2i4T4C_nxi4U6C_roomi4V4C_pbi4W5C_pali4X4C_p0i4Y7C_!xH$i4Z4C_spi4[6C_zromi4\5C_sp2i4]6C_s!s^$^6C_p!sC$_5C_reti4`6!s/$2n>0!s#0!#39&I114H14I14J14K14L14M14N14O14P14Q14R14S14T14U14V14W14X14Y14Z14[14\14]14^14_14`i4a2C'pB214ai4b2K!|\$4bi4c2KS!s2$cpB012}!s+$pi4d3TO!}a$4di4e2HU!s2$ei4f2H!~,$4!#:_$]!s+$Z!s+$[i4g2Hh!sD$gi4h1T!s1$hi4i2M!zR%i!t-$;i4j1!{a%ji4k2R!{`%ki4l2s!}<%lo").
Qed.
End S7IT3.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac open_pregs6 H := unfold pregs6 in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in
  let e := fresh "LA1" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in dand H as (a & b & c & e & g & h & i).
Ltac close_pregs6 := unfold pregs6; split_conj; zreg.
Ltac open_cregs H :=
  unfold cregsN in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in let c := fresh "LA2" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  dand H as (hp & a & b & c & d & e & f & g & h & i); open_pregs6 hp.
Ltac open_sregs H :=
  unfold sregs in H;
  let a := fresh "LT6" in let b := fresh "LT1" in let c := fresh "LA6" in let d := fresh "LT5" in
  let e := fresh "LS1" in let f := fresh "LS0" in let g := fresh "LT2" in let h := fresh "LS7" in
  dand H as (a & b & c & d & e & f & g & h).
Ltac open_cmem H :=
  unfold cmem in H;
  let a := fresh "Wf" in let b := fresh "Wp" in let c := fresh "Hlens" in let d := fresh "Hwork" in
  let e := fresh "Hnext" in let f := fresh "HslD" in let g := fresh "HslL" in let h := fresh "Hext" in let i := fresh "Hbase" in
  dand H as (a & b & c & d & e & f & g & h & i).
Ltac open_smem H :=
  unfold smem in H; let a := fresh "Hcnt" in let b := fresh "Htbl" in dand H as (a & b).
Ltac open_spure H :=
  unfold spure in H;
  let a := fresh "WK" in let b := fresh "LOWR" in let b2 := fresh "DROPR" in let c := fresh "NX0" in let d := fresh "NX1" in
  let e := fresh "HCr" in let f := fresh "HTr" in let g := fresh "CL" in let h := fresh "TL" in
  dand H as (a & b & b2 & c & d & e & f & g & h).
Ltac open_cregsB H :=
  unfold cregsB in H;
  let hp := fresh "HP" in let a := fresh "LA7" in let b := fresh "LT0" in
  let d := fresh "LT3" in let e := fresh "LT4" in let f := fresh "LS2" in let g := fresh "LS3" in
  let h := fresh "LS4" in let i := fresh "LS5" in
  dand H as (hp & a & b & d & e & f & g & h & i); open_pregs6 hp.
Ltac close_cregsB := unfold cregsB; split_conj; try close_pregs6; zreg.
Ltac close_cregs := unfold cregsN; split_conj; try close_pregs6; zreg.
Ltac close_sregs := unfold sregs; split_conj; zreg.
Ltac close_cmem := unfold cmem; split_conj; assumption.
Ltac close_smem := unfold smem; split_conj; assumption.
Ltac close_sregs1 EL := unfold sregs; cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low tr_st1]; rewrite ?EL; split_conj; zreg.
Ltac kauto := first
  [ assumption
  | lazymatch goal with
    | |- cregsN _ _ _ _ _ _ _ _ _ _ _ _ => close_cregs
    | |- cregsB _ _ _ _ _ _ _ _ _ _ _ _ => close_cregsB
    | |- sregs _ (tr_st1 _ _) _ _ => fail
    | |- sregs _ _ _ _ => close_sregs
    | |- pregs6 _ _ _ _ _ _ _ _ => close_pregs6
    | |- pregs _ _ _ _ _ _ _ _ _ _ => close_pregs
    | |- zget_l _ _ _ = _ => zreg
    | |- zget _ _ = _ => zreg
    | |- m_halted _ = _ => assumption
    end ].
Ltac trip_facts TOK :=
  pose proof (trip_ok_facts _ 288 320 1444 _ TOK) as (Fsym & Flen & Fdrop & Fcurr & Fhuff & Fnext & Fused & Fmin & Fw & Fwm & Ffit & Flook & Fcont);
  cbn [x_ty x_max x_lens x_lens_ofs x_table x_root x_mask itm_ctx] in Fsym, Flen, Fdrop, Fcurr, Fhuff, Fnext, Fused, Fmin, Fw, Fwm, Ffit, Flook, Fcont;
  rewrite <- ?NE_ext_len in Fwm; rewrite ?Z.shiftl_1_l in Ffit; box Fwm; box Flook; box Fcont.

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.

Module PIc_mod.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
Definition PIc (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (st : ItSt) : Prop :=
  ty = CODES -> exists j, 0 <= j < N (lensA lf) lens_ofs codes /\
    IS ty (lensA lf) lens_ofs codes (rootA lf lens_ofs codes bits) nx j st.

Section PI.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z).
Hypothesis Hc : 0 <= codes <= 288.
Hypothesis Hl : forall s, 0 <= s < codes -> 0 <= arr_get (lensA lf) (lens_ofs + s) <= 15.
Hypothesis HtyC' : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get (lensA lf) (lens_ofs + s) <= 7.
Hypothesis Hb : 1 <= bits <= 15.
Hypothesis Hmx : 1 <= mxA lf lens_ofs codes.
Hypothesis Hrj : itm_reject ty (mxA lf lens_ofs codes) (it_left_check (cntA lf lens_ofs codes)) = false.

Lemma Hmx' : max (lensA lf) lens_ofs codes <> 0.
Proof. intro H. change (mxA lf lens_ofs codes = 0) in H. lia. Qed.

Lemma pic_complete : ty = CODES -> kraft (lensA lf) lens_ofs codes 15 = 2 ^ 15.
Proof.
  intros Ety. pose proof (left_eq (lensA lf) lens_ofs codes Hc Hl) as LE.
  change (it_left_check (cntA lf lens_ofs codes)) with (it_left_check (count (lensA lf) lens_ofs codes)) in Hrj.
  rewrite LE in Hrj. unfold itm_reject in Hrj.
  destruct (Z.ltb_spec (2 ^ 15) (kraft (lensA lf) lens_ofs codes 15)); [discriminate|].
  rewrite Ety in Hrj. cbn [codetype_eqb orb andb] in Hrj.
  destruct (Z.ltb_spec 0 (2 ^ 15 - kraft (lensA lf) lens_ofs codes 15)); [discriminate | lia].
Qed.

Lemma pic_init : it_not_enough ty (itm_used (rootA lf lens_ofs codes bits)) = false ->
  PIc ty lf lens_ofs codes nx bits
    (itm_st0 (mnA lf lens_ofs codes) nx (rootA lf lens_ofs codes bits) (cntA lf lens_ofs codes) (tblA cf) (work1A lf lens_ofs codes wf)).
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "##?zp%1p'2g00;mS10g00;MS11g012gS12p,2tyg0Aa>g08:np,2lfp,8lens_ofsp,5codesp,4bitsO4S13O1S14O2g06mfS15O3Q10g05J6!sr&5L2O3g0Ac7g09>QS16!s|$O1!s~82Hcp,2HlO5g03G9S17g02?hS18g00?=S19g0AdlQ!sl?O3S1:O2Q18Q1:!s;+2O2g0Af[!te$!sf@!uT&p,5HtyC'f1O7Q18!sD'g006bS1;g00FVS1<Q1<g00F1S1=Q1=g007@S1>O1O1O1S1?!s/$2g0AhPQ!uqIp,3HmxO6!u6$;Q1>O1Q1:!sj$jAg002]S1@Q1@Q17!s%$8Q19f0O2g03GTS1Af0!sU$!sW%[S1B!uhEQ13p,2nxf0g0AlLg07E>!xj;O!sQ%Q13g07==!sM=g0AnDS1Cp,2cfO1g09LB!yg=2wfO4O6S1DO8O2i201jpB0120Q19g077D!ub+Q19O2S1EQ1A!s4$!ub$Q!u]O!s]$DO8Q1@g02C\S1Fg02OmS1GO1g01SiS1HQ!s3%2PYQ1@f1O2S1Ig02Q7S1JQ1@!sB$QUS1Kg02R9S1L!s;'RdS1Mg02SCS1NQ1Ng02ScS1Og02TCS1PQ!sQ&Q1MQ!sG$Q!sB%gS1Q!t`%URS1R!xP$!xm%O2g02V5S1Sg02V\!s@$>O2S1TO4g02W?S1UO7g01[ES1VQ1NO1g03EnS1W!t;7Q!tR9Q!tM$Q!tH&!w&$XQ1SQ1XO4Q1UO7!s^BXg03FRQ1T!sU&O7O8g02XB!s[,OO2S1Yg02Xdf0f2g01EDQ11g02YVS1ZO2Q10!s6%Z6f0f!xF$ZO3dg02Zb!te%f1O3O4S1[i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yk$4!sr$!|m+f0O2!yu$!yj&f1O2O2pB1000pB1124!|b$f1O2i257__arith!s~$5g0B05!#3UH!~?,2Hbg0B1kS1\O8!uj$@Q14g02[_!tb$=!xe%1Q13O2S1]O3g077_!sM%!s+$0Q11Q!#7V%!u5%5O3i261z!uW$6f5Q1]f0O6!sQ1Q1]!sR&g0B3e!|AG!}v'!|H$!uB&g0B5XS1^!}m%1!uQ42[A!z}'=!s%1!#5f$!s$&S1!uI%!#6Z'f0O2!u6%p-!v3%F!}=$Q!}E&Q1IQ!}4&Q1K!zK9!{Y8g03LE!s?7f3O6!{>BT!{k$!{|%_O2!{D&S1`O7Q!||&Q1`O8Q1YQ1[!zM%!zA%!z8%!z0%i274__p!z>%7!uU'7f1Q18f0!t$%2Q18f1!s2$!z;/!s+$7f0!#5U$!#:o+!#91/O3!zN'6cU!t&$!wd'O2g0B7J!s4'6Q1\f0O>i283Hne!s\$8i292HU!s2$9O4O4i2:2N!u<%:i2;3C19!s3$;i2<2NR!s2$<i2=3Ety!uH$=g0B9@!yf$!#82=!yW+Q1DO7e!s`$8o").
Qed.

Lemma pic_step : forall st st', PIc ty lf lens_ofs codes nx bits st ->
  it_step (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)) st = ItCont st' ->
  PIc ty lf lens_ofs codes nx bits st'.
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  intros st st' HP Hs Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty (lensA lf) lens_ofs codes bits HtyC' Ety) as C19.
  change (it_step (itm_ctx ty (lensA lf) lens_ofs nx (itm_root bits (max (lensA lf) lens_ofs codes) (min (lensA lf) lens_ofs codes)) (max (lensA lf) lens_ofs codes)) st = ItCont st') in Hs.
  rewrite (ctx_eq ty (lensA lf) lens_ofs codes nx bits Hc Hl Hb Hmx') in Hs.
  pose proof (trip ty (lensA lf) lens_ofs codes Hc Hl Hmx (pic_complete Ety) (rootA lf lens_ofs codes bits)
                (Hroot (lensA lf) lens_ofs codes bits Hc Hl Hb Hmx') nx (fun _ => C19) j st Hj HIS) as TP.
  unfold trip_post in TP. match type of TP with context [it_step ?c st] => assert (Hs2 : it_step c st = ItCont st') by exact Hs; rewrite Hs2 in TP end. destruct TP as (HjN & _ & HIS' & _).
  exists (j + 1). split; [lia | exact HIS'].
Qed.

Lemma pic_w : forall st, PIc ty lf lens_ofs codes nx bits st -> ty = CODES ->
  arr_get (t_work st) (t_sym st) < 20.
Proof using Hc Hl HtyC' Hb Hmx Hrj.
  intros st HP Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty (lensA lf) lens_ofs codes bits HtyC' Ety) as C19.
  destruct HIS as (Hsym & _ & _ & _ & _ & Hw & _).
  rewrite Hsym, (Hw j Hj). pose proof (LWr (lensA lf) lens_ofs codes Hc j Hj). lia.
Qed.
End PI.
End FXG.
End PIc_mod.
