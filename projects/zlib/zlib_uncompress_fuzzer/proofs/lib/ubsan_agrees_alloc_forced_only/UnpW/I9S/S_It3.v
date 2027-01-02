(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.I9S Require Base.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require ZTac ZArr ZArr4 IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require ModelRel ItCovIface ItCovMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require ZStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S_It3 () := KReplay.lz_vm "#/eNI4ELinuxProcessSemantics5Riscv7Prelude4tree00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list!sF?prod!t+?8positive00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only2IK4ZMem3mem!v+;?!s<25State5Model!tb{TSet!s'$!vV25Logic2eq!vp>6option00I45stdpp9bitvector;definitions2bv00K!xC=N02K!w[F!sKH3C!vzP8m_haltedK!uZC2!wEx5ZStep6zget_l!t0yIDefs3kSP!t,~3kRA!t,~3kG!u4~s3kT!t,~s3kS0!t,~3kS1!t,~3kA!u4~s3kA!u4~s3kA2!t,~3kA3!t,~3kA4!t,~3kA5!zW~3kS!wB~s3kS!wB~s3kS!wB~s3kS!wB~s3kS6!t,~3kS7!t,~3kS8!t,~3kS9!t,~4kS10!t-~4kS11C56Stdlib6ZArith6BinInt1Z2le!#BI=Z!#A|H!#79x4ZMem6mem_wr!#C,J3Run<run_segmentsC:!ths4UnpW3I9S:i9s_code_06R_segsC8!t;s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!zB<3subK!#Ne@!{#=3add!{$@!#8DyZCall5mpost!tM@!|&~7mem_u6!#9nx4ZArr!t0$arr!t0yTSet8realizes!wlzStep4zcfg!t-~4zupd!y|~<!y|$_stableI4!{o&9micromega:ZM!s1';!|+%!tN$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Y|<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F3!v|<8B!uJ&C!yM@CZ!sT$Checker_soun!#X12!#[#+1!ws=bool!#ZZ-!sF81!tZA=!tZ0C!zc<4findC!ts78eq_ind_r!#9'<pow!vuE7!#3:}8two64_eq!}Z@1!#3\}:wb!#3Y%2!t4~:!#4j$refl!t4~6framed!#82~zget!t-~9zget_!#9?}!z3$zu_opimmK!#eWC1!~]84True01C!se@4BvWfK!#l0?5Instr5aluop01!#Hr~!#Hr'28RF_95788!t=~!t=0E!t=~!t=6D!t=%!#GoA!#9d=prod!#F,~5zu_sd!x[~!x[592!x[~!x[5!t=~!t=2D!t=&!wsyTac?zadd_ass!sE$ld!y,}Bstore_ok_of_!#UD$!zb<3na!{%?!sE$!#AfE4!#?<5;ZifyClasses;rew_iff_rev!#?&;6of_nat!sqB5mkrel!#@58!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!w$@0!#V#t7CatExec6wbyt!#Os~p3w64!#\<J6BvBase=Z_to_le_!tj$!#K1E5!#J;H5!#|273and00!#`?=!#?myIXfer4zrngC!xl;6length!~j}<!~^%_frame!w/F6!sJF3!$$88or!$'=~>!#Z9%_store!#;;~!#;;56!#;;~!#;;46!#;;~!#;;46!w|}=!w|'!z>$!|u~<zdisj_of_rng!t6~7zsep_sb!~0<3or!#en=leb!zx~!zx4800!zx~!zx4!t=~!t=3D!t=~!t=6!vk%4!vk~!vk64!vk~!vk64!vk~!vk6!#PD~!#PD3!t=~!t=3D!t=~!t=6!vk$1!#NT~!#NT3!t=~!t=3D!t=~!t=6!vk%!#>+~!#>+3!t=~!t=3D!t=~!t=6!vk$2!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w42!#9w~!#9w43!#9w~!#9w43!#9w~!#9w43!#9w~!#9w43!#9w~!#9w43!#9w~!#9w43!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w44!#9w~!#9w45!#9w~!#9w45!#9w~!#9w45!#9w~!#9w45!#9w~!#9w45!#9w~!#9w456!#os}7alookupC;!uH|5S_It3!s+$1?!$D=%2_zero16!#bu;7nat_!$=m45Peano2le!#p-=6to_nat!uH~!uH/5preg!#t]x6ISpecs3cty!#gHy!$WC$T!vj=3mu!$m<~3kA!$[|~3kA7!}au5zspec6zmodel6ZIface7arr_ge!z3~!z3/04cntK!$#979False_ind!#}}A7!$$p%!xi>ax!sC34Znat5Nat2Z6inj_le!$#W>@!$%V$_!}F%_eq!t:<8max_spec!#wt5!$Kb:2!#|QC5Psatz!#xq7!sO8!sxL4!$,7=3Pol!$,X7!u>;1!$CF?3!$#/H1!#{%75!x{$00I!zT~!zT-3itc0!$bg~6N_LENS!t0~7N_CODES!u;~6N_WORKI!#4F~el<Inflate!%#[$codetype00K!tE~!tE=1!tE~!tE>3!#8K~del@InftreesCoverage7it_room!yU~9o_lenbits!t3~:o_dist!t4$!#BE;modulo!tT~:STATE_SIZE!vo~9DEXT_ADDR!uA~:ROM_LO_ALL!vo<4lan!$NzyIConj9elim_treeK!t3}5ctree02!t1~!t1&1!#BJ~!#BJ,7cntK_l!$2'x4ZArr;zu_lhu_arr'!#S>~!#S>38!#^]~!#^]48!#^]~!#^]484!$I>D!%%Ix4ZTac9zadd_0_!xB~!xB8!#`4~!#`44!$WD~!$WD4888!#XZ};zu_shiftimm!$\lM3!xN~!xN5!$W7~!$W748!$W7~!$W748!$W7zITac=zsetreg_lemma!#@f<!xq$l!sF<?!sF%_mul_pow!%H5~5zu_op!yu~!yu6!#dy~!#dy4!$Iq~!$Iq48!$Iq{Arr:zu_lh!#=[~!#=[79!$Fq~!$Fq49!$Fq~!$Fq49!$Fq~!$Fq49!$Fq~!$Fq49!$Fq~!$Fq490!%1_z!$kb&h!ws~!ws6!#@y~!#@y39!$Gy~!$Gy4908!#a{M3!#f$=8inj_succ!sJ>9is_nonneg!#LU}!#rZ%_!$zAz!t4$5zf!t-~rr=!u<'!$b@:!#gX75!sOK7!}X~zdisj!t-}!$c8$16!$c8&!t7|!%?\$16!#DY|!#zE&!s&$set!~Wu!#sK;len!#X#~!#X#,8!#X#%n!uT~!uT3!vj~!vj13arr!vf~!vf/9!vf$step!#Jr<eq_dec!#q[16Specif7sum!%:U$!#wx73not!#WL|;zu_branch_b!%;|A2!#RrF;!ss&cond0!$1|~!$1|39!$[[~!$[[49!$[[~!$[[4912!$/R;4neg!$kJ=eqb!#}<'4Bool!s'$>negb_f!#~l$!#~E=6eqb_eq!#RD}=mod_small_u64K!$zp;1!|,86!%BI$!uX6=!uX$tru!uWA7eqb_n!%A=7!$xW2!%BmzCall;!%@5$trans!#4g~!#4g,3mxA!$-/~!$-/1!%vo~3kT!%qL~3kT!%jz~3kT!%m0~3kT2!yi~!yi1nAC<!t9~!t9+14S7IT8cA_range!#9`~!#9`162!$fc~!$fc3!t=~!t=4D!t=~!t=6!vk%4!vk~!vk64!vk~!vk64!#<$}:!%Md&!$`?~!$`?362!$gq~!$gq3!t=~!t=4!wy%8!%Pl@8bv_swrap!#?v;sym!#I$|=!tJ$32!#Ai$!xf~!xf5!$il~!$il3!t=~!t=4D!t=~!t=6!vk%6!vk~!vk66!vk~!vk6!$il~!$il262!$il~!$il3!t=~!t=4D!t=~!t=6!vk%!#=$~!#=$4!$il~!$il3!t=$!#G2~!#G2+6mn_all!#`\~!#`\-mn_found!#HM~!#HM25Kleft!t@~!t@4:mxmn_fact!#S+~!#S+-5rootA!%Ey=t!%Ey~!%Ey262!#zA~!#zA3!t=~!t=4D!t=~!t=6!vk%!#FH~!#FH4!#y9~!#y93!t=~!t=4!vk$!#eW~!#eW3!t=~!t=4D!t=~!t=6!vk%!#DM~!#DM4!%B4~!%B43!t=$!#9'~!#9'3in_loop_!$W5<8ltb_sp!#q[3!#k,+8BoolSpec00!#opS5!#CG~!#CG4!#5+~!#5+4!%&H~!%&H3!t=$!#nk;ltb_lt!xS=eq!xSB7reflect!$xn>ltb_!#bP~!#bP5!%'u~!%'u3!t=~!t=4D!t=~!t=6F_961!$Ez~!$Ez3!t=~!t=4D!t=~!t=6!#Ax$!#T$~!#T$4!$Dm~!$Dm36200!$pv~del8!$lq&4ItSt00!#LC~!#LC%7IT36cregsN!t<~!t</5sregs!t;~!t;/4cmem!uO~!uO1pur!#8Xu!y995t_sym!#}H~!#}H-tr_w!uP~!uP08it_matc!$Iv~!uS%2NE!#V6~!#V6-tr!$Ysw!v`0;ItableModel7itm_ctx!uV~!uV0lens!$+n~!$+n-6tr_val!#5t~!#5t-pregs6!zK~!zK%4EXAn!t4~!t4&BSAn!$,5~kT6!#5Y~!#5Y1!$EG~!$EG$!t<+6t_drop!vZ~3kT5!uD~!uD3us!&2$v!t=<huff!t=~!t=3next!t=~!t=3curr!}s~!}s&lowS!|l~!|l4ow!#7y~!#7y-work1A!v`~!v`%3isD!t3~!t3+L!t3~!t3&EXA!#Bp~!#Bp2extra!uL~!uL&BS!uL~!uL17it_base!#3+~!#3+1work!#97}4ZSEP!v]~!v]1t_count!#4>~!#4>1tb!#C{~!#C{-;xaddr!#yQ~!#yQ/!tA$work1!$EW%!tA~!tA-:base!t@~!t@59ext!t?%!%HS~!%HS<!#b:~!#b:39!$Ed~!$Ed49!$Ed~!$Ed4924!%4FM7!w?~!w?6!#oZ~!#oZ39!$E&~!$E&4928!%36A!$h{~!$h{/zext32_x!|e~!|e6!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh49!$Dh~!$Dh494!$$yT!wE~!wE7!#<^~!#<^4!$EB~!$EB49!&00~!&00369!$+f~!$+f49!$+f~!$+f494!%Nz~6zu_ja!$YE~!$YE39!$+C~!$+C49!$+C~!$+C495!$zO<3fs!%+5~!%+5,5wrap8!t:~!#RN/4x_ty!ul=snd!$9u=e!$4H$!z@~!z@6!#?0~!#?04!&4g~!&4g3!t=~3!#G{'7EXAn_ne!t7~!t7&BS!t7%!#5Y|7zu_op32!#P1M!#Fv~!#Fv47!#6-~!#6-47!#6-~!#6-47!vk~!vk7!~Y~!~Y67!~Y~!~Y67!#FD~!#FD48!#Jc~!#Jc48!#Jc~!#Jc48!$hM~!$hM39!%s\~!%s\3!t=~!t=4D!t=~!t=6!vk%!#J1~!#J14!%r,~!%r,3!t=$!#;VxArr4>zu_lbu!&JM$lo!w}~!w}5!%q\~!%q\3!t=~!t=4D!t=~!t=6!vk%!#;1~!#;14!$OV~!$OV4!t=~!#ES'9wrap8_mo!'>E~!'>E2696!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#<D~!#<D46!#Y#~!#Z;,4p!%_K~!%_K05tr_h!%X3=opp!tX~!tX4d!w$~!w$-5loopZ!#yQ~!#yQ-fill_body!t?~!t?/7tr_her!#Ys~!#Ys$9pow2_le15!t9~!t9%8mul_S_!$1T~!$1T'_It0<!%D;~!zS96!tA%!#I0}9arr4_hol!$q[~!$q[270!%U,~!%U,3!t=~!t=4D!t=~!t=6!vk%4!vk~!vk64!vk~!vk64!vk~!vk68!vk~!vk68!vk~!vk6!%4U~!%4U270!$4:~!$4:3!t=~!t=4D!t=&!$9@~!$9@5!{q~!{q6!$5S~!$5S3!t=~!t=4!x+%!'h&}5zu_s!%F&~!%F&270!$6[~!$6[3!t=~!t=4D!t=&!ws|!'lw$8!&5b~!+WD+u!#7#~!#7#4!$8B~!$8B3!t=~!t=4!y+%!&GK}<!y+&!'r|~Xfer9!'ql%_r!y/~!y/6!#@u~!#@u4!$:^~!$:^3!t=$!$],~!$],,entry_writ!$dX~!$ZR39!ue$pack!#ZF;9!&1b'!yo~!yo5!$<X~!$<X3!t=~!t=4D!t=~!t=6!vk%!#B`~!#B`4!$9'~!$9'3!t=$!#_U~!#_U2la!$AAv!t?29!#]'$sub!~m~!#[h,;!&KO%_s!'?x~!'?x/!vl%mo!%<|~!uY$!%6p-:it_trip_ok!#da~!#da1tbl!'$J~!'$J-=!uT&!$pd%!vx~!$s=1min!x6~!x67ext!&SB~!&SB14tr_c!vn~!vn1x_max!t<~!t<0:x_lens_of!yG~!yG16!tA%!%Ni~!%Ni-6ItStep!%QAv!t?97it_stepK!uW~!uW71!uW~!uW1x_!}D$!#;P~!}4$:NE!~H+!#Ez::!&}7%1_!%$I~!%$I-<op_val!$}m%!#{&;di!+Tz<>pow_po!&kL'!&Qd;div_po!%i~<Bdiv_le_upper_bou!'^B4!+dw,!%dT<:pow!t['!&Rx49SatDivModCZ_mod!sP&!s,&!&icJ3!'RfB3!tm<!'&d$r_!v,%w2C3!&=I$7tactics<f_equal_hel!&_~<9pow_add!#S-~!#S-5!%_Z~!%_Z3!t=~!t=4D!t=~!t=6!vk%!#\|~!#\|4!&&-~!&&-3!t=~!#4r+7sllw_m1!w|~!w|6!#[q~!#[q4!&'?~!&'?3!t=~!#;P,srlw!#Z%~!#Z%9!&+S~!&+S3!t=~!t=4!x#$12!'IjD6!w6~!w66!#ZL~!#ZL4!&+v~!&+v3!t=$!#e&~!#e&,!#ZL$!&+r7!'/-$Z2Nat2id!#@KJ!,CW<=pow_le_mono_r!#VX~!#VX1fi!&EE~!&EE/7tr_inc!#Anu!$A>7shl!$%O~!$%O/7!t;$_!#MS~!#MS0it!x$~!x$4:!t=&_eq!}2~!}2/4Kst!#?D~!#?D4!$Vx~!$Vx3!t=~!t=4D!t=~!t=6!vk%!#H/~!#H/4!$Vx~!$Vx3!t=~!{l,6sllw_1!#;0~!#;0-incr!&@|B!#:A$t!#:A~!#:A49!th$body!#6Y~!#6Y-<it_!tC%ac!#lQ~!#lQ-?!tB/!#6c~!#6c+_It08!#=#%!#;l~!#;l-:!uZ$!#^0@9land_m1_!'^L<;!sI$!#\V%!zE~!zE/!tA$le!,Mt>b2z!sC<8!sf$0!uK>!t0%comm!#Bl~!#Bl1huff!t=~!t=/6tr!&48~!&48,7IT34mx15!%4CM!&N&~!&N&270!$}7~!$}73!t=~!t=4D!t=~!t=6!vk$!${}~!${}3!t=~!t=4D!t=~!t=6!vk%!#V8~!#V84!${}~!${}37096!~qN:!w?~!w?41!#lM~!#lM41!#lM~!#lM41!#lM~!#lM41!#lM~!#lM41!#lM~!#lM41!&oU~!&oU371!#k<~!#k<41!#k<~!#k<41!&oU~!&oU371!#j$~!#j$41!#j$~!#j$411!,Z9zArr9!'{1'!ww~!ww6!#;W~!#;W31!#ji~!#ji411!$F7~!$F7-!'?#$16_cases!x0~!x05!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!$wH~!$wH41!&+\~!&+\371!$v/~!$v/41!$v/~!$v/41!&+\~!&+\371!$u#~!$u#41!$u#~!$u#41!'JF~!'JF371!$rf~!$rf41!$rf~!$rf41!&+&~!&+&371!$pJ~!$pJ41!$pJ~!$pJ41!&+&y4ZArr!+0{'ext_mod!#qg~!#qg1!&ST$!'}-;and!$f0~!$f0,7arr_in!t<~!t</6!#J_$!$O~'!$6F'div?!$Ov$plus_ful!#ps<7mod!wu~!wu3:!#Lc%mo!&'K=eqb!-%F$!ve~!ve,;!,'{%_s!-=/y!|,$8cell!%a2~!%a2571!$wX~!$wX41!$wX~!$wX415!+4zT!$5W~!$5W31!$x2~!$x241!$x2~!$x241!$x2~!$x2/6t!+B/~!+B/26tr_st!$3-~!$3--4s!'5~~!'5~+!uP'br!$18~!$18-9lensA_get!}&~!}&5!$?[~!$?[41!$?[~!$?[41!$?[~!$?[41!$?[~!$?[41!$?[~!$?[41!%oU~!%oU371!%oU~!%oU3!t=~!t=4D!t=~!t=6!vk$!&?l~!&?l3!t=~!t=4D!t=~!t=6!vk%!#@6~!#@64!&?l~!&?l3!t=~!t=4!vk$!&?l~!&?l3!t=~!t=4D!t=~!t=6!vk%!#9w~!#9w4!&?l~!&?l3!t=$!#Bj~!#Bj+>negshift4!&3Fy!$O_8=it_not_enough!tD~!%9A28itm!'BE~!'BE+tCovPre7N!+L/z!t>91N!t8~odel9!t8$Main6HtyC19!t>~!t>,Loop2CN!-y%9x!%5a~!tT3IS!zn~!zn37itm_st0!~m~!~m/4tblA!yW~!yW17used_eq!'yb~!uS$7PIc_mod2PI4Hmx'!uX~!uX14IS0'!x&~!x&/5work!'[7~!'[7-9!t;$!#Ys~!#Ys'!x''3PIc".

Module S_It0.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.Inftrees OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ModelRel OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.InftreesCoverage OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ItableModel OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ItCovIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ItCovMain.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ZStep OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ZTac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ISpecs.
Import ListNotations.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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
Ltac open_itc C :=
  destruct C as [Hlf Hcf Hwf Hofs Hofs2 Hcodes Hcodes2 Hlens15 HtyC HtyD Hbits Hbits2 Hnx Hroom
                 Hpb Hpal Hp0 Hpceil Hsp Hzrom Hsp2 Hspal Hprom Hret Hret2];
  cbv [N_LENS N_CODES N_WORK STATE_SIZE o_lenbits o_distbits ROM_LO_ALL DEXT_ADDR] in
    Hlf, Hcf, Hwf, Hofs2, Hcodes2, Hroom, Hpb, Hpceil, Hsp, Hzrom, Hprom;
  lazymatch type of Hpb with ?P => change (ZSEP P) in Hpb end;
  lazymatch type of Hprom with ?P => change (ZSEP P) in Hprom end.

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
    unfold it_step, tr_st1, tr_st2, tr_st3, tr_brk, tr_sub, tr_used, tr_curr, tr_next, tr_drop, tr_low, tr_tbl2,
      tr_len, tr_count, tr_c, tr_sym, tr_huff, tr_incr2, tr_tbl1, tr_fill, tr_incr, tr_here, tr_op, tr_val, tr_ov, tr_w, tr_hb.
    cbv zeta.
    destruct (arr_get (t_work st) (t_sym st) + 1 <? it_match (x_ty x));
      [| destruct (it_match (x_ty x) <=? arr_get (t_work st) (t_sym st))]; cbn [fst snd]; reflexivity.
  Qed.
End Trip.

Ltac split_all := repeat match goal with |- _ /\ _ => split end.

(* [comment removed for export] *)
Definition BOX (P : Prop) : Prop := P.
Ltac box H := lazymatch type of H with ?P => change (BOX P) in H end.
Ltac unbox H := unfold BOX in H.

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

(* [comment removed for export] *)
Ltac zregv := cbv [zget_l kRA kSP kGP kTP kT0 kT1 kT2 kS0 kS1 kA0 kA1 kA2 kA3 kA4 kA5 kA6 kA7
                  kS2 kS3 kS4 kS5 kS6 kS7 kS8 kS9 kS10 kS11 kT3 kT4 kT5 kT6];
             cbn [alookup Pos.eqb]; rewrite ?zget_zupd; cbv [zget_l]; cbn [alookup Pos.eqb];
             zrefold_getl; zbase.
Ltac zreg := zregv; first [ reflexivity | assumption | OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ITac.zarith_goal; lia ].
Ltac hyp := lazymatch goal with |- ?G => match goal with Hh : G |- _ => exact Hh end end.
End S_It0.

Module S_It1.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.Inftrees OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.InftreesCoverage OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel.ItableModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.I9S.Base.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ZTac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ZArr OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ZArr4 OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IDefs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ISpecs OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.ITac.
Import S_It0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

(* [comment removed for export] *)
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
(* [comment removed for export] *)
Ltac zmem_transport M a bs ::=
  zxfer_pre a bs;
  zmem_transport_loop_S_It3 M a bs;
  zxfer_post a.

Definition A_ITABLE : Z := 95788.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mem_arr2_zero16 {RCa1 : RunCtx}  : forall M a,
  0 <= a -> a + 32 <= two64 ->
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M a 0 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (a + 8) 0 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (a + 16) 0 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (a + 24) 0 ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M a 16 (fun _ => 0).
Proof.
  intros M a Ha Ha2 H0 H1 H2 H3.
  apply mem_arr_of_elems; [lia | lia | lia | lia |].
  intros i Hi. change (Z.to_nat 2) with 2%nat.
  assert (E : forall b j, mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M b 0 -> 0 <= j < 4 -> mem_is (run_segments R_segs rc_inp rc_sp rc_mb) M (b + 2 * j) (Z_to_le_bytes 2 0)).
  { intros b j Hb Hj. unfold mem_u64 in Hb.
    pose proof (mem_is_sub (run_segments R_segs rc_inp rc_sp rc_mb) M b (Z_to_le_bytes 8 0) (2 * j) 2 Hb ltac:(lia) ltac:(cbn; lia)) as X.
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
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)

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
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (sp - 192) 192 ->
  (forall R' M',
     zget_l R' [] kSP = sp + -192 -> zget_l R' [] kGP = v4 -> zget_l R' [] kTP = v5 ->
     zget_l R' [] kA0 = v10 -> zget_l R' [] kA1 = v11 -> zget_l R' [] kA2 = v12 -> zget_l R' [] kA3 = v13 ->
     zget_l R' [] kA4 = v14 -> zget_l R' [] kA5 = v15 ->
     mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (sp + -192) sp 0 0 ->
     mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp - 192) 192 ->
     mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -8) v1 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -16) v8 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -24) v9 ->
     mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -32) v18 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -40) v19 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -48) v20 ->
     mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -56) v21 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -64) v22 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -72) v23 ->
     mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -80) v24 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -88) v25 -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -96) v26 ->
     mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -104) v27 ->
     mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -136) 16 (fun _ => 0) ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95860 (zupd R' []) M' MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95788 (zupd Rb l) M MD) T.
Proof using.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#1^#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000]S11O1g001;S12g001[g002;S13Q11O2S14!sE$2`S15g004>g0054Q11!s%bg006SS16g006mS17g007OS18g0082S19g008PS1:Q!s%1g0095S1;O1O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1B!u0$9ZfG!s/$:QS1CQ1BO1O3Q16!tR%;3S1DfKfJg00<US1EO3fF!sF'Q1DfLfKg00>4!s>3MfLg00?SS1F!sA3NfMg00A2S1G!sA3OfNg00BQ!s>3PfOg00D0!s>3QfPg00EOS1H!sA3RfQg00FnS1I!sA3SfRg00HMS1J!sA3TfSg00IlS1K!sA3UfTg00KKS1L!sA3VfUg00LjS1M!sA3WfVg00N!tR4XfWg00Oh!s>3YfXg00Q!v84ZfYg00Rf!s>3[fZg00T!w^4\f[g00Ud!s>3]f\g00WC!s>3^f]g00Xb!s>3_f^g00ZA!s>3`f_g00[a!s>%g00]AS1Ng00]]S1OQ!zW7^;S1PQ!zZ'QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1Wf\O2Q1Nf]Q!st7!s%~!s%3!|>$XO1S1YO1S1ZO1!s$mS1[O1S1\O2g00^`S1]g00`Ag00a:g00bgp,4RCa!#40$dG!s4/ef!s4+O4S1^fag00gES1_f^Q1WO2Q1WO4Q10Q11O1Q15!x%,1g00gbS1`Q14O1S1aQ1E!x1$hBS1b!so$h_S1cQ!wQ%dO2S1e!xj/2Q1aQ!~6$`!s=/3!s=$G!s=34!s=$HO3f^!s=/5!s=$I!s=36!s=$J!s=37!s=$K!s=38!s=$L!s=39!s=$M!s=%g00i=S1fQ1^fmf9Q1bfjQ1dO2fjg00j^S1gQ1gO7Q1]Q1^f:Q1_fk!va,g00k<S1hQ1^f;Q1bflQ1cQ!#6T$iO2fkO4Q!sD%<Q1bfm!sD$>O1S1jO2fi!sD+=Q1bfn!sD$!{W$k!sD0>Q1bfo!sD$?O1S1lO2fc!sD+?Q1bfp!sD$!zV+P!s+$!|[&mO1S1nO1S1oO1S1pO1S1q!si0@Q1bfq!si$!|y$r!sD0AQ1bfr!t/4!}d,sO1S1tO1S1uO1S1vO1S1w!si0BQ1bfs!si$!|A$x!sD0CQ1bft!t/4<O1S1yO1S1zO1S1{O1S1|O1S1}!sd0DQ1bfu!sd'!uT$~O1S20!sL0EQ1bfv!t24mO1S21O1S22O1S23O1S24O1S25!sd0FQ1bfw!sd$UO1S26!sD0GQ1bfx!t&4QO1S27O1S28!vF$29O1S2:!sa%g00l^!#4m&!vf%2;Q1^fHQ1bfy!ss4=!~u+2<O1S2=O2!sd$>O1S2>!{A$gpB0000O6g00n@S2?Q1^g00ocS2@Q1^!#6&,P!s+'P!s2':!s2-PQ!v0%AO1S2B!tF,CO1S2DO1S2E!s7%F!sB'g011CS2GfJQ1aO2fIf|O5f{O3pB1000!s+~!s+Xi202M'pB1120i212R!s2%1g012cQ1^fcQ1bf`!~f$S2Hf`Q!~d$!w'$`g014KS2IO1Q12Q2I!ut$57Q11f1O2S2Jg015US2KQ!#DK$163S2Lg016WS2M!s;'7BS2Ng017aS2OQ2Og018AS2Pg018aS2QQ!sQ&Q2NQ!sG$Q!sB$9ES2RQ11g01:0S2S!ta$WO2S2Tg01:SS2Ug01;:!s>$;O2S2VO4g01;]S2WO7S2XQ1CQ2OO1Q!t29Q!t,$Q!t$&gO2S2YQ!s{$<=S2Z!sB$V!sE'dO2O3S2[O4Q2WO7O8g01<`!s},PO2S2\g01=Bf0f2g01>4S2]g01>NS2^g01>nS2_O2Q16Q!s6$?Nf0f2O2Q2_O3dg01@!uA%gf1O3O4S2`i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!sr$NQ1Wf0O2S2a!s3$gQ1bf!uD&2!y=+125f0faf4O2i267__arith!s{$6g01@YS2b!wO%A7Q2;!|k$@O1S2cO2S2d!t8%faf0O2i271z!tO$7!yY%Q!yT/Q2JQ!yC&Q2L!wZ9!wq@VQ2U!wX'\O2!wS&S2e!xYJV!xN%AT!xg,2;O2Q1AO3S2f!xK+Q2\Q2`!w>%!w2%!w%%!vy/f0!tR$S2gQ1Nf1Q2d!vq63O!sf%6!#CDZ[O1!s$ES2hg01B7S2iO6!w;3g01C[S2j!v3&!wE'!vF@Y!w-$Y!v-&!v+;!yi'gO2f0!u]&!y@$Q!y''Q1gf0O2!y#'!x|3!tbVf!tbI2d!tb/hQ2iO6O:g01D9Q15Q!#A;$df0Q1efa!u;&7i281M!tz$8Q!#5a+O5g01E_!sW$!sU/6g01GES2k!sw,ef0Q1bfb!#B4$b!s~,91X!s~$9fdO2Q2GfgffO2!#Ek'!vS%1DfhfgQ1uO3!s5$6Q11f0fOO3!v^%f7g01HgS2lQ2GfhfgO2Q1uO2S2mg01JGS2n!sg+O6!#D3%2mfNO3!t0,ifhQ1PQ!#=B$o!t81Q!t8+9Q!t3%ifhO2Q2oO2S2pQ2n!se$2o!t-/pfP!t-/jfiQ28!s~1S!s~+;!s~&jfiO2Q28O2S2qQ2n!s]+!s~,qfR!s~/kfjQ1PQ1RO1S2r!t-1U!t-+=!t-&kfjO2Q2rO2S2sQ2n!se$2r!t-/sfT!t-/lfkQ1S!s~1W!s~+?!s~&lfkO2Q1SO2S2tQ2n!s]+!s~,tfV!s~/mflQ2A!s~1Y!s~+A!s~&mflO2Q2AO2S2uQ2n!s]+!s~,ufX!s~/nfmQ22!s~1[!s~+C!s~&nfmO2Q22O2S2vQ2n!s]+!s~,vfZ!s~/ofn!w-$nO1S2w!t-1]!t-+E!t-&ofnO2Q2wO2S2xQ2n!se$2w!t-/xf\!t-/pfoQ1!z62_!s~+G!s~&pfoO2Q1!z6$yQ2n!s]+!s~,yf^!s~/qfp!u-$yO1S2z!t-1a!t-+I!t-&qfpO2Q2zO2S2{Q2n!se$2z!t-/{f`!t-/rfqQ1>!s~1c!s~+K!s~&rfqO2Q1>O2S2|Q2n!s]+!s~,|fb!s~/sfr!u-$sO1S2}!t-1e!t-+M!t-&sfrO2Q2}O2S2~Q2n!se$2}!t-/~fd!t-/tfsQ1t!s~1g!s~+O!s~&tfsO2Q1tO2S30Q2n!s]+!s~+30ff!s~/uftQ27!s~1i!s~+Q!s~&uftO2Q27O2S31Q2n!s]+!s~,1fh!s~/vfuQ1R!s~1k!s~+S!s~&vfuO2Q1RO2S32Q2n!s]+!s~,2fj!s~/wfvQ21!s~1m!s~+U!s~&wfvO2Q21O2S33Q2n!s]+!s~,3fl!s~/xfwQ1n!s~1o!s~+W!s~&xfwO2Q1nO2S34Q2n!s]+!s~,4fn!s~/yfxQ1y!s~1q!s~+Y!s~&yfxO2Q1yO2S35Q2n!s]+!s~,5fp!s~/zfyQ1m!s~1s!s~+[!s~&zfyO2Q1mO2S36Q2n!s]+!s~,6fr!s~/{fzQ1<!s~1u!s~+]!s~&{fzO2Q1<O2S37Q2n!s]+!s~,7ft!s~/|f{Q1!#PE%!t'0w!t'+_!t'&|f{O2!sS+2S38Q2n!sg1!t5,8fv!t5/}f|Q!#U<&!t50y!t5+a!t5&}f|O2!sS+2S39Q2n!sg1!t5,9fxO3g01Kl!#QL3!#QO':Q2CO1O1S3:!#C[/3;fFQ1af|f{fzg01MPS3<Q19!#Xh$3=!su$!#R41:!s27:!s>F!sD-2}O1S3>!tX/?!s,%@O1!s$KS3Ag01N3S3Bg01NOS3CQ3=Q3AO2d!v0$O2Q!uD&mO1S3DQ2;Q3BQ3CQ!s2$!sM$S3EQ3E!sN'RO1S3FQ1OQ3@O1S3G!sV'FQ3G!s}+^g01QMg01S<fc!xO%fyQ11Q2?Q1^Q!#Uu%bQ3!#L6$<O1S3H!#Bs$Gg01TkS3IQ14g01UKS3JQ1!x}%!xI%Q1bf0!#S2$3KO4Q1aO3O2!y%$!#UZ%0127g01UkS3L!xa1!w$'3:O1S3MO1S3N!vL,OfFQ!tG$Q!tB7y!tB&P!tB&!y&%Q3<Q!xu6!xT5P!s%-!sG5PQ1~O1!s$MS3Q!w@'=Q3Q!w@$!wm&3D!t\$;O1!x:,!s7&!sM&<Q!x1%!tJ%!#Yi&S3R!x;-R!sR%!un%iO2S3Sg01WKg01Y:g01Zi!xH'Q3S!}c-Q1bfz!sX&T!wS'Q2]!sO%O2S3U!xh$P!t1$g01\XS3V!v{$Q3RQ1i!sR&1b!s8%O2O2O5O6g01^BS3WQ1^f|Q1_fy!#W/$3XQ1WQ!tk$_oS3YQ!s%7g01`N!va5ZfJ!t9$!#S#=!#L|=g01`m!{;$VQ2TO3S3[Q2UQ!#W[2iO2O3S3\!#MJA!vG$!#V/'_f0!uU&]!{U&!vo$^O2!#R6'zO1!#Ut'aPS3_!s_$b!v%%b;S3`Q3ZO1S3aO2S3b!sA$X!s{&cO2S3d!sW+!xz$=O1S3eO2S3fQ3c!wa$b[S3!#\t$!td%1f0i2:1x!tz$:!s9%!v#%c@Q1Nf1f0O2O1i2;1y!sJ$;!sP%S3hQ3bQ3fg01c^S3i!sz'!s%/b!t-$!t%'!s19!#8x$1!y9%g01dD!tP+d!#YM$!tP$4O2i2<1m!s]$<i2=1n!s1$=S3jQ3S!s%$UQ3aQ3eg01eKg01f0S3k!t\,3`Q3`!tT:3k!{5'`f0O1!#S`%:Q3ZQ3e!sA'eO2O<S3lOBQ3cQ3c!s>'cO2O<Q!z3]!yu&3\!yu&!wx%mO3S3n!z<,3[!zP&o!z4PbQ3^!sx&p!s4$]!yF&q!z67O4Q3deO9!#8-%xQ!#8-5OQ!#7~'!#6X=z!#^K$!#7q&g01fOS3rf}g01h0S3sQ3TO1S3tg01iOS3uQ3Zf0O2S3vO3!#8E0!vyC!#^/9!#]R,!sH:!#cO'g01jLS3w!sM8!s=:!#YKE!#3#'S3x!sVA3\g01k0S3y!#^|&hO2S3z!#^w&7!seB!y>$!sU+S3{O7O8!#_UBS3|!t9$g!#cV%1O2S3}g01kWS3~Q3~!#ca+2!#4[$40!x8$l2S41Q40!tt$O2!y~&40!y~$!s;&!#jP1125S42f0fzfLfMO3!#5='lNS43!}t$`g01mnS44Q18Q19!#nm%S45Q!y3%xO2O2O1O2S46eQ46g01nNS47Q1^f}Q3T!sM&yO2S48Q1_fz!{P%49Q1WfK!#v~&Q3rf}Q3tQ48O3Q!sC$O4fJf~Q1bf{!u^&:!ss&zO2S4;fIp-0!zDAg0205S4<!yXm[!yX0!xnG2V!yE+g020Y!sW7f3O6S4=!#3DBi2>4__p!#ii$>!ut%g021=S4>!y/&3KQ3^!xk%3pf0O2O2f1!#3Z&!s+$>f0!y[0|!v{&?!yI,?!yI%1g!se$|!#fS&O5Q!#a5,p+01@!#?l$|!#a8$|!#a8&!tn$8Q3rf~Q3sQ4:O1Q4;!#3w$21WS4@!sf'Q4?f{!#3PY!#oW+3x!#i:F!#m'1!uk$A!#i;3}fP!#i;+!#58a3{!tfHg!w>'A!}a,!td4O!wL+6!#z:$Q3r!va%3sQ4?O1!|&&{O2O3!vu$O4!sI&AQ3sQ1bf}!#AY$!sP'|O2S4BO3Q1BQ17Q45O1!tD%S4CQ!#IE2PQ!#I5,4DfK!#9[=~!#I5$4E!#I5&0!tT$!t|&!#I;I:!#I;?!s%'2w!t_%FO1S4G!#EN2!s$=S4H!#IK+4H!#IK13e!#IF+3e!#IA424!sj%I!#I<+4I!#I<'~Q1jO2S4Jg023@g024og026^fh!#I<%4!#G2$!#I<'!v7%!s[%K!#I?14JO2S4L!y5$E!t4$Q3V!w$$Q4IQ1j!#I:/4I!#I:&Q!#I5$0Q1_f~!#6o%MQ1WQ4JQ3Zf3Q!#AN]!#HK8jO2O3S4N!#A=N!#HA'!uq$O!#A1+!v0$!#A4&Q!#H?'4JQ3aO2S4P!s4$M!uO&QO2S4R!sJ-eO2S4SQ4QO2Q!#G}2!#E<&NQ3hQ4PQ4SQ!#GL^3jQ4J!s%$L!#Fe$Q3lOBQ4QQ4Q!x1'Q!#E`h4NQ3mO3S4TQ2UQ!#EGS4O!v7&UQ!#E<-!w10O4Q4R!#E?+zQ!#E?44D!#E?'L!~b=!{9&!#EB-Q3rf1Q3sQ4KO1Q3vO3p+01BO5!~{$!#E+~!#E+0Q!#E#s!{[+S4V!sVA4NQ3yQ!#DoK!xX&!#Do'4W!#DoG4X!tj$gQ3}Q!#D`4!|z$YO2Q41Q4Y!#D[1Y!#D[BZ!yH&fQfR!#D^&Q43!},$`Q44Q45Q4;!#D@&[eQ4[Q3|Q42!#8S%fR!#uv$!s^'!yA+iO2!z^&\eQ4\g028MS4]Q1^f2!sL&A!u3&^Q4B!s9,iO2S4_!tc%3g02:5S4`Q4^!t^-BO2O1Q4_Q3ef1f0g02;]S4a!sz'Q3eQ1i!#Pa%2^g02=@S4bg02=]S4c!~i$j!tk&d!tx%!s<&i!s<&e!#5V$2O2O6O7O8!#=8'f2!{X$^O1Q4BO3Q!tw&O4Q!#GH$!uw'B!uQ&f!#=2%}O2S4gQ1_!sC&WO2S4hQ1Wf6!#GX-3!t+$fO1Q4gO3Q!sH$O4fQf4!s~&C!s~&i!s~&~O2S4jf6!#G`CQ!#G[s!#8i,!{ZE!#G[,Q!#G>D!#G6-Q!#G1-4O!{A%4U!#G1Fp+01D!vO&k!{z,k!#G4-!sJ$!#G7<G!#=g'DQ1d!sU&!#G=44!w~$iO1Q4jO3O2Q4@Q1^f5Q4k!{u&!#G8a4V!#G8U!uo$l!#ER2p+01EfW!#G;k4W!#G;Pl!#G;:!tg%V!#G>5f5!v~$k!#Fi&!}&%2O3!v~'O4Q3rf6!#G>$!sn$!}w%!sV-AO2S4mO3Q!#G35!#G6$MO1S4n!#E$+ofR!#;W@F!#G>%p!#G>/H!yN$!#iSN:!#G><PQ4FO1!s$MS4q!#G-,q!#iS5yO1S4r!#G6+4r!#G614GO1S4s!#G1,s!#G1&!uk&kO2S4tg02>:g02?ig02AXfo!#G4&t!vH$!#G4/G!s[&u!#G42tO2S4v!y-$p!t7$Q3V!vy'Q4sQ1k!#G70s!#G75!sV&WO2S4wQ1WQ4t!#G:yk!#G:$x!#G:W!uw$y!#C/0G!#G:5t!#G:%z!s4$w!uO&{O2S4|!sJ-eO2S4}Q4{!#G:CzQ4}!#G:ct!s%$v!#G:/{Q4{!x7'{!#G:ix!#G:%~!#G:Xy!v7%50!#G:3G!#G:-|!#G:'!~y$Q!#G=5o!#G='S!~dAG!#G=:u!#G=,I!#G=$H!#G=~!#G=~Q2UQ!{^+S5!x:B4x!#G=P~!#G=052!#G=G5!wS$!#G=:kO2S54!#G=$54!#G=054!#G=A5!yK'fX!$:M$!#G='t!#E],m!#G=%56eQ56Q4XQ!#Gu&HfYfZ!#G=4GQ1j!#G=&57eQ57Q!#G80H!u-&8!#:V+CO2S59!sF,jO2S5:p+01Df3Q4`Q58!ta,59O2O1Q5:!#G@%Q!#G;$HQ1kQ3e!#GA%2]Q2^Q4b!#Fs&!#AF$S5;!tl%4cQ4d!#5B$!#F~:58O1Q59O3Q!tX&O4!u?&!u`'I!u?&<!u?,DO2S5=!sF,iO2S5>!vL%7!u?$<!u?-=O2O1S5?Q5>Q3ef2f8!uB&I!uB'i!uB35;!#IB'4e!u7<3!u7$<O1Q5=O3Q!tP&!#I7'!#H7&J!u7&@!u7,EO2S5A!#9g%J!#7>$5BQ1Wf7!#I:-4!t/$@O1Q5AO3Q!sH$O4fYf5!t%&K!t%&C!t%,FO2S5Df7!#I=~!#I=:x!#I=H~!#I=ny!}A%50!#I=JL!vR&E!}z,E!#I=2L!#I=<O!#?p'L!#I='L!#I=45!x%$CO1Q5D!#I=,6Q5Ep!}u%!#I=a51!#I=U!uo$F!#GT6Mf_!#I=k52!#I=O5F!#I=>Mf^!#I=66!v~$E!#He-GO2S5GO3!w%'!#I@$7!#I@+M!~$%!sY-HO2S5H!#I@8PQ!#I8,5IfZ!#=R@N!#I8$5J!#I8/P!yI$!#iPN!#I8=!s5$23O1!s$OS5K!#I=+5K!#I=5zO1S5L!#I=+5L!$3h5~!sr%M!#IB+5M!#IB-NQ1lO2S5Ng02CGg02E6g02Fefw!#IB%5!$,~$!#IB/O!s[&O!#IB15NO2S5P!y3$J!t7$!#IB%NQ1dQ5MQ1l!#IB/5M!#IB9N!#6Y%QQ1WQ5N!#IBylO2O3S5R!#IBW!uw$S!#E70O!#IB45N!#IB$5T!s4$Q!uO&UO2S5V!sJ-eO2S5WQ5U!#IBB5TQ5W!#IBb5N!s%$P!#IB-5UQ5U!x7'U!#IBh5R!#IB$5X!#IBW5S!v7&Y!#IB3O!#IB,5V!#IB/BQ!#IB45I!#IB'[!~nAO!#IB95O!#IB,Q!#IB$P!#IB~!#IB~Q2UQ!{^+S5Z!sVA5R!#IBO!x[&!#IB+[!#IBH\Q!#IB=!|}$]!#IB%]!#IB1]!#IBB^!yK&f`!$XY$!#Hb&5N!#EF+!#9S'BO!$-}&5_eQ5_Q53Q!#J+&Pfafb!#IL4OQ1k!#IL'`eQ5`!#IL1P!u8&aQ!#F~'P!#=m%!#D?$!#I?%aQ5?Q5b!#I20PQ1lQ3e!#Ft%!#I22!#_3$S5c!tR%!#G+%l!#I2>a!#Fy'!tK%!#I23Q!t}&dQ5A!s9,jO2S5ep+01Mf8!t}$d!#H},A!#K>$e!#Hz$9!u2&Q!u2'!#K>35c!#K3/l!#Hz>d!#Gq'!tM%!u#+!#Hz&R!u#&fQ5D!s9,iO2S5g!tU$!u#&f!u#-D!u#%gQ3ef3fA!u#&R!u#'i!u#7!#J{,!u#:!#Ir$f!#Do%Q!tM&!#J{'!#Ix&S!u#&hQ5G!#;;%S!#8j%iQ1Wf8!#Jn-!#Ek$hO1Q!#A^$i!#Jn$bf6!st&T!st&jQ5Hf8!#Ja~!#Ja9!#<3,!~yE!#Jai5S!#Ja%Y!#JaJU!vE&!#lx+5!#lx3U!#Ja<X!#A7'U!#Ja'U!#Ja4!#Fa$jO1Q5H!#Ja,7Q5kp!#Qt$!#JabZ!#JaU!uo$!#lx7Vfh!#Jal[!#JaP!#lx?Vfg!#Ja67!v~$!#lx/IO2O3!v~'!#J^$8!#J^+V!}c%!sV-JO2S5!#lx<!s%'2DO1S5nO1S5oO1S5p!#Hk+qfc!#?-@W!#Jv%r!#Jv/Y!y^$!$W]lPQ1{O1!s$OS5s!#Jv,s!#Jv42zO1S5t!#Jv,t!$W`71:!sQ$!s|'u!#K$,u!#K$-WQ1qO2S5vg02HTg02JCg02L!|L$A!#K'&v!v_$!#K'/X!s^&w!#K'2vO2S5x!yU$r!t:$!#K'%WQ1dQ5uQ1q!#K'0u!#K'9W!#6n%yQ1WQ5v!#K'yq!#K'$z!#K'W!uw${!#Fx0X!#K'5v!#K'%|!s4$!$Z;%5}O2S5~!sJ-eO2S60Q5}!#K'C|Q60!#K'cv!s%$x!#K'/}Q5}!x7'}!#K'iz!#K'$61!#K'X{!v7&2!#K'3X!#K'-~!#K'/JQ!#K'5q!#K''d!~{AX!#K':w!#K',Z!#K'$Y!#K'~!#K'~Q2UQ!{^+S63!#>YAz!#K'O!x[&!t,,4!#K'G6!#9v&!#K'7qO2S66!#K'$66!#K'066!#K'A67!yK&fifj!#K'/v!#EK,!#mG&68eQ68Q5\Q!#Kc&Yfj!$x6$!#Jy0XQ1l!#Jy&69eQ69!#Jy1Y!u-&:!#:}+LO2S6;!sF,lO2S6<p+01M!#K-$6:!ta,6;O2O1Q6<!#K;0YQ1qQ3e!#G4%!#K;2q!t_&=!tl%!#GD%q!#K;=6:O1Q6;O3Q!tX&!#K;3Z!u?&>!u?,MO2S6?!sF,kO2S6@p+01Uf9!u?$>!u?-?!u?%@!#KH$:!u?&Z!u?'!#MT36=!#MI/q!#KH=6>O1Q6?O3Q!tM&!#KH3[!u4&A!u4,NO2S6B!sF,jO2S6Cp+01W!u4&A!u4-!$:0$6C!#KU$C!u4&[!u4'j!u47!#MV,q!#KU=6AO1Q6BO3Q!tM&!u4+!#KU&\!u4&D!u4,OO2S6E!sF,iO2S6F!tb$!u4&D!u4-E!u4%FQ3ef4fK!u4&\!u4'i!u47!#Mc,!u4:5!u4$DO1Q6EO3Q!tM&!#Mc'!#Lm&]!u4&G!u4,PO2S6H!#>$%!$dx%6IQ1Wf9!#Mp-6!t/$GO1Q6HO3Q!sH$O4flf7!t%&^!t%&J!t%,QO2S6Kf9!#M}~!#M}:z!#M}G!#5s$!#M}j{!#5Z$62!#M}J_!vR&L!#6;+L!#M}2_!#M}<b!#D1'_!#M}'_!#M}47!x%$JO1Q6K!#M},8Q6Lp!#Tv$!#M}a63!#M}U!uo$M!#L<6`fr!#M}k64!#M}O6M!#M}>`fq!#M}68!v~$L!#MM-RO2O3!v~'!#M}$9!#M}+`!}}%!sV-SO2S6N!#q]:!#Me,6Ofm!#Ah@a!#Me$6P!#Me/c!yF$!$\/oP!#pg$6QO1S6RO1!s$MS6S!#Mp+6S!#qh5oO1S6T!#Mp+6T!#Mp5|!sr%U!#Mf+6U!#Mf-aQ1rO2S6Vg02Mag02OPg02Q?p+01K!#Mf%6V!v`$!#Mf/b!s^&W!#Mf16VO2S6X!y>$P!t:$!#Mf%aQ1dQ6UQ1r!#Mf/6U!#Mf9a!#6d%YQ1WQ6V!#MfyrO2O3S6Z!#MfW!uw$[!#I[0b!#Mf46V!#Mf$6\!s4$Y!uO&]O2S6^!sJ-eO2S6_Q6]!#MfB6\Q6_!#Mfb6V!s%$X!#Mf-6]Q6]!x7']!#Mfh6Z!#Mf%`!#MfW6[!v7&a!#Mf3b!#Mf,6^!#Mf/!$vJ$!#Mf06!$z_+n!~|Ab!#Mf96W!#Mf,d!#Mf$c!#Mf~!#Mf~Q2UQ!{^+S6b!#>BAZ!#MfP`!#Mf1c!#MfHdQ!#Mf=!|}$e!#Mf%e!#Mf1e!#MfBf!yK&fsft!#M--6V!#EN,N!#Mf&geQ6gQ65Q!#NF&cft!%Av$!#Mf0bQ1q!#Mf'heQ6h!#Mf1c!u-&i!#:f+UO2S6j!sF,qO2S6kp+01V!#Mf%i!ta-!$PD$6k!#Mf0cQ1rQ3e!#G7%!#Mf2r!t_&l!tl%!#GG%r!#Mf>iO1Q6jO3Q!tX&!#Mf3d!u?&m!u?,VO2S6n!sF,lO2S6op+01Xf:!u?$m!u?-n!u?%o!#Mf$;!u?&d!u?'!#P#36l!#Ot/r!#Mf>mO1Q6nO3Q!tM&!#Mf3e!u4&p!u4,WO2S6q!sF,kO2S6rp+01`!u4&p!u4-!#?r$6r!#Mf$E!u4&e!u4'k!u47!#Ot,r!#Mf>pO1Q6qO3Q!tM&!#Mf3f!u4&s!u4,XO2S6t!sF,jO2S6up!{H$!u4%s!u4-t!u4%u!#Mf$N!u4&f!u4'j!u47!#Ot,r!#Mf>sO1Q6tO3Q!tM&!u4+!#Mf&g!u4&v!u4,YO2S6w!sF,iO2S6x!tb$!u4&!#X4,6w!u4%xQ3ef5fV!u4&g!u4'i!u47!#Ot,!u4:!#Nk$vO1Q6wO3Q!tM&!#Ot'!#Nq&h!u4&y!u4,ZO2S6z!#@6%h!#=e%{Q1Wf:!#Ot-!#Jq$yO1Q6zO3Q!sH$O4fwf8!t%&i!t%&|!t%,[O2S6}f:!#Ot~!#Ot9!#A;,!#8%D!#Oti6[!#Ot%a!#OtJj!vR&~!#8I+~!#Ot2j!#Ot<m!#F?'j!#Ot'j!#Ot4!#Kt$|O1Q6}!#Ot,9Q6~p!#W/$!#Otbb!#OtUrO2S70!#N36kf}!#Otlc!#OtO70!#Ot>k!%1S,!#Ot,9!v~$~!#OD-\!#Ot$!v~%!#Ot$:!#Ot+k!}}%!sV-]O2S71!$dm=5oO1S72!#Mf'73fx!#C~@l!#O|$74!#O|/n!yN$!$dmk!#OlQ75!#Ol+75!#v^5wO1S76!#Ol+76!#Ol12<O1S77!#Og+77!#Og-lQ1wO2S78g02Rng02T]g02VLp+01V!#Og%78!vK$!#Og/m!s^&9!#Og178O2S7:!y1$4!t:$!#Og%lQ1dQ77Q1w!#Og/77!#Og9l!#6W$7;Q1WQ78!#OgywO2O3S7<!#OgW!uw$=!#K\0m!#Og478!#Og$7>!s4$;!uO&?O2S7@!sJ-eO2S7AQ7?!#OgB7>Q7A!#Ogb78!s%$:!#Og-7?Q7?!x7'?!#Ogh7<!#Og$7B!#OgW7=!v7&C!#Og3m!#Og,7@!#Og/!u8$!#Og173!#Og'y!~gAm!#Og979!#Og,o!#Og$n!#Og~!#Og~Q2UQ!{^+S7D!sVA7<!#OgO!x[&!#Og'7E!#OgG7FQ!#Og=!|}$G!#Og$7G!#Og07G!#OgA7H!yK&f~p+01@!#O2-7!$c8,71!#Oj%7IeQ7IQ6dQ!#PJ&n!s_$p!%2l&!#Op0mQ1r!#Op&7JeQ7J!#Op1n!u7&K!#:b+_O2S7L!sF,rO2S7Mp+01`!#Op$7K!tg-LO2O1Q7M!#Op0nQ1wQ3!#KO&!#Op2w!t_&N!tl%!#GC%w!#Op=7KO1Q7LO3Q!tX&!#Op3o!u?&O!u?,`O2S7P!sF,qO2S7Qp+01bf;!u?$O!u?-P!u?%Q!#Op$<!u?&o!u?'!#R137N!#Q~/w!#Op=7OO1Q7PO3Q!tM&!#Op22!#7]&R!u4,aO2S7S!sF,lO2S7Tp+01d!u4&R!u4-S!u4%T!#Op$G!u4%!s}$!#Q~87N!#Q~/w!#Op=7RO1Q7SO3Q!tM&!#Op22!#:P$S7U!u4,bO2S7V!sF,kO2S7Wp+01l!u4&U!u4-V!u4%W!#Op$Q!u4&1!u4'k!u47!#Q~,w!#Op=7UO1Q7VO3Q!tM&!#Op22!}z'X!u4,cO2S7Y!sF,jO2S7!s@$n!u4&X!u4-Y!u4%Z!#Op$Z!u4&2!u4'j!u47!#Q~,w!#Op=7XO1Q7YO3Q!tM&!u4+!#Op%23!u4&[!u4,dO2S7\!sF,iO2S7]!tb$!u4&[!u4-\!u4%]Q3ef6fb!u4&3!u4'i!u47!#Q~,!u4:7!u4$[O1Q7\O3Q!tM&!#Q~'!#P{%24!u4&^!u4,!~x$_!#BM$24!#?|%`Q1Wf;!#Q~-8!t/$^O1Q7_O3Q!sH$O4p+0!&QG$!t+$5!t+&a!t+,fO2S7bf;!#R%~!#R%9!#CU,!#:CD!#R%i7=!#:&$7C!#R%I26!vR&c!#:c+c!#R%126!#R%;29!#HY&26!#R%&26!#R%49!x+$aO1Q7b!#R%,:Q7cp!#Y<$!#R%a7D!#R%U!uo$d!#P@527p!$G8$!#<N%!#B3b7E!#R+Pd!#R+=!tj%I!#R/6:!w+$c!#QW-gO2O3!w+'!#R/$;!#R/'27!~-%!sV-hO2S7e!#z}:!#R#-fp+01E!#FA?28!#R&%g!#R&-2:!yO$!$m_n6QO1!s$OS7h!#R/,h!#R/52O1S7i!#R/,i!#zu2XO1S7j!#R/,j!#R/,28Q1xO2S7kg02X;g02Yjg02[Yp+01b!#R/&!%r>$!#R/-29!s^&l!#R/2kO2S7m!y4$g!t:$!#R/$!w%$Q7jQ1x!#R/0!%H7$!#R/328!#6`%nQ1WQ7k!#R/yx!#R/$o!#R/W!uw$p!#M|/29!#R/5k!#R/%q!s4$n!uO&rO2S7s!sJ-eO2S7tQ7r!#R/CqQ7t!#R/ck!s%$m!#R//rQ7!$#W&7r!#R/io!#R/%u!#R/Xp!v7&v!#R/2!w1,O4Q7s!#R//hQ!#R/5f!#R/&p+01F!~oA9!#R2:l!#R2+2;O5p+02:!#R2~!#R2~Q2UQ!{a+S7w!#>>Ao!#R2Pu!#R21x!#R2H!&4\$!#R29!}$$z!#R2%z!#R21z!#R2B{!yN&p+01Kp+01L!#R5/k!#ES,e!#R5&|eQ7|Q7FQ!#Rp%2:!s_$p+01M!#R5329Q1w!#R5'}eQ7}!#R502:!u:&~!#:h+jO2S80!sF,wO2S8!{+$k!#R5%~!tg,80O2O1Q81!#R5/!s}$Q3e!#GB%!#R52x!t_%8!#Jo$!#GR&xO!#R5=~O1Q80O3Q!tX&!#R522;!u?%83!u?,kO2S84!sF,rO2S85p+01mf<Q4`Q83!u?-4!u?%5!#R5$=!u?&;!u?'!#TN382!#TC/!u4:3Q3sQ83O1Q84O3Q!tM&!#R53<!u4&6!u4,lO2S87!sF,qO2S88p+01o!u4&6!u4-7!u4%8!#R5$I!u4&<!u4'q!u47!#TC,!u4:4!u4$6O1Q87O3Q!tM&!#R53!sg%S89!u4,mO2S8:!sF,!uD$;p+021!u4&9!u4-:!u4%;!#R5$T!u4&=!u4'l!u47!#TC,!u4:5!u4$9O1Q8:O3Q!tM&!#R53>!u4&!%>Z,nO2S8=!sF,!y`$>p+029!u4&!%>Z,8=!u4%>!#R5$^!u4&>!u4'k!u47!#TC,!u4:6!u4$<O1Q8=O3Q!tM&!#R53?!u4&?!u4,oO2S8@!sF,!~/$A!{4$!u4&?!u4-@!u4%A!#R5$g!u4&?!u4'j!u47!#TC,!u4:7!u4$?O1Q8@O3Q!tM&!u4+!#R5&@!u4&B!u4+20O2S8C!sF,iO2S8D!tb$!u4&B!u4-C!u4%DQ3ef7fo!u4&@!u4'i!u47!#TC,!u4:8!u4$BO1Q8CO3Q!tM&!#TC'!#S=&A!u4&E!u4,1O2S8F!#Da%A!#B8$8GQ1Wf<!#TC-9!t/$EO1Q8FO3Q!sH$!#TC$Qf!|D'B!t+&H!t+,2O2S8If<!#TC~!#TC:o!#TCHu!#TCnp!#TC%v!#TCJC!vR&J!#<t'8J!#TC2C!#TC<F!#Jm'C!#TC'C!#TC4:!x+$HO1Q8I!#TC,;Q8Jp!#[Y$!#TCbw!#TCU!uo$K!#RW6Dp!$5G$!#>\%!#DDb7x!#TCO8K!#TC>!tj$!%e;7;!w+$J!#Sk,23O2O3!w+'!#TC$<!#TC+D!~-%!sV-4O2S8L!$wA>PQ5nO1S8MO1S8!&,X+8Op+01!%eF@2E!#TS$8!$PU/2G!y_$!$w<oPQ1tO1!s$QS8!&O},8!&O}52AO1S8!&OO'DQ8R!$wA73>O1S8SO1S8TO1S8!$PZ,8!$PZ-2EQ1}O2S8Vg02]Hg02_7g02`fp+01!%ec&8!$PZ42F!s^&!$PZ28VO2S8X!yY$P!t:$!#Th%EQ1dQ8UQ1}!#Th/8!$PZ92E!#7,%YQ1WQ8!$PZz}O2O3S8!$PZX!uw$!$PZ02F!#Th48!$PZ%8\!s4$!$PZ%8]O2S8^!sJ-eO2S8_Q8!$PZC8\Q8!$PZc8V!s%$!$PZ/8]Q8!$PZ&8!$PZi8!$PZ%8!$PZX8!$PZ%8!$PZ3!w1,O4Q8!$PZ/24Q!#Th48O!#Th-!%ef@2F!#Th98!$P],2H!#Th$G!#Th~!#Th~Q2UQ!{a+S8!$P]A8!$P]P8!$P]18!$P]H8!$P]?!}$$!$P]%8!$P]18!$P]B8!$#9$2Fp+01Xp!$|G&!#T&&8!$Pc,8L!#Th%8geQ8gQ7yQ!#UN&!yT$Yp+01!%er42FQ1x!#Th&8heQ8!$Pi12G!u:&!$Pi+26O2S8j!sF,xO2S8kp+027!#Th$8!$Pi,8!$Pi$8!$Pi0!s}$Q3e!#Gg%!#Th2}!t_&!#RO$!#Gw&}O!#Th<8iO1Q8jO3Q!tX&!#Th3H!u?&!$Pi+27O2S8n!sF,wO2S8op+029f=!u?$!$Pi,8!$Pi$8!$Pi%>!u?&H!u?'!#W%38l!#Vv/!u4:!#Th$mO1Q8nO3Q!tM&!#Th3I!u4&!$Pi+28O2S8q!sF,rO2S8rp+02;!u4&!$Pi,8!$Pi$8!$Pi%!$uC%!s}$Q!#Vv8l!#Vv/!u4:!#Th$pO1Q8qO3Q!tM&!#Th3J!u4&!$Pi+29O2S8t!sF,qO2S8up+02=!u4&!$Pi,8!$Pi$8!$Pi%W!u4&J!u4'q!u47!#Vv,!u4:!#Th$sO1Q8tO3Q!tM&!#Th3K!u4&!$Pi+2:O2S8w!sF,lO2S8xp+02?!u4&!$Pi,8!#qz$8!$Pi%!#}i&K!u4'l!u47!#Vv,!u4:!#Th$vO1Q8wO3Q!tM&!#Th3L!u4&!$Pi+2;O2S8z!sF,kO2S8{p+02G!u4&y!u4-z!u4%{!#Th$l!u4&L!u4'k!u47!#Vv,!u4:!#Th$yO1Q8zO3Q!tM&!#Th3M!u4&!$Qt+2<O2S8}!sF,jO2S8~p+02I!u4&|!u4-}!u4%~!#Th$u!u4&M!u4'j!u47!#Vv,!u4:!#Th$|O1Q8}O3Q!tM&!u4+!#Th&!~U%S90!u4,=O2S91!sF,iO2S92!tb$!u4%90!u4,91!u4$92Q3ef8f}!u4&N!u4'i!u47!#Vv,!u4:9Q3sQ90O1Q91O3Q!tM&!#Vv'!#Up&O!u4&!#cr+2>O2S94!#Fo%O!#DF$95Q1Wf=!#Vv-:!t/$3O1Q94O3Q!sH$!#Vv$_f!%1Z%2P!t+&!#bj+2?O2S97f=!#Vv~!#Vv98!$W>H8!$W>n8!$W>%8!$W>J2Q!vR&8!#?&'98!#Vv2Q!#Vv<T!#L{'Q!#Vv'Q!#Vv4;!x+$6O1Q97!#Vv,<Q98p!#^4$!#Vva8!$W>V!uo$9!#U26Rp!$3m$!#@j%!#FRb8!$WAP99!#Vv>!tj$d!#Vv6<!w+$8!#VF-!&=3$!w+&!#Vv$=!#Vv+R!~-%!sV-AO2S9:!$+;:!#Vf,9;p+01`!#J`@S!#Vf$9<!#Vf/U!yO$!%$=h8TO1!s$KS9=!#VW+9=!%$$5SO1S9>!#VW+9>!#VW5vO1S9?O1S9@!#VO+9@!#VO-SQ20O2S9Ag02bUg02dDg02f3p+02=!#VO%9A!vN$!#VO/T!s^&B!#VO19!w]$C!y2$<!t:$!#VO%SQ1dQ9@Q20!#VO/9@O2!#VO7!%^[%9DQ1WQ9A!#VOx20O2O3S9E!#VOV!uw%F!#RD0T!#VO49A!#VO$9G!s4$D!uO&HO2S9I!sJ-eO2S9JQ9H!#VOB9GQ9J!#VOb9A!s%$C!#VO-9HQ9H!x7'H!#VOh9E!#VO$9K!#VOW9!&#Z$S9L!#VO3T!#VO,9I!#VO/!&=469;!#VO-a!~mAT!#VO99B!#VO,V!#VO$U!#VO~!#VO~Q2UQ!{a+S9M!sVA9E!#VOO!x^&!#VO'9N!#VOG9OQ!#VO<!}$%P!#VO$9P!#VO09P!#VOA9Q!yN&p+01fp+01g!#Ui-9!%Hj,9:!#VO%9ReQ9RQ8dQ!#W5&U!s_$p+01h!#VO4TQ1}!#VO&9SeQ9S!#VO1U!u:&T!#:f+CO2S9U!sF+!#>%$Vp+02!&=C%9T!tg-U!#G:$V!#VO0UQ20Q3e!#G@%!#VO1!sA$O2S9W!tl%!#GP$20!#GE82!{M$TO1Q9UO3Q!tX&!#VO3V!u?&!$Pv+2DO2S9!$Pv&V!#Xh$9!s@$Ff>!u?$!$Pv,9!$Pv$9Z!#VO$?!u?&V!u?'!#Xh39W!#X]-!u4;3!u4$XO1Q9YO3Q!tM&!#VO3W!u4&!$Pv+2EO2S9!$Pv&W!#X]$9]p+02H!u4&!$Pv,9!$Pv$9]!#VO$M!u4&W!u4'w!u47!#X]+!u4;4!u4$[O1Q9\O3Q!tM&!#VO3X!u4&!$Pv+2FO2S9_!sF+1rO2S9`p+02J!u4&!&d:,9_!u4%`!#VO$!$U:&X!u4'r!u47!#X]+!u4;5!u4$^O1Q9_O3Q!tM&!#VO3Y!u4&!$Q~+2GO2S9b!sF+1qO2S9cp+02L!u4&a!u4-b!u4%c!#VO$f!u4&Y!u4'q!u47!#X]+!u4;6!u4$aO1Q9bO3Q!tM&!#VO3Z!u4&d!u4,HO2S9e!sF+1lO2S9fp+02N!u4&!%{|,9e!u4%f!#VO$q!u4&Z!u4'l!u47!#X]+!u4;7!u4$dO1Q9eO3Q!tM&!#VO3[!u4&g!u4,IO2S9h!sF+1kO2S9ip+02V!u4&g!u4-h!u4%i!#VO${!u4&[!u4'k!u47!#X]+!u4;8!u4$gO1Q9hO3Q!tM&!#VO3\!u4&j!u4,JO2S9k!sF+1jO2S9lp+02X!u4&j!u4-!&>S$9lQ3ef8p+01!%3'%!t$$Q!#X`79W!#X`-!u7;!#VR$jO1Q9kO3Q!tP&!u7+!#VR&]!u7&!#e\,KO2S9!#e\&]!#X`%o!tb$!u7&!#e\,9!#e\$9oQ3ef9p+01!#4$&]!u7'i!u77!#Xc+!u7;!#WZ$mO1Q9nO3Q!tP&!#Xc'!#W]&^!u7&!#e_,LO2S9q!#I'%!+2]$S9rQ1Wf>!#Xc-!#S]$pO1Q9qO3Q!sH$!#Xc$nf<!t+&_!t+&!#dW,MO2S9tf>!#Xc~!#Xc9!#J3,!#@vD!#Xci9F!#@]$9L!#XcJ`!vR&u!#A>+u!#Xc2`!#Xc<c!#O7'`!#Xc'`!#Xc4!#T]$sO1Q9t!#Xc,=Q9up!#_y$!#Xca9M!#XcT!uo%v!#Vw6!{z$4!#Xck9N!#XcPv!#Xc>!tj$3!#Xc6=!w+$u!#X3-N!#Xc$!w+%!#Xc$>!#Xc+a!~-%!sV-OO2S9w!%1%=8MO1S9x!#Vg+yp+01o!#L|@!%N+$S9z!#Xk/d!yW$!%1+k8SO1!s$MS9{!#Xp,{!$0I5rO1S9|!#Xp,|!%1+29O1S9}!#Xh,}!#Xh-bQ25O2S9~g02gbg02iQg02k@p+02L!#Xh&~!vK$!#Xh/c!s^%:0!#Xh2~O2S:1!y7$z!t:$!#Xh%!#XV$}Q25!#Xh0!#i6$!#Xh4b!#6c$:2Q1WQ9~!#Xhy5O2O3S:3!#XhW!uw$4!#T]0c!#Xh5~!#Xh$:5Q1bQ!uG$O2S:6O2S:7!sJ-eO2S:8Q:6!#XhB:5Q:8!#Xhc~Q9~Q:1!#Xh-:6Q:6!we&:6!#Xhh:3!#Xh$:9!#XhW:!&h_$S::!#Xh3c!#Xh,:7!#Xh/!#Se$!#Xh1y!#Xh,20!~jAc!#Xh9:0!#Xh,e!#Xh$d!#Xh~!#Xh~Q2UQ!{a+S:;!sVA:3!#XhO!x^&!#Xh':<!#XhG:=Q!#Xh=!}$$>!#Xh$:>!#Xh0:>!#XhA:?!yN&p+02!x$$6!#Xh/!$\:,9w!#Xh%:@eQ:@Q9OQ!#YN&d!s_$p+027!#Xh4!#L%$!zp&AeQ:A!#Xh1d!u:&!$Pt,QO2S:C!sF,0O2S:Dp+02R!#Xh$:!$Pt,:!$Pt$:D!#Xh0dQ25Q3e!#GE%!#Xh25!t_&E!tl%!#GU$25!#GJ82!{M$BO1Q:CO3Q!tX&!#Xh3e!u?&F!u?,RO2S:G!sF+1}O2S:Hp+02Tf?!u?$F!u?-G!u?%H!#Xh$@!u?&e!u?&!#[%4:E!#Zv/!u4:3!u4$FO1Q:GO3Q!tM&!#Xh3f!u4&I!u4,SO2S:J!sF+1xO2S:Kp+02V!u4&I!u4-J!u4%K!#Xh$O!u4&f!u4'x!u47!#Zv,!u4:4!u4$IO1Q:JO3Q!tM&!#Xh3g!u4&L!u4,TO2S:M!sF+1wO2S:Np+02X!u4&L!u4-M!u4%N!#Xh$]!u4&g!u4'w!u47!#Zv,!u4:5!u4$LO1Q:MO3Q!tM&!#Xh3h!u4&!%7\+2UO2S:P!sF+1rO2S:Qp+02Z!u4&!%7\,:!%7\$:Q!#Xh$j!u4&h!u4'r!u47!#Zv,!u4:6!u4$OO1Q:PO3Q!tM&!#Xh3i!u4&!%7\+2VO2S:!%7\&i!#Zv$:Tp+02\!u4&!%7\,:!%7\$:T!#Xh$v!u4&i!u4'q!u47!#Zv,!u4:7!u4$RO1Q:SO3Q!tM&!#Xh3j!u4&!%7\+2WO2S:!%7\&j!#Zv$:Wp+02^!u4&!%7\,:!%7\$:WQ3ef7p+01B!u7&j!u7'l!u77!#Zy,!u7:8!u7$UO1Q:VO3Q!tP&!#Xk3k!u7&!#eg,XO2S:!#eg&k!#Zy$:!s@$f!u7&!#eg,:!#eg$:Z!#Xk'L!u7&k!u7'k!u77!#Z|,!u7:9!u7$XO1Q:YO3Q!tP&!#Xk3!z?%S:!#ej,YO2S:!#ej&!$3a$S:]p+02h!u7&!#ej,:!#ej$:]!#Xk'U!u7&l!u7'j!u77!#Z|,!u7::!u7$[O1Q:\O3Q!tP&!u7+!#Xk&m!u7&!#em,ZO2S:!#em&m!#Z|$:`!tb$!u7&!#em,:!#em$:`Q3ef:p+01!#4-&m!u7'i!u77!#Z|,!u7:;!u7$^O1Q:_O3Q!tP&!#Z|'!#Yv&n!u7&!#ep,[O2S:b!#K?%!%#k%:cQ1Wf?!#Z|-<!t/$aO1Q:bO3Q!sH$O4p+02>f!$ki&o!t+&!#dh,\O2S:ef?!#Z|~!#Z|9!#LG,!#C2D!#Z|i:4!#Bq$::!#Z|I3!#Ma&f!#CR+f!#Z|130!#Z|;33!#QK&30!#Z|&30!#Z|4=!x+$dO1Q:e!#Z|,>Q:fp!#bt$!#Z|a:;!#Z|U!uo$g!#Y8531p!#st$!#E:%!#Jzb:<!#Z|O:g!#Z|=!tj%C!#Z|6>!w+$f!#ZL-]O2O3!w+'!#Z|$?!#Z|'3!#T3%!sV-^O2S:h!$4a:!#Zt,:ip+02?!#O0?32!#Zt$:j!#Zt-34!yO$!%9v_!+:Z$!s$CS:k!#Z`+:k!#Z`58O1S:l!#Z`+:l!$4R2UO1S:m!#Z`+:m!#Z`,32Q26O2S:ng02log02n^g030Mp!#l`$b!~?$n!v7$!#Z`-33!s^&o!#Z`1:nO2S:p!xs$j!t:$!#Z`$!vh$Q:mQ26!#Z`/:mO2!#Z`63!#X7&qQ1WQ:n!#Z`y6!#Z`$r!#Z`W!uw$s!#VU/33!#Z`4:n!#Z`%t!s4$q!uO&uO2S:v!sJ-eO2S:wQ:u!#Z`CtQ:w!#Z`b:n!s%$p!#Z`/uQ:u!x7'u!#Z`ir!#Z`%x!#Z`Xs!v7&y!#Z`2!w1,O4Q:v!#Z`/^Q!#Z`4:i!#Z`-@!~VA3!#Z`:o!#Z`+35O5!~l$!#Z`~!#Z`~Q2UQ!{a+S:z!#=}Ar!#Z`Px!#Z`1!+0cH:!+0c&!#Z`7!}$$}!#Z`%}!#Z`1}!#Z`B~!yN&p+02Ep+02F!#Yz-:n!#E=,h!#Z`%;0eQ;0Q:=Q!#[F%34p!$d^%!$i[$!#Z`/33Q25!#Z`&;1eQ;1!#Z`034!u:%;2!#:O+`O2S;3!sF,5O2S;!t4$a!#Z`$;2!tg,;3O2O1Q;4!#Z`/!s}$Q3!#XM&!#Z`2!&_K$S;5!tl%!#G9$26!#G-82Q3sQ;!t3$3O3Q!tX&!#Z`235!u?&!$Sc,aO2S;7!sF,0O2S;8p+02cf@!u?$!%7O,;!%7O$;8!#Z`$!&~g%!s}$Q!#\y7;5!#\n/!u4:3!u4$6O1Q;7O3Q!tM&!#Z`236!u4&!%7O+2bO2S;:!sF+1}O2S;;p+02e!u4&!%7O,;!%7O$;;!#Z`$!%b^%!s}$Q!#\n7;5!#\n/!u4:4!u4$9O1Q;:O3Q!tM&!#Z`237!u4&!%7O+2cO2S;=!sF+1xO2S;>p+02g!u4&!%7O,;!%7O$;>!#Z`$`!u4&7!u4'x!u47!#\n,!u4:5!u4$<O1Q;=O3Q!tM&!#Z`238!u4&!%7O+2dO2S;@!sF+1wO2S;Ap+02i!u4&!%7O,;!%7O$;A!#Z`$n!u4&8!u4'w!u47!#\n,!u4:6!u4$?O1Q;@O3Q!tM&!#Z`239!u4&!#eY,!|j$C!sF+1rO2S;Dp+02k!u4&!#eY,;!#eY$;D!#Z`$!$2<%!s}$Q!#\n7;5!#\n/!u4:7!u4$BO1Q;CO3Q!tM&!#Z`23:!u4&!%7O,fO2S;F!sF+1qO2S;Gp+02m!u4&E!u4-F!u4%G!#Z`'H!u7&:!u7'q!u77!#\q,!u7:8!u7$EO1Q;FO3Q!tP&!#Z`23;!u7&!%8Z,gO2S;I!sF+1lO2S;Jp+02o!u7&H!u7-I!u7%J!#Z`'S!u7&;!u7'l!u77!#\q,!u7:9!u7$HO1Q;IO3Q!tP&!#Z`23<!u7&!%v=+2hO2S;L!sF+1kO2S;M!}H$!u7&!%v=,;!%v=$;M!#Z`'!#XO%!t$$Q!#\q7;5!#\q/!u7::!u7$KO1Q;LO3Q!tP&!#Z`23!x1%S;N!u7,iO2S;O!sF+1jO2S;P!{=$!u7&!'=h,;O!u7%P!#Z`'!$?D%!t$$Q!#\q7;5!#\q/!u7:;!u7$NO1Q;OO3Q!tP&!u7+!#Z`%3>!u7&Q!u7,!u#$R!sF+1!uG$S!tb$!u7&Q!u7-R!u7%SQ3ef;p+01!#41&>!u7'i!u77!#\q,!u7:<!u7$QO1Q;RO3Q!tP&!#\q'!#8,&?!u7&!$LN,!yI$U!#MP%?!#K#$;VQ1Wf@!#\q-=!t/$TO1Q;UO3Q!sH$!#\q$Of>!t+&@!t+&W!t+,!|`$Xf@!#\q~!#\q:r!#\qHx!#\qns!#\q%y!#\qJA!vR&Y!#Ec';Y!#\q2A!#\q<D!#S\'A!#\q'A!#\q4>!x+$WO1Q;X!#\q,?Q;Yp!#di$!#\qbz!#\qU!uo$Z!#[,6Bp!#qS$!#GK%!#M3b:!+HsP;Z!#\q>!tj$T!#\q6?!w+$Y!#\A-mO2O3!w+'!#\q$@!#\q+B!~-%!sV-nO2S;[!':g@2EO1S;\O1S;]!#[4';^p+02P!#QQ@!%H`$S;_!#]%/E!y_$!%BLn22O1!s$OS;`!#]B+;`!#]B5oO1S;a!#]B+;a!$8|24O1S;b!#]B+;b!#]B-CQ2:O2S;cg032<g033kg035!wj%!#]B%;c!vP$!#]B/D!s^&d!#]B1;cO2S;e!yD$_!t:$!#]B%CQ1dQ;bQ2:!#]B/;bO2!#]B7C!#6p%fQ1WQ;c!#]By:O2O3S;g!#]BW!uw$h!#Y70D!#]B4;c!#]B$;i!s4$f!uO&jO2S;k!sJ-eO2S;lQ;j!#]BB;iQ;l!#]Bb;c!s%$e!#]B-;jQ;!+Ml&;j!#]Bh;g!#]B$;m!#]BW;h!v7&n!#]B3D!#]B,;k!#]B/nQ!#]B4;^!#]B-Q!~oAD!#]B9;d!#]B,F!#]B$E!#]B~!#]B~Q2UQ!{a+S;o!sVA;g!#]BO!x^&!#]B';p!#]BG;qQ!#]B=!}$$r!#]B$;r!#]B0;r!#]BA;s!yN&p+02Vp+02W!#\\-;c!#Ef,[!#]B&teQ;tQ:|Q!#^$&E!s_$p+02X!#]B4DQ26!#]B'ueQ;u!#]B1E!u:&!%9L+30O2S;w!sF,6O2S;xp+031!#]B%!%9L,;!%9L$;x!#]B0EQ2:Q3e!#[/&!#]B1:!t_&y!tl%!#[?%:!#GW8!#]B$vO1Q;wO3Q!tX&!#]B3F!u?&z!u?,!vN${!sF,5O2S;|p+033fA!u?$z!u?-{!u?%|!#]B$!$-3%!s}$Q!#_[7;y!#_P/!u4:!#]B$zO1Q;{O3Q!tM&!#]B3G!u4&}!u4,2O2S;~!sF,0O2S<!x`$5!u4&}!u4-~!u4$<0!#]B$!#RN&G!u4'0!u47!#_P,!u4:!#]B$}O1Q;~O3Q!tM&!#]B3H!u4%<!#AU+33O2S<!y{'!%Fs%<3p+037!u4%<1!u4,<2!u4%3!#]B$c!u4&H!u4&!#_P5y!#_P/!u4:5Q3sQ<1O1Q<2O3Q!tM&!#]B3I!u4&4!u4,4O2S<!uT'I!#_P$<6p+039!u4&4!u4-!#z;$<6!#]B$r!u4&I!u4'x!u47!#_P,!u4:6!u4$4O1Q<5O3Q!tM&!#]B3J!u4&7!u4,5O2S<!#[T&J!#_P$<9p+03;!u4&7!u4-8!u4%9Q3ef6p+01!#e}&J!u7'w!u77!#_S,!u7:7!u7$7O1Q<8O3Q!tP&!#]E3K!u7&!'Gl+36O2S<!#W2&K!#_S$<<p+03=!u7&!'Gl,<!'Gl$<<!#]E'!&rR%!t$$Q!#_V8y!#_V/!u7:8!u7$:O1Q<;O3Q!tP&!#]E3L!u7&=!u7,7O2S<!#Ss&L!#_V$<?p+03?!u7&=!u7->!u7%?!#]E'!$sO%!t$$Q!#_V8y!#_V/!u7:9!u7$=O1Q<>O3Q!tP&!#]E3M!u7&!+6,+38O2S<A!sF+1lO2S<Bp+03A!u7&@!u7-!'n?$<B!#]E'e!u7&M!u7'l!u77!#_V,!u7::!u7$@O1Q<AO3Q!tP&!#]E3!zB%S<!+7;+39O2S<D!sF+1kO2S<Ep+03I!u7&C!u7-!'nO$<E!#]E'!%vZ%!t$$Q!#_V8y!#_V/!u7:;!u7$CO1Q<DO3Q!tP&!#]E3O!u7&!$LY+3!s6$G!sF+1jO2S<Hp+03K!u7&!$LY,<!$LY$<H!#]E&2!+<`%!t$$Q!#_V8y!#_V/!u7:<!u7$FO1Q<GO3Q!tP&!u7+!#]E&P!u7&!$L\+3;O2S<J!sF+1iO2S<K!tb$!u7&!$L\,<!$L\$<KQ3ef<p+02!$Nm%!t$$Q!#_V8y!#_V/!u7:=!u7$IO1Q<JO3Q!tP&!#_V'!}['Q!u7&!$L_+3<O2S<M!#Od%!++m%<NQ1WfA!#_V->!t/$LO1Q<MO3Q!sH$!#_V$af!'SG%3R!t+&!$KW+3=O2S<PfA!#_V~!#_V9!#Pl,!#GWD!#_Vi;h!#G>$;n!#_VJS!vR&Q!#Gw'<Q!#_V2S!#_V<V!#Up'S!#_V'S!#_V4?!x+$OO1Q<P!#_V,@Q<Qp!#gN$!#_Va;o!#_VU!uo$R!#]j6Tp!#ot$!#I_%!#OGb;p!#_VO<R!#_V>!tj$f!#_V6@!w+$Q!#^~,3>O2O3!w+'!#_V$!,%Q%!sq$!~-%!sV-?!sV$!$=F7!#_C+p+02b!#SO@!'y7$S<S!#_@/W!yI$!#_@`YO1!s$ES<!'KL'=Q<T!#_#2g!#^w+1g!sC$S<U!$=>,vO1S<V!#^z+<V!#^z-UQ2=O2S<Wg037Ig0398g03:g!v^$!#^z%<W!v2$!#^z/V!s^$!#^w1<WO2S<X!xe$S!t7$!#^w%UQ1dQ<VQ2=!#^w/<VO2!#^w7U!#69%YQ1WQ<W!#^wy!u7$S<!%z0W!vT%!%z003V!#^w4<W!#^w$<\!s4$!%z0%<]O2S<^!sJ-eO2S<_Q<!%z0C<\Q<!%z0c<!vt$<!%z0/<]Q<!%z0&<!%z0i<!%z0%<!%z0X<!%z0%<!%z03!w1,O4Q<^eO9Q1!#]O~!#]Ox!z9+S<!%x`A<!%x`P<!%x`1<!%x`H<!%x`>!{X%!%x`%<!%x`1<!%x`B<!%HQ$!$|d$hp+02i!#\i-<W!#C_+3uQ3ZQ1gO2S<gO2O1S<hO2S<ieQ<iQ;qQ!#^C&W!sm$p+02j!#]]4VQ2:!#]]&<jeQ<j!#]]1W!uH&kQ<g!s9,:O2S<lp+03B!#]P$<kQ<hQ<l!#]C0WQ2=Q3e!#Xz&!#]C1!'&r%<m!tR%!#Y2%=!#ED82Q3sQ<kO1Q<gO3Q!tK&!#]C3X!t}&n!t},X!#_O$<op+03DfB!t}$n!t}$!%x:%!'nW%!sc$!tw$!#_B3<m!#_7/!tr:3!tr$n!tr+!t@%!#]%3Y!tr&p!tr,Y!#_&$<qp+03F!tr&p!tr$q!#\g$!$a`%!sc$!tl$5!tr7!#^u,!tr:4!tr$p!tr+!t@%!#\g3Z!tr&r!tr,!%DF%<sp+03H!tr&r!tr$s!#\M$!$,a&Z!tr'0!tr7!#^[,!tr:!#\M$r!tr+!t@%!#\M3[!tr&t!tr,[!#^N%up+03J!tr&t!tr$u!#\3$!$k{%!sc$Q!#^A7<m!#^A/!tr:!#\3$t!tr+!t@%!#\33\!tr&v!tr,\!#^4%wp+03L!tr&v!tr$w!#[q'F!tu&\!tu'x!tu7!#^&,!tu:!#[q$v!tu+!tC%!#[q3]!tu&x!tu,]!#]u%yp+03N!tu&x!tu$y!#[W'!&S&%!sf$Q!#]h7<m!#]h/!tu:!#[W$x!tu+!tC%!#[W3^!tu&z!tu,^!#][%{p+03P!tu&z!tu${!#[='a!tu&^!tu'r!tu7!#]N,!tu:!#[=$z!tu+!tC%!#[=3_!tu&|!tu,!'sF%<}p+03R!tu&|!tu$}!#Z{'m!tu&_!tu'q!tu7!#]4,!tu:!#Z{$|!tu+!tC%!#Z{3`!tu&~!tu,`!#]#$=!#K<$!tu&~Q<hQ=0!#Za&!#XP'`!tu'l!tu7!#\r,!tu:!#Za$~!tu'!tC&!#Za3a!tu%=1!tu,a!#\e$=2p+03\!tu%=1!tu$2!#ZG'!#n#&a!tu'k!tu7!#\X,!tu:<Q3sQ=1!tu+!tC%!#ZG3b!tu&3!tu,b!#\K$=4p+03^!tu&3!tu$4!#Z,'!&0y%3!#;W%!#\>5<m!#\>/!tu:=!tu$3!tu+!tC%!tu+!#Z,&!wU%S=5!tu,!+O&$S=6!tU$!tu&5!tu$6Q3ef=p+02!#o_&c!tu'i!tu7!#[|,!tu:>!tu$5!tu+!tC%!#[|'!#Zv&!u^%S=7!tu$_!s9%1WO2S=8Q1WfB!#[o-?!sz$7!sz+8!#[o&34f!$LF&!t`%S=9Q<gfB!#[b~!#[b9<!&#hH<!&#hn<!&#h%<!&#hJ3f!vE&:!#F2'=:!#[b2f!#[b<i!#RX'f!#[b'f!#[b4@!ww$9!ww&!#[b'AQ=:!sS$!#[`a<!&#fCS=;Q!#[c4!up$<!#Yw0S==!#Gm$gp!#gb$!#Gh%!#M^b<!&#lP=<!#[f>!tj$9!#[f6A!w0$:!|%+:Q!'+u&BQ!#[Z'g!}d%!sJ&!%Mn:;\O1S=!-+0'p+035!#[X@h!#[X$=?!#[X/j!y?$!$qu_!-gN-S=@O1S=AO!#[^:=B!#[^+=B!#[^'!#[D'2c!#[<+2c!#[<-hQ1c!'+W$=CO2S=Dg03<Vg03>Eg03@4p!#hO$bQ11Q=!,xH$!#[D/iQ=C!#[D3=DO2S=E!xC$?!t?$!#[D%hQ1dQ2cQ=C!#[D/2cO2!#[D7!'fr%=FQ1WQ=D!#[Dx!u7%S=G!#[DV!vT%H!#W90i!#[D4=D!#[D$=I!s4$!,?\%=JO2S=K!sJ-eO2S=LQ=J!#[DB=IQ=L!#[Db=D!s%$E!#[D-=JQ=J!x7'J!#[Dh=G!#[D$=M!#[DW=H!v7&N!#[D3i!#[D,=K!#[D~!#[D}!z9+S=O!sVA=G!#[DO!w6&!#[D'=P!#[DG=QQ!#[D<!{X%R!#[D$=R!#[D0=R!#[DA=S!w~&p+03;p+03<!#ZP-=DQ<hO2S=TeQ=TQ<dQ!#[u&j!sR$p+03=!#[%4iQ2=!#[%&=UeQ=U!#[%1j!u,&V!#DA+j!#;S%WQ1g!#[#$=VQ<hQ=W!#[#0jQ=CQ3e!#UF&!#[#0!sA$O2S=!#Z3$!#DR%=C!#DG82Q3sQ=V!#:H'W!#:H$!#Z}0k!ty&Y!ty,k!#\|$=Zp+03VfC!t{$Y!t{$!%|h%D!t{&k!t{'!#\|3=X!#\q-!tp;3!tp$Y!tp+!t@%!#Z}3l!tr&[!tr,!$g`$S=\p+03X!tr&[!tr$\!#Z}$!&Qi%!sc$!tl$6!tr7!#\q+!tr;4!tr$[!tr+!t@%!#Z}3!wM%S=]!tr,!%=r%=^p+03Z!tr&]!tr$^!#Z}$i!tr&m!tr'5!tr7!#\q+!tr;5!tr$]!tr+!t@%!#Z}3n!tr&_!tr,n!#\q$=`p+03\!tr&_!tr$`!#Z}$z!tr&n!tr'0!tr7!#\q+!tr;6!tr$_!tr+!t@%!#Z}3o!tr&a!tr,o!#\q$=!s3$^!tr&a!tr$b!#Z}'!#O[&o!tu&!#\t4=X!#\t-!tu;7!tu$a!tu+!tC%!#Z}24!#<y&c!tu+4!'BF%=dp+03`!tu&c!tu$d!#Z}'!$5E%!sf$Q!#\t7=X!#\t-!tu;8!tu$c!tu+!tC%!#Z}24!#?U$S=e!tu,!'Nd%=fp+03b!tu&e!tu$f!#Z}'h!tu&1!tu'w!tu7!#\t+!tu;9!tu$e!tu+!tC%!#Z}24!#85&g!tu,!+8#%=hp+03d!tu&g!tu$h!#Z}&25!tu&2!tu'r!tu7!#\t+!tu;:!tu$g!tu+!tC%!#Z}243!tu&i!tu,3!#\t$=jp+03f!tu&i!tu$j!#Z}'!$?L%!sf$Q!#\t7=X!#\t-!tu;;!tu$i!tu+!tC%!#Z}244!tu&!#mw+44!#\t%lp+03h!tu&k!tu$l!#Z}'!%Nz%!sf$Q!#\t7=X!#\t-!tu;!#Z}$!#mo'!tC&!#Z}24!#6q$S=m!tu,!$r6$S=n!|1$!tu&m!tu$n!#Z}'!+2G%!sf$Q!#\t7=X!#\t-!tu;!#Z}$m!tu+!tC%!#Z}246!tu&o!tu,6!#\t%p!z:$!tu&o!tu$p!#Z}'_!tu&6!tu'j!tu7!#\t+!tu;!#Z}$o!tu+!tC%!tu+!#Z}%47!tu&q!tu,7!#\t%r!tU$!tu&q!tu$rQ3ef!%$^$!tu&7!tu'i!tu7!#\t+!tu;!#[x$q!tu+!tC%!#\t'!#[{%48!tu&s!#\t'4!'SF%=tQ1WfC!#\t-!#W{$s!sz+t!#\t'Hf!$C7%49!sw&uQ<gfC!#\t~!#\t9!#O/,!#GBD!#\ti=H!#G%$=N!#\tI4:!vE&v!#Gb+v!#\t14:!#\t;4=!#T0&4:!#\t&4:!#\t4!#Xj$u!ww&!#\t'BQ=v!#\tf=O!$9VT!um%w!#[&54;p+03N!#\nk=P!#\nPw!#\n=!tj%M!#\n6B!w&$!#t-'!vx$!#\n$CQ!#\n&4!#5L%!sJ&!$9@7!#\f0I!#\f?4<!#\f%x!#\f-4>!y1$!$9@M!#\B>y!#\B,y!#\B41OQ1|O1S=z!#\J+=z!#\J,4<Q1cQ8TO1S={O2S=|g03Acg03CRg03EAp!#ec$!#\J$|!uZ$!#\J-4=Q={!#\J4|O2S=}!ww$x!t?$!#\J$!v0$Q=zQ=!,mp&!#\J$=zO2!#\J64<!#5<%~Q1WQ=|!#\Jy!u7$S>0!#\JW{O2S>1!#X?/4=!#\J5|!#\J$>2!s4$!-=<%>3O2S>4!sJ-eO2S>5Q>3!#\JB>2Q>5!#\Jc|!s%$}!#\J->3Q>3!we&>3!#\Jh>0!#\J$>6!#\JW>!-Z-%>7!#\J2!w1,O4Q>4!#\J~!#\J}!z9+S>8!sVA>0!#\JO!w6&!#\J'>9!#\JG>:Q!#\J=!{X$;!#\J$>;!#\J0>;!#\JA><!w~&p+03Op+03P!#\J/|!#\J$>=eQ>=Q=QQ!#\{%4>!sR$p+03Q!#\J34!#It$!y;&>eQ>>!#\J04>!u,&?!#Co+>!#;+$>@!#\J'>?Q<hQ>@!#\J/!sa$Q3e!#Tw&!#\J1!,3h%>A!tP%!#D$$={!#Cu82Q3sQ>?!#9X&!tI$!#\J24?!ty&B!ty,?!#^E$>CQ1gfD!ty$B!ty$C!#\H$!&M3%!sa$!ts$!#^E3>A!#^:/!tn:3!tn$B!tn+C!tn/!#\F%4@!tn&D!tn,@!#^:$>Ep+03k!tp&D!tp$E!#\F$Y!tp&@!tp':!tp7!#^:,!tp:4!tp$D!tp+!t@%!#\F24A!tr&F!tr,!%6\%>Gp+03m!tr&F!tr$G!#\F$!'+a%!sc$!tl$6!tr7!#^:,!tr:5!tr$F!tr+!t@%!#\F24B!tr&H!tr,B!#^:$>Ip+03o!tr&H!tr$I!#\F$~!tr&B!tr'5!tr7!#^:,!tr:6!tr$H!tr+!t@%!#\F24C!tr&J!tr,C!#^:$>Kp+041!tr&J!tr$K!#\F'P!tu&C!tu'0!tu7!#^=,!tu:7!tu$J!tu+!tC%!#\F3D!tu&L!tu,D!#^=$>Mp+043!tu&L!tu$M!#\F'!%Qj%!sf$Q!#^=7>A!#^=/!tu:8!tu$L!tu+!tC%!#\F3!wU%S>N!tu,!&0a$S>Op+045!tu&N!tu$O!#\F'!$h:%!sf$Q!#^=7>A!#^=/!tu:9!tu$N!tu+!tC%!#\F3F!tu&P!tu,F!#^=$>Qp+047!tu&P!tu$Q!#\F'!'lS%!sf$Q!#^=7>A!#^=/!tu::!tu$P!tu+!tC%!#\F3G!tu&R!tu,G!#^=$>Sp+049!tu&R!tu$S!#\F'J!tu&G!tu'r!tu7!#^=,!tu:;!tu$R!tu+!tC%!#\F3H!tu&T!tu,H!#^=$>Up+04;!tu&T!tu$U!#\F'!#ZO&H!tu'q!tu7!#^=,!tu:<!tu$T!tu+!tC%!#\F3I!tu&!#q3+4I!#^=$>Wp+04=!tu&V!tu$W!#\F'!$?y%!sf$Q!#^=7>A!#^=/!tu:=!tu$!#q,'!tC&!#\F3J!tu&X!tu,!-'R%>Yp+04E!tu&X!tu$Y!#\F'k!tu&J!tu'k!tu7!#^=,!tu:>!tu$X!tu+!tC%!#\F3K!tu&Z!tu,K!#^=$>[p+04G!tu&Z!tu$[!#\F&34!tu&K!tu'j!tu7!#^=,!tu:?!tu$Z!tu+!tC%!tu+!#\F&L!tu&\!tu,L!#^=$>]!tU$!tu&\!tu$]Q3ef?p+03!+K+%!sf$Q!#^=7>A!#^=/!tu:@!tu$\!tu+!tC%!#^='!#]D&M!tu&^!#^=+!-aC%>_Q1WfD!#^=-A!sz$^!sz+_!#^=']f!,C7%4!#4&$S>`Q<gfD!#^=~!#^=9!#Pz,!#I5D!#^=i>1!#Ht$>7!#^=JO!vE&a!#IU+a!#^=2O!#^=<R!#U{'O!#^='O!#^=4B!ww$`!ww&O!#^=&CQ>a!#^=f>8!#^=U!um$b!#\Q6Pp+03c!#^=k>9!#^=O>b!#^=>!tj$b!#^=6C!w&$!#wF'!vx$!#^=$DQ!#^='P!}^%!sJ&!$<,7!/lX+p+03^!#^=@!'B[$S>c!#^=/S!y1$!$;}NPQ=!/B:=S>d!#^B+>d!#^B8~O1S>!-rE'FQ>e!#^B-QQ1cQ9?O1S>fO2S>gg03G0g03H_g03JNp+04;!#^B%>!zP%!#^B/RQ>f!#^B3>gO2S>h!w|$c!t?$!#^B%QQ1dQ>eQ>fQ!#^B->eO2!#^B7!%#?%>iQ1WQ>g!#^Bx!u7%S>j!#^BV!vT%k!#Z70R!#^B4>g!#^B%l!s4$i!uO&mO2S>n!sJ-eO2S>oQ>m!#^BClQ>o!#^Bb>g!s%$h!#^B/mQ>m!x7'm!#^Bij!#^B%p!#^BX!+D1%>q!#^B3R!#^B-n!#^B~!#^B~!z9'S>r!#;\Aj!#^BPp!#^B1s!#^BFQ!#^?<!{U%tO!#^?$t!#^?1t!#^?@!wx&p+03dp+03e!#]c->g!#^<%ueQ>uQ>:Q!#^m&S!sR$p+03f!#^<4RQ={!#^<'veQ>v!#^<1S!u&&w!#Cn+S!#;'%x!#^<+wQ<hQ>!%M~0!sa$Q3e!#Tv&!#^<0!sA$O2S>!#ZO$!#D#%>f!#Ct8!#^<$w!#9{'x!#^<6T!ty&!$dI+4T!#`7%{Q1gfE!ty$z!ty${!#^<$!$h2%!sa$Q!#`77>y!#`+-!tn;!#^<$!$dD'!t>$!#^<3U!tn&!$dB+4!%&3%>}!tn,|!tn$}!#^:$[!tn&U!tn&!#`+5y!#`+-!tn;!#^:$!$d='!t>$!#^83V!tn&!$d;+4!$ur$S?!y_$A!tp&~Q<hQ?0!#^8$!#V_&V!tp':!tp7!#`++!tp;!#^8$!$d8'!t@&!#^83W!tr%?1!tr,!&0Z$S?2p+04C!tr%?1!tr$2Q3ef5p+01!$u6%!sf$!to$6!tu7!#`/+!tu;6Q3sQ?1!tu+!tC%!#^;3!y@%S?!$d8+4!$>V$S?4p+04E!tu&3!tu$4!#^;'!$u9%!sf$!to$5!tu7!#`2+!tu;7!tu$!$d8'!tC&!#^;3Y!tu&!$d8+4!'<g%?6p+04G!tu&5!tu$6!#^;'!$u<%!sf$!to$0!tu7!#`2+!tu;8!tu$!$d8'!tC&!#^;3Z!tu&7!tu,Z!#`2$?8p+04I!tu&7!tu$8!#^;&26!tu&Z!tu&!#`25!%TZ/!tu;9!tu$!$e3'!tC&!#^;3[!tu&9!tu,[!#`2$?:p+04K!tu&9!tu$:!#^;'!#kI&[!tu'x!tu7!#`2+!tu;:!tu$!$b1&Q!tC&!#^;3\!tu&;!tu,\!#`2$?<p+04M!tu&;!tu$<!#^;'!$iu%!sf$Q!#`28!%T%/!tu;;!tu$;!tu+!tC%!#^;3]!tu&=!tu,]!#`2$?>p+04O!tu&=!tu$>!#^;'!#eo&]!tu'r!tu7!#`2+!tu;<!tu$=!tu+!tC%!#^;3^!tu&!#r|,!,m3%?@p+04Q!tu&?!tu$@!#^;'!#mH&^!tu'q!tu7!#`2+!tu;=!tu$!#rv'!tC&!#^;3_!tu&A!tu,_!#`2$?Bp+04S!tu&A!tu$B!#^;&37!tu&_!tu'l!tu7!#`2+!tu;>!tu$A!tu+!tC%!#^;3`!tu&C!tu,`!#`2$?Dp+04[!tu&C!tu$D!#^;'!$C7&`!tu'k!tu7!#`2+!tu;?!tu$C!tu+!tC%!#^;3a!tu&E!tu,a!#`2$?Fp+04]!tu&E!tu$F!#^;'!#gf&a!tu'j!tu7!#`2+!tu;@!tu$E!tu+!tC%!tu+!#^;&b!tu&G!tu,b!#`2$?H!tU$!tu&G!tu$HQ3ef@p+03R!tu&!#C+%!#`26!%R=/!tu;A!tu$G!tu+!tC%!#`2'!#_9&!yL%S?I!tu$_!s9%1WO2S?JQ1WfE!#`2-B!sz$I!sz+J!#`2&43f!&@Q%!vW&S?KQ<gfE!#`2~!#`2:j!#`2Hp!#`2n!-EU%>q!#`2J!x#%S?!,w7+?!,w724e!#`2<h!#Wk'e!#`2'e!#`24C!ww$K!ww&O!#`2&DQ?L!#`2gr!#`2T!um%!,w564fp+049!#`2ls!#`2O?!,w8>!tj%8!#`26D!w&$!#y;'!vx$!#`2$EQ!#`2'f!}^%!sJ&4Cp+047!%}w$44!#_u@g!#_u$?N!#_u%S?OO2S?Pf0!#]q%1D!sl%?O!s`'O3S?Q!sA$!#^-/!$uf$!#^-1?NO2!sN%Q1!%~V$1g03L=S?R!sx/2f0Q2l!t7%!s:+i2?1en10112:00021012?00Q?NO3e!s{&?Q!s5&2lQ?P!sb,S?SQ2n!u05O6!t\2Q?RQ1a!tW0?S!tCB1D!t:$!s\,3!tS'!vP4<O3S?T!vK-!wu$!vC'S?U!&'2'4eQ?!-d|%!s4$O2!v0,<O2S?Vp+03`!u78!t8%!u2$V!u25!su%!vQ,T!s7+!vS&!t,$W!vN0<!vI>!t8&W!t8D!vF,<O3!tC,!vC4mO3S?X!vC2!070'S?Y!vC,dQ?Y!vC,d!vC/mO2S?Zp+03a!vC<m!u1%Z!u19d!vC-X!s7+!vC&!t,$[!vC0m!vC>!t8&[!t8D!vC,m!vC%d!vC82!},$\!vC2b!vC,]!vC,aQ?]!vC,a!vC-2!|%$^p+03d!vC;2!{l&^!u19a!vC-\!s7+!vC%!t,%_!vC/2!}'>!t8'_!t8D!vC+21!vC%a!y`9RO3S?`!vC2!0?r'S?a!vC,`Q?a!vC,`!y`/RO2S?b!#_n$!y`;R!u1%b!u19`!vC-`!s7+!y`&!t,$c!y`0R!y`>!t8&c!t8D!y`,R!vC%`!y`97O3S?d!vC2`!vC,e!vC,_Q?e!vC,_!y`/7O2S?f!#bZ$!y`;7!u1%f!u19_!vC-d!s7+!y`&!t,$g!y`07!y`>!t8&g!t8D!y`,7!vC%_!y`9tO3S?h!vC2!0G\'S?i!vC,^Q?i!vC,^!y`/tO2S?jp+03g!y`<t!u1%j!u19^!vC-h!s7+!y`&!t,$k!y`0t!y`>!t8&k!t8D!y`,t!vC%^!y`9}O3S?l!vC2^!vC,m!vC,]Q?m!vC,]!y`/}O2S?np+03h!y`<}!u1%n!u19]!vC-l!s7+!y`&!t,$o!y`0}!y`>!t8&o!t8D!y`,}!vC%]!y`9>O3S?p!vC2!0O>'S?q!vC,\Q?q!vC,\!y`/>O2S?rp+03i!y`<>!u1%r!u19\!vC-p!s7+!y`&!t,$s!y`0>!y`>!t8&s!t8D!y`,>!vC%\O3ef2!#K1+jf0Q?Np!#E`$!#K#$S?teQ!s&-f3!#P2$!#{B'gQ1!0ux&S?ueQ!s&-f!0pC&0!#F^+i!#L/$fO4S?veQ!s&-f5!sT5j!sT%cO4S?weQ!s&-f6!sT5k!sT%bO4S?xeQ!s&-f7!sT5l!sT%[O4S?yeQ!s&-f8!sT5q!sT%ZO4S?zeQ!s&-f9!sT5r!sT%YO4S?{eQ!s&-f:!sT5w!sT%XO4S?|eQ!s&-f;!sT5x!sT%!w6$}eQ!s&-f<!sT5}!sT%VO4S?~eQ!s&-f=!sT420!sT%UO4S@0eQ!s&-f>!sT55!sT%TO4S@1eQ!s&-f?!sT56!sT%SO4S@2eQ!s&-f@!sT5:!sT%RO4S@3eQ!s&-g03M`!1%&%!sX/=O2S@4Q=;Q!%G-%4hp+04;!#Ps'!~l%!0eq+b!#MB'2!0v`&?O1S@5O2f!0f3,!#}>b!$#]D<Z!$'i%@5O2O3Q2!0ff,!%HIR@5O2!0kQ5!v,+!%J5+!0g<%f!-l4&!vg'=CO2!s6$!wY$!w%$gO!t<%7S@6fBQ1bQ@!/MW%!$/V$g!#v/%!%D>'<m!$/N%!t%2{O2Q@6fC!si&2>!si12>Q!$g]-!s8$O2!sq8>f!sq%1!sq&9!sq29>Q!$14-!s8$!sq'O9OKi2@2M!0j?$@i2A3H15!s3$Ai2B3HAG!s3$Bi2C2W!0t-$Ci2D1H!s1$Di2E2H!sc%Ei2F2H!$'c$Fi2G2H!v~%Gi2H2H!wq%Hi2I2H4!s2$Ii2J2H!t:%Ji2K2H6!s2$Ki2L2H7!s2$Li2M2H8!s2$Mi2N2H9!s2$Ni2O3H1!tG%Oi2P3H1!tH%Pi2Q3H1!tI%Qi2R3H1!tJ%Ri2S3H1!tK%Si2T5ZRg!s5&Ti2U3ZRs!s3$UOCi2V2M!sw%V!sV%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!vH%!v7%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri2W!td$!u$%W!s+$UO!t?%@!sI%!s+$!tW~i2X!tQ$!v`%X!s+$!tQ'!v&%!tz%!tQxi2Y!tK$!wA%Y!s+$!uv1!tt%!tKri2Z!tE$!yf%Z!s+$U!#@s$2PQ1uO2p+02OO6!u~0!u&%!tYli2[4ZRg!{G%[!s+$!tR'?Q2o!tR%=!tR+!v,%!u7%!tRfi2\4ZRg!|y%\!tL/1oQ28!tL$1l!ux2M!tLei2]4ZRg!~M%]!tF0`Q2!#>|$1\!ul2L!tF_i2^4ZRg!#3s$^!t@0RQ1S!t@%M!u`2K!t@Yi2_4ZRg!#5;$_!t:0EQ2AO2f~!uQ2J!t7Si2`4ZRg!#4v$`!t1+fxQ22O2fq!u?2I!t-Mi2a4ZRg!#4:$a!t$,mQ2wO2fe!u02H!t$Gi2b4ZRg!#3c$b!sz,cQ1oO2fZ!t|2G!szAi2c4ZRg!#34$c!st,ZQ2zO2fP!tp2F!st;i2d4ZRg!~]%d!sn,RQ1nO2fA!td2E!sn5i2e3ZRg!s3$e!sg,KQ1yO2f9!tW2D!sg4!sT$FQ1!0i%&f1O6OC!s;&!#g'+O6OAi2f3LS!#5^$fi2g3LRA!s3$gi2h3LG!s@%hi2i3LT!s3%ii2j2L!~:%ji2k2L!#3l$ki2l3L!#5M%li2m3L!#6y%mi2n3L!#8S%ni2o3L!#:3%oi2p3L!#;~%pi2q3L!#>o%qi2r3L1!t5%ri2s3L1!t6%si2t3L2!t6%ti2u3L2!t6%ui2v3L!#CU%vi2w3L!#C\%wi2x3L2!t6%xi2y3L2!t6%yi2z3L2!}w%zi2{3L2!#3F${i2|1!#;h$|!s+$Bi2}3HST!s3$}!&mI/3;Q2GfefdO2fcfbO5faO3ei2~1KpB012~!s+$Ci304Hsp2pB0130i313Hsp!s3$!0K1${!s+$!14W$!0\]$!0]/$w!s+$v!s+$u!s+$t!s+$s!s+$r!s+$q!s+$!st$2o!s+$!0[h$!0[y$l!s+$k!s+$j!s+$i!s+$h!s+$g!s+$fi322H!s8$32i333v27!s3$3i343v26!s3$4i353v!#wp$35i363v!#G[$36i373v23!s3$7i383v2!ua%8i393v2!u[$39i3:3v20!s3$:i3;3v19!s3$;i3<3v18!s3$<i3=3v1!t6%=i3>3v1!t6%>i3?3v1!t6%?i3@3v1!t6%@i3A3v1!t6%Ai3B3v1!t6%Bi3C2v!t5%Ci3D2v!t4%Di3E2v!t3%Ei3F2v!t2%Fi3G2v!so%Gi3H2!wn&Hi3I1T!s1$Ii3J2MD!s2$JpB0128i3K1!w0$3Ki3L2Rb!s2$Lo").
Qed.
End Prologue.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition pregs (p lens_ofs codes pb sp vgp vtp tyv : Z) (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp /\
  zget_l R l kA0 = tyv /\ zget_l R l kA1 = p + 168 + 2 * lens_ofs /\ zget_l R l kA2 = codes /\
  zget_l R l kA3 = p + 160 /\ zget_l R l kA4 = pb /\ zget_l R l kA5 = p + 808.

Ltac open_pregs H := unfold pregs in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in let d := fresh "LA0" in
  let e := fresh "LA1" in let f := fresh "LA2" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in dand H as (a & b & c & d & e & f & g & h & i).
(* [comment removed for export] *)
Ltac clear_regs := repeat match goal with H : zget _ _ = _ |- _ => clear H | H : zget_l _ _ _ = _ |- _ => clear H end.
Ltac close_pregs := unfold pregs; split_conj; zreg.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S7IT.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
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
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (sp - 192) 192 ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 168) 320 lf ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (cnt i) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp - 192) 192 ->
     mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M' (p + 168) 320 lf ->
     mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -136) 16 (cnt codes) ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95916 (zupd R' []) M' MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95884 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#+8Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01f0S10g03OWQ10g000]S11g0000S12Q11O1g001;S13g001[g002;S14Q11O2S15O1S16g002`S17g004>S18g0054S19g03P8S1:g03PRS1;g00gES1<p,5codesf5O2O1S1=f6O2g01kWS1>g00]AS1?g00j^S1@!sB&l2S1Af6!sa'O2O2S1Bg006SS1Cg006mS1Dg007OS1Eg0082S1Fg008PS1GQ!s%1g0095S1HO1O1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1O!ux$9Zf3!s/$:QS1PQ1OO1O3S1Qg03Q2S1Rp,1pp,8lens_ofs!tu'p,2pbp,2spp,3vg!s+$tpg03R_S1Sp,2tyO1f7f6O:S1TQ1CQ!wC$;3S1Uf8f7g03T?O3g00hBS1VQ!s%$p,1pg00]]S1W!uI/^;S1X!s4$!s+%!uU&YO1S1ZO1!s$'S1[O2S1\g03U^S1]Q!sl&!sU&^!u=-!w+%_Q1]Q1^f9O2S1`O2O3S1a!tz%Q1Uf9f8g03V;O3!tm$!sT&!wo1bO3S1c!sZ,:f9g03WZS1d!s]$!vA$g00h_S1e!wp-XQ!w_%fO1S1g!u6'hO2S1iO3S1jg00^`S1kg00`Ag00a:g00bgp,4RCa!z{%dG!s4/ef!s4+O4S1lf9Q1<!tM$Q!vl-!tQ1!v8&mO1S1nO1S1o!tX'pO1S1qO2S1rQ1qO4S1sg00l^S1tQ1^Q1lf:Q1\!t$7!wW+S1u!s,%vp,2lfO6S1wQ!se+;Q1i!se$!zY$xg03Y9S1y!y=$3ZgS1z!s\$!wz-f>O3O2O6S1{Q!}x&Q17Q!zaRQ!z\,1g00gbS1|Q!~M%}O:S1~!x:,2Q1}Q!x6%i!zi$i=S20Q1lf@f2!u5$!xM%Q!xH3mO1S2!u|'22O1S23O2S24Q1@Q1@O7Q1kQ1lf3Q!v|'25!v8,4!vw$!vS+26!sA,5!tD$xQ!vF$Q!vA5!zZ+!vG%27g00n@S28Q1lg00ocS29Q1l!w}-XQ!|h0X!s;4XQ!|v$2:!|v,!uM%;!s,%<O1S2=!s='g011CS2>f7Q1}O2f6fCO5fBO3pB1000!s+Ai202M'pB1120i212R!s2%1S2?Q!u9$Q!u4<GQ2;O1S2@!tr1AQ2>f?f>O2f=f<O5f;O3S2B!t[G!tyC21T!tl$2i232MD!s2$3i241M!s1$4i251l!s1$5i262Rb!s2$6i271i!s1$7S2Ci284fuelpB0128!xB$!{?'6!{B$8Q19Q1:Q1=g01`NS2DO2Q1BQ1QQ1TQ1aQ1cQ1jQ1sQ1wQ1{Q2?g03\SQ2Bg03]2S2E!sd$;Q!#::,@O2S2FO1S2GQ!sv%?g03]YS2HQ1@Q2FO2Q1!sK$Ig01b[S2JQ10!tk$:g01b;S2K!sZ%^6S2LQ2GQ11Q!sc$f0O2i291x!uG$9S2MQ2F!y+$eKS2N!sj$!sp%1!tc$1f0!sP%Q2KQ2Mg03^XS2OQ2FQ2Fg01>4S2P!t+$FO2O<Q2D!tp$!s9$1@O2O<f:O4Q2Ig03_ES2Q!|o$!ua,AO2S2RO2g021=S2SQ1>Q1A!sj$RO2!~H&!um&RO2S2TQ2RO3O2!sO$?Q2R!t5$!sO'TQ1@!|i$2!s[&!t9-B!s=$11p-0!s%%!u]'1g01TkS2Ug014KS2Vg03_gS2Wg03`SS2X!#5I$a<S2Y!t4$DO2S2ZQ!s?+eS2[!s1%b!v`%e!#7_$2S2\Q!sZ$g01_oS2]Q2]Q2D!{a%^O2S2_O3S2`!sK%!sC+2S2aO3O3g03boS2bO2Q1|Q2VO1O3Q13!s0$g03c[S2c!t'%57S2dQ11f2O2S2ef1Q!s5%3O2S2fO4S2gg015US2h!#B7%163S2ig016WS2j!s;'7BS2kg017aS2lQ2lg018AS2mg0205S2nQ!sQ&Q2kQ!sG$Q2mg01jLS2o!sB:8aS2p!sB:9ES2q!u8%:0S2r!yL'S2sg01k0S2tg01`mS2u!sL%;:S2v!sL$G!w%+wQ!s9&HO2S2xO3S2yO4g01;]S2zO7Q!tM9Q!tH$!sb'X!su+{g03d9S2|Q2yO4Q2zO7O7Q!uU9!t%Byg01:SS2}Q2s!sq&g020YS2~!s]7f5O6S30!t>$1PQ2lO1Q2i!tFV{Q!tA/!srD!uQ:!tr96O6S31!tOBxQ2tQ2w!tO&S32!tT/!s~97O6S33O8O8O8g01<`!sL,mO2S34g01=Bf0f2Q2Pg01>NS35g01>nS36!~_%!s6$?Nf0f2O2Q36O3dg01@:!yl%f1O3O4S37i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x2!s4$>i2?4__x3!s4$?i2@4__p!sP%@i2A4__p!sP%Ai2B4__p!sP%B!#414Q!#5Q-1<f1f0O2S38!#51&f2Q38!#5N,38!|7$f!#5B$1?f3!#5^%>f6Q1Af!s@&f8!#;f712=!s+$>!s+$?!s+$@!s+$A!s+$Bf0g03d`S39Q1?Q1@fD!tW+!}X$3S3:f1!#6Y'Df2f3f=O9i2C7__arith!v\$Ci2D2z2!s2$Di2E2H!s2%Ei2F6Hfuel0!s6$FO2i2G1K!v=$Gi2H4Hcnt!s4$Hi2I5Hlens!s5$Ii2J2Wf!s2$Ji2K3LA7!s3$Ki2L3LA6!s3$Li2M3LT!#:Z$Mi2N2HP!s2$Ni2O2Hh!s2$Oi2P2Hi!s2$Pi2Q5H!#>$'Q!s+$!x&%!wz%4!s+$5!s+$!t2%7Q10Q2!#Ea$!#>R:Q2]f7O1!#>QBp,1Cg03e=S3;p,2ty!#De:p,2nxp,4bitsp,2cfp,2wf!#H,$!#Gr,retQ1qp,2zcO>Q!szt!#Cr/!#CI$Af@O2f?f>O5f=O3f!{@%>!yT&!{2$<Q1A!yn$fjS3=!zv%!sG&!ti$f1!vG%A!s4+!#M,9!s%/M!#Fs0O1O1S3>O1S3?O1S3@O2O2!{]-7!te&!t[,hLS3A!t[3c!t[0c!t[K!s%43?!tm5!t{3BO1!tsDio!tp3w!tp0!s4%Q!ue7!sV%!#S],!s9$V!#KY62Q3=!sF&@!s;-1?!s3'!uy7XQ1IO1S3CO1S3D!uO/EO2!u?1!#TF/3F!t#$2lf!t\1f1O2O1S3G!t;$X!s%'!#Rf$3HO1S3!t>$J!u_'i2R1s!ud$RQ!|T$kQS3K!{X$g03mHO3!vV%!u;0XQ!u#%L!vb%>!#52$!{k&Q1WQ!t8%MO3Q11Q!tz$Q3GQ3M!v}0R!w5,Q1CQ!tD,o?O3!tA3!t9$!sS'?!s9$HO!tA'!w,&!tM%3J!wL,2nx!wy,2nxg0416!#R}%O2Q3AO2Q2S!u5'2pb!#ZC'42nO2O3!sA84SO2!#9C$!#[<$469S3Np,1pQ1!t>$@O3!#:&$p,1p!tO,!sc$6YO2S3O!#3d$!tj,zcQ1qO2p,2s!sX+g048!ua%MO1S3PO2S3Q!s_,!#XJ>!s%=!|@$!s$>S3RO1S3S!uU'Q3N!t7&!uQ+2S!x?$Og049d!t{%3Q!ua%!v3-;J!#5M&!#V<$!zB$O2!s;%!ym'!vB$!s7$!}B%!sW%!#31T1GQ3R!uOA!s$%S3TO2O2g04;hg04=MS3Ug04?0S3V!#Xh+rfqg00<US3W!#]|+!u?$pO1O2S3XO3S3YO1Q3UQ!s_5?SS3ZO3!#Z5$O3!sM;A2S3[!sM%t!sM>EOS3\O3!#Zw+!sQ=FnS3]O3Q1_!sJ=HMS3^O3!#YA,!sO:IlS3_!uu&1!z#%u!ut%`!s[=KKS3aO3!|@$!sL%!sI4LjS3b!s~1!x5+!#Z5'n!x#22S3cO3!#8;$!s$/!#<;5rfqO2fpfoO5fnO3fjQ3Y!tR,sfrQ!wc/!s@,tfsQ!wV/!s@,uftQ!wI3!sD,vfuQ!w<+!s=,wfvQ!w/1!sB,xfwQ!vz$3`!s=/yfxQ!v\-!s?,zfyQ!vR$3cO3fJf|!s>$1!#R6&!#R4&Q2cQ11Q2ef1g01C[S3dQ11O1O4S3eQ!#Qs%!#L7R!#Kq?sQ2}Q2x!#Kq'fQ32O7S3g!#Kw'3gO8Q34Q37!#JP$!#JD$!#J;$pB012=!s+$>!uH'!#;6'f1!#=L/f!xr$hQ1Af!#TV$3iO2S3j!#Hd4!#;q+f}fvO3!#Gq$!#61&!#;x3|O2O1Q3JO2fR!sA2}O2S3k!th'1Q2UQ2VQ2W!#Wb$!#Vu,]Q2^O1S3lO1S3mO2S3n!sJ'aQ2ZO3S3oO3Q2bO2!sk93lO2S3p!s:'_!s[$O3S3qQ!#Wg0O!#Wi'Q2g!xAD!x&>g01<=S3rQ!#Q$%{O3!x:$!#VD$vO2S3!#RaJ3f!#S'Z!yrF!#Re+t!sVBwQ2tQ2{!sV+u!u0/!tO\!v@,wO3S3v!v2'!sa@3vQ2tQ!v_+O7!#TH$!{nG!s+$?S3w!z5,1?Q1V!#TF%1vO2Q3h!{},3O2Q1Af3f4O2S3x!|@-Q1V!s='y!sK$Q3y!sf$!#Bd,!#R5=S3z!|X-~!{~/OfPfwO6!|g,!#KO-Q3kO1S3{!tA&{!#G~%Q!~;0Q1x!#FF$|g04@S!#Ms3+01Af1!#U9&!#5<2dQ11!~n%}!#5+Y3f!#Y@:3O6O7S3~!#4o+f!x#H@S4!#W9'>Q3<!tn$41Q3h!w#4@S42f0Q1Ap+01B!#IN+!s5$fz!#4`&!#X/+!#392_Q3oO3S43!~{2S44!vC+!#8?E!|\C!~l'3EO2S45!|g'46!#^Rp4O6S47!#9/$48!t&,!#^bE!tm%@O2!|w'!|sO@!#\0,?f!u]'9Q1>f3Q3iO2S4:Q1Af2!t0$!|;@@f!#K\$@!x1$O2!#Us'!x@$PfzO5!|;&6!}U-!#u;:+01AO3f!x?$;!#H-$4;!s<%2O2!#^60!y013pQ43O!y,3!#9$N!|==!wUC!#7R-4<!#e[g!z2+!z/Z30Q!#8Td!#;W$eQ3>O1S4=O2!#A%/!zeM1W!si&>!zm,!#8fS!zw4!#6S'?!#Ah+?f3!{3$Q1>f5Q3xO2S4?!z6&4=!#9$'Q!tX$!#8ZG!{K5C!{K1C!{4@CO3f3O3f1fQf{O!u_%Ci2S1H!s1$Si2T2_H!uR$Ti2U1j!s1$U!{8$|!u/+Q!{s%AQ4;!u1312Ug012cQ1lf|Q1iQ!$#q&!vB&!#5n,!#GI$!#G?%f!#GY'!#G_&2!sA'O4!s2/O4!#6L_!#?'%!xv'1G!#Z:,X!#Lm0!s%%L!#Qt8O1S4@O2!#5O&PO2O3S4A!zP$v!s9$CO2S4B!|EK!u&E4B!u,'qO2S4C!#DT%x!t04!#B$N!sw%h!u4%D!#7bQ!xA&1?Q1VQ4@!u|$S4Ef1!#6$$1Vf2!t{$!s7+@!s:&hO2S4F!#7p<f0p,2zcp,2spfBfCO4!zg%g01@YS4G!#G[$A7S4HQ1^!tF&I!tZ&24!#~Z$V1z!tu$V!s>$!#@G1!#@=E!#6dE!xj%SO2S4J!#6o'K!wPI!wJ223!wJ%LQ2}g01ATS4MQ!zh,^O2S4NQ1NO3S4O!wn+!wlA!v/%f0!tq$!wX&!t8%Q4I!}j0=!w8$spfAO!#o>$CQ3Tg01B7S4PO6!v]5!}D%!vb,!#J]E!#L2'!u&:!y8'@O2f!#p[$CQ!xY$Q!xI%3<!x='!t[e!va+!t[B4I!t[-3TQ4PO6O:g01D9Q17Q!$6a$}f0!#5?-O!#q}$4!s:05g01E_!sT$!s>06g01GES4Q!su,~!su3i2W1X!sz$Wf}O2Q2>p+0!#F1$@O2!#qj'!vJ%1U!#FI$+01AQ1KO3!s;$CQ11f0Q3cO!#rc$VS4Rf6g01HgS4S!sx&!s[%O2Q1KO2S4Tg01JGS4!sw3O6!#X\%4T!sw$!tG0C!sS$Q3I!tG0!#Y<%!tI'Vf8Q!tD+!sX%O2Q3IO2S4WQ4!so3!t?,W!#Z,&!tA/D!sU$Q1G!#ib$4X!uj2`!tG,Yf:!tG,!s^%O2Q4XO2S4Z!tG&!su&4X!tG/Z!#[e$!tE/E!sS$Q21!u`2!#\Q&!tB'[f<!tB,!s[%O2Q21O2S4\!tB&!sr-!tB,\!#]E,!tG/F!sX$Q1n!u^11_!tB,]f>!tB,!sV%O2Q1nO2S4^!tB&!sm-!tB,^!#^x$!t=/G!sS$Q2:!t=2!#_f+!tD'_f@!tD,!s]%O2Q2:O2S4`!tD&!st-!tD,`!#`\/!tK/H!sZ$Q1Y!w'2!#aM$!tG'afB!tG,!sY%O2Q1YO2S4b!tG&!sp-!tG,b!#b?'!tC/I!sV$Q1!{&3!#c+$!tC'cfD!tC,!sY%O2Q1!{'$d!tC&!sp-!tC,d!#cv'!tC/J!sV$!#s%'!{%1X!tE,efF!tE,!s[%O2!$1m,4f!tJ&!sw3!tO,f!sw$!tL0K!sX$Q3D!xS2i!tG,gp+01!xO-!sY%O2Q3DO2S4h!tE&!sp-!t@,h!sp$!t@0L!sS$Q1f!t@2!#3,,ip!~a$!t@+!sY%O2Q1fO2S4j!t@&!sp-!t@,j!sp$!t@0M!sS$Q1m!t@2!$MF,+01OO2O2S4k!tU'p!}P$!tR+!sk%O2Q1mO2S4l!tR&!t&-!tR,l!t&3NO2O2O3g04BB!#jC$f<Q1}!u;,p+01Jg01MPS4mQ1FQ1LO1S4n!#y9,!#p~4!s>/!s/$!$G#2!#F74og01N3S4pg01NOS4qQ4nQ4oO2dO3Q!tH&YO1S4r!tH$mO1S4sQ4pQ4qQ4rQ4s!sP$S4tQ4mQ!sK&!sV$u!sK-u!sK&v!sx'nO1S4wQ1@!sK'wQ1@!sK&x!$Jh,!#}l1!w[%S4yg04Chg04EWg04GFp!#3U&A!#>e&k!xF+Q1Vf0!$2g%V!t%$]Q1^!t#5PO2S4z!xa%{!xa'!su5f0Q!sE-1!#OV'!#^L2g!#?jH!#D%$!s+/!#HY+[O2S4|O3S4}g04I5S4~!t[$N!#c|$50O3S51Q!s<,{O3O3S52Q2|!#JG&}!sE,!t,&w!sN$S53O3O3!#A1A!u\$!#RI/!uh-!v{&!s%%f0!t~%54!$WD%1O2S55O2S56!s8&2O2S57O2S58Q1VQ!sP'Q1V!#mR$!{x%!#RE4f0!we$!$'d/1p!#_v&Q1V!we$@O2g04IXS59Q4kO1O6Q4Sf<!}S%5:f0O6Q3wQ!#dm-!s}3f`fap+01I!#ds&S5;fcQ4yQ5;O2g01KlS5<!$O20!|z'2@O1S5=O1S5>!|k+5?f<Q2UQ15g01UKS5@Q14!xX$H!{D%4yO1S5AO4Q1}O3S5B!~^2!|b$!~Q5!s/2!~i5XQ!$Z<&!s$?S5C!}5'nQ5C!}5$g0!x#$DQ4v!s%$m!}Q$^!}]-^!sN&4K<g04Lkg04NZ!}7$!|;0!$RY/VQ5!$%i$IO1S5EO2Q2>f=!v9%Q!v4+1m!y_&^!#Z&$!sD1!vR+zO1S5F!vR+GO3!#e{$!#76%5!v]$!}X'g04PI!$T,2!wi,!wf'!tS2!u:$!tT%5BO3S5H!w_RG!s><3LO!w]BO1S5I!w_-I!w7'R0Q4t!s%$!#6C$mO1S5J!$0D&!sX&!s7,!s]+\g04TKg04V:!wn$g04Wi!{,4XQ!z}%K!tT,Lf<Q3Hg04YQQ5A!s~,S5M!}r&5AO2S5NQ!v?6!#<]$]Q5AQ!#TI$!se-OO2!#3I,!sp%FO2S5Pf0!#6Z/!#TY=!#6T>!#5i+xO3Q2|!s7&2xQ!#SP$4N!v_$!#AC$!#5[H!t~2f0O2Q1]f0Q5O!#4e+f0Q5FO1!#4H%5Mg04Z1!vY-!#SCg!#]F'!vk&Q!#SSI!sX'!#Q{&O3O6g04ZZQ1lQ!xZ$!}$4Q5NO4Q5HO3S5R!{iL!s28!y~-22O!{gBO1S5S!{i-S!#?u$5DQ!#?N/fO1S5T!#?N+5T!#@E%tg04\;g04]jg04_Y!#4M-1iQ!#4M5LQ!#4E;3H!#4E$5P!#4E8Q5P!s=5!#3M$!#C{1P!#g0$!#3_%G!z:$!#4kAaH!#4k3!}W+!wx81VQ1iQ5NO2S5UO4Q5RO3S5V!x'I!#4k1!x7/o!wtAW!wt-W!#Dk'4rQ3M!wf,3M!#Ci$5X!x6$x!$g>B+01OO3S5YO2Q5Ag04bmg04d\g04f!u>$Gp!#KO$!xG$5U!}Z+!#IB%i!wz$S5Z!#C62!}<3e!#C3N4DQ!#BY$[Q2|Q5[!#AzMS5\!tQ'!#At+f0Q1hO2Q!#Ad$]Q5]!#A<0S5^f0Q5F!$?+%!#A,+5U!#FU$59Q5UO1O6!#}09!#cgD!#|G,!#d1cJO2S5_!#hX3!#tq\!#qa'x!#qY1!#~>G5`!v4&4!#yG&!to$a!$'2+!}J$Af2!$%4%!#hW9@S5bf0Q1AQ5FQ3@O2S5cQ5FfAfB!#ha&S5df?Q5AQ5dO2Q!#DX72<O1S5e!}x=1J!{u&5YQ5AO3S5fO4Q5VO3S5gp!#DLS!~;:!#?kHh!~2-h!#7$'5XQ5X!#DG&!#?a/!s7,!#?a&h:g04iig04kXp!#?a%mG!#5$3!v-BVQ5f!t$,O4Q5gO3S5i!#5&K!uy5!#C294XO1S5jO1!s$GS5k!v?-k!#9q&!v<$xQ5Ug04ngg050Vg052E!uv$Q5iQ16!#4_&ZQ!#4_3!$}C%!#RY7QO2O1S5lO2O2S5m!#5''!$mp$5Z!#R@$5Z!~t,ZO1O6i2X2zL!za$Xg01^BQ1l!vY$!$wn$Q5UQ2^p+01B!$-Z1g0544S5nQ2Z!$-e,ZQ2_!$$[%O2S5o!$$`5!$?}[3tQ47!#tnKu!#3$%4CO3S5pQ2}!#74+!$,HY>Q3h!~o%?Q1<f!#v_$!#7M%!#us$Q57!#{'1!$,I2!~v$!#pQ&!#t\+aPS5q!#uw%5UQ2K!$?D$5rO2S5s!t2$r!#wv$5tO2S5u!sR,1^O2S5vQ5tO2Q2J!t{'?Q!$t9,1!#TI%g01c@Q1?!$d\$O1i2Y1y!sJ$Y!sP&5sQ5vg01c^!so'!s%/V!s{0!s19!#<6&!z7$g01dD!tJ+dg!#T~$0O2O4O2i2Z1m!s]$Zi2[1n!s1$[Q5U!uy$!zv%UO2Q5rQ1^Q2N!$vg,1!vA$K!tR;0!se&2Kf0!$VD$!$w8$^!so$!$vj$^O2O<OBQ5tQ5t!t='t!$w:$!$yY4!#?U$2S5wO1S5xQ2]!}'%!#zP%!$v:$5w!x~%2K!sC&!#4G,2S5yQ!$ym,!u4$?Q2LQ5xQ2MQ5wO1Q!$yFDQ2OQ5wQ5w!u$'w!u$%!t]'!wm%f0!#Iz-!#z}$9S5{!th,!t;&0!t;,2]!vr&5{g054`S5|!sR$!uD-!vs'!uq+O<O<p+01IO4Q5yg055DS5}p+01RO!zB%@!sU&R!vH$!$zl2!#4g%S5~!$Z4%!$l?&!s7$!#A=$!vy&~O2S60Q5~!$lB,5~Q!$zj,60Q!$zj;!tQ%!$zm'Q!{</!$6O$!#4x43p!#4x'!$6W6!$,[-dQ11f4O2S61!$,Y-S62f1Q2fO4S63!$=2e!#Ap'S64!$5vZ!#66B{Q2t!$x2&IO2S6!$>C'66O7S67!$$DN5[Q4NO3S68!$+|+5pQ4C!#S^'!$5bPi2\4__x!$mq$\!s+$!$5p11Q5aQ4?!#5u%1VQ4F!#TB%3O2S69!#My%S6:!sF$<!$,P%!s'$!$>0A!$5i$\!#7q'!$5o'T!$5o0T!#=89TO2O1S6;!#8L$Fp+01M!$5p+]3z1!s3%]i2^3H!s3&^i2_4cstr!s4$_!s+$FO4Q5ueO9!#>o$g055!#ZP$^!sz$!#MOEPO3S6<O2S6=Q5ZQ5F!v'$!sW$6<Q5FO3!#3F,6!$#,$Q5\Q!#K3$l!#K305`Q!#F|'lQ3@O2Q5l!$0\-O<!%7U'g01fOS6?!tw$g01h0S6@Q5ZO1g01iOS6AQ1;Q1^O1Q6>!$ed$iQ1xg057OQ6=Q5FQ6>!#WB$58o!uk,N!#m,-5mQ6AQ2^!uK,!u|9QO3Q5l!ub/O2S6Bp+01C!$yd21!$BW2g05:WS6C!s1%;!$9m$!yp$D!$U|0]Q3mO1S6EO1S6FO1S6GO2S6HO3S6IQ3q!$U{?6EO2S6J!sM,S6K!sP&!s/+!sY+!t[$Q!tN+6FO2S6LO3!sE'J!$Va%!so&M!sf4I!$E&&n!$E3+2ZO3S6!}{$O!ty16M!$WJ-!s$'!#5w7!$<j&2!s6&61f4!$<X-!#5|%!#DG\31!$;AD!#62D!$6Q-!#7KU!$=+-1ZO2S6P!#6:'Q!$=/e6PQ!$<|3S6R!t$f2{!$@80!#M06!#Lh6S6SO2S6T!tc%!ue+!#V-`s!$Zs/!$I@C!$[,[!#J,'S6U!sVA5[!$Q1,TO2S6V!#Vj'S6W!tRX!#;Y$!so+S6X!uXu!xK+4|O3S6Y!vq'!tgAYQ2t!tg,!%71Y!zp&Y!#yX,sO3O3S6Z!un0Q!%;%8Q33!ttBZ!#O80!s$,8!s$/!$M}Q!#?9&B012A!#8Q5!#Oi$4O2Q1?f2!#[t$6[!s3&!{q$\Q1?Q4Ef6!#P5%Vf7!$Eq$4!s7-6SO2f8O2!#Fk$!s0%>!$`S-!s^&hO2!#@K%8!#::$]!sZ%6]!zE$!#G-'1VQ6]Q1^O2!s>$!ss2f9!#|l$6^!sd&^!sd5^!#|]&vO2S6_O2S6`!sr%2Sf<Q1?Q6`Q6]O!$q=,!$PS7!s+;!#B$=!s+$A!#B-%!#j4$!#X8@R!#A~$a!v1%b!un%1\!uS&a!$ZY$!$IM$1pQ6a!#BN$CfDfRfSfTfUfVO=!#T$&5;iQ5mQ2Kg01mnS6cQ1EQ1FQ1J!#56$dQ6BO2O1Q1\Q6_O4eO:!#@['Q!#@V$NQ6@Q5mO1Q6BO3!%Q`/!$ZW>!#=D'3nO3S6eQ6N!#=1'f!sS<6JO3!$[7,!#<x%f!#<x0!#<rG2ff3!#<r1!#L#,g!#<z]0O7S6h!#<}~!#<}&!#<ED!#;e-!u$96WQ6X!#3>-!$Z9ch!#K2$iQ6[Q!~o+5!~^+6!#Zg$6j!~r%!~W45!~W/6!{L%k!{D&k!}q+!}n%k!~T,!}HF!$[%;A!|y:S!|y%l!|b,Q6!#It$fDfE!|\%O9!|Z'1lNQ6bQ2KQ6cQ6d!#HSHRO3Q6a!#HS0O2!#K?$meQ6mg01nN!#bt%P!~}/Q6!#cs$6n!t8ISO3Q6!#Ie3o!#_@$p+01F!%\t&!~7&PQ6@Q6nO1Q6oO!%]/'fCp+01Q!tX1;!ss%p!tXITO3Q6;!tX3qfB!%Ez3!#WA9!~d$!#WA%!#We;n!#We5!~z-!~AE!}zg!}XQn!#3qN!#HZ@D!#>^/!#BjF4L!#A%+31!~p,!~nT!#>|7!~m%!~j%!#>J+5!#>[$3!#^=+!s=$4!$]Q$6r!~C$r!~j&5O2S6sO2S6t!~`,t!#;F%Vf4!$Zz$2!#?B$!~eS!#<u+!#4<-!#<x@U!~}%u!z~%v!tc,v!tc&!$xU%AQ6u!#3I-u!#XQ%fGfVfW!#3G&O5Q!$WE,!~z$f!$X?8!}U%Q!}U$pO1Q6qO3O2g05=I!s`'!tR$!}<AUO3Q6u!#X90w!#=HHpO3S6x!$q/?!|mh!|KO6U!#:]e6i!za&3!za+4!za%!#9k&!#:D&3!#:D-4O2S6yO!$mqS!#9n:V!yo%z!yK/z!yK%GfWfX!#^u&!wnB2_O3S6{Q!%0X+!#t=V!#@7O6XO!$iKP5a!$#`%!$di%6:Q3T!$i$>!v$+HfV!#_H'6g05?2!#:Y+R!|&$vO1!#:/%6wO2O3Q6vQ6wO!|O'SQ6!~D0Q6z!#<j$!#:dHVO3Q6z!#=P13Q1OQ1DQ6dO1!u4%g05@T!%qc%0!#bz&!sw8WO3S6|!y%:W!y%%}!td,6|Q6}!}u1~f!#|,&1x!s+$!%,|/!sz4X!sz$70!#4R$70f0!{%%012V!#c]-70!#c]$70fIfJ!#w]+5B!x4$6|O2g05Cl!uK:O6!#JS,!uz,!%x#$5E\S71!uF+Q6~O4O2O6Q4Gg05GJS72Q!sF%!vS9XO3S73Q70!v7,!s5$!w^04Q72!tP,2!tP/!uj$6i2`1a!uo$`f0!t86Q1V!t;$!sz-3S74g05I4!td8Q40Q!%-q,Y!%-q0Y!zb$O!%-t3!%-KO!%,kD!%,1V1!%Rc-!s%=3I!#^B'75!#^W576!%,xc49Q!%,d&76O!%,dMY!#nN0Yfg!w5%!%,g&5O!%|-,1!#mE/7!z:$g05Je!xa&Y!|n-77!x5,g05KES78!#v{%!sA-3S79g05KeS7:Q79O1O2Q!sN+!s{%Z!s{,!s]/;Q7:Q7;O1!%zz9GQ!%|E+S7<Q2>fH!$228!#4f>[O3!~n:[!~n%=O3S7>!|M0!t357>O!$C56!#6M-7=O2S7?!$C_97?O!$C_H[O!$C_,!sn6=!$Qd%!s$-2f4!#4&$5p!#7O$f0!wF0[!wF9@g05L>S7Ag05MdS7BQ1lQ7<fI!w'U\!w'<\!w'%CO3S7D!w'CD!w'ECO2S7E!v;;E!w'J\!w'BC!w'4S7Ff!v}$X!w1$!$8o?!s8+!$<67!$9;9!#3^$S7G!#3e4!s$?S7H!$90+7H!$G;$7Ig05NDS7J!$Yo&rQ1x!$Gc+1x!sN&K!$UV%2!sp$L!}3-XQ!tX,S7!$HG&7LQ7!$HG%7Ng05O6S7Og05PeS7Pg05RTS7Qp+01TQ7F!$:<+1b!s+$!%sI$5TCS7Rg05TaS7SQ3N!wf6^!wf+S7T!#bx$3Nf0!#XH%O1S7UQ7B!$e01!sm5]!sm-V!tQ+Q7RQ7Sf0!tI$b!#lQ$7!#?W$7X!s}6b!s`2Q7T!$5f$S7Y!sU/35Q1>!sO+f0O1!sD$!s8%f1Q36O3S7Z!#7z$!s<&0!s<$!s[,1!s[&!sK%S7[Q7Z!sD,2!sD0g05U>f0O1f0n20010!s#$12!s-%0i2a1b!ti$a!se$[pB112af0!u9%Q1bO2S7!$Jc'!u0+S!%us%7]!tj+11f2f1O3S7^!u4,11!sO$3S7_!sa,2f1O2S7`!sa$!u;'aQ7^!sI,3f2O2S7b!sI-g05U`!tE%!uB9!u=$Z!s+$[!u#&7a!uF$Z!s+$[!$A'%!xm1_!xm-c!x6'!#OT05o!#YH;2`!#YHA!$1Z`!#qd'5QO3S7dQ2|Q!$0L+7e!#@ZH!$03%2!$0G$7f!$ku+!$l<-65O3!$0R'S7g!#p8T!vY0!$or'2!#>l-hf3O3S7iQ!$l<0!$@}%[!$@}%S7jQ!$0f'Q1VQ7jQ6y!$^5%!#PN<\!$k10`!#9\-,1pf4!#@}'3i2b2H!$]-$b!$-4%bQ7Wg05V@S7kQ1b!#rF3!y#-!$&=:2]Q6GO1S7lO2S7mO3S7n!$%v26{!sb4aO3!$&e%O3S7!%[%:6H!s/'L!s/'J!s/'x!sf+O3S7p!#R71O!$9Y9!$9_,5O2S7q!$&`-!%@R/!sY76O2f6!sJ-!#mP/S7r!{_f65!{_$Q2|!%Z0,7s!#IZB!#a<@BQ2}Q!%;:+7t!su`!}X&!$'g$JO2S7u!$&p'!%Ax'S7v!t3gxQ!$&5&7u!t$+w!t$`!$&8%!$+i'7x!su`5!tl$!%]H'S7y!suC3!wEE!$$z[!#6$,z!%V5:8O6S7{!%`rg5!#OD&!vBB2!$&'1S7|!$$--!#`?U\i2c4__x!&/@$ci2d4__x!&/H$d!s+$@!#4}8!#7K'!#Y%-7}f2O3S7~Q1?f6!$$S$80Q1?Q6jf7O2S8!%b'&3!$$E$!s:$!$$H&4O2S83!sG&6f7O!%bL$S84!#QD$!sT%5!#Y~'f:O2S86f=O2!#uL1Q1Vf8!#8c$1`!#b6':O2O2S8!s~$AQ87!#Cu%S8!&5|8!s+A!$#j<c!s+$d!#SP+Ap+0!&W=-S89!&0d%2zc!sB0!#9m22f^f`fafbfnfo!#NB$?!#9~%2O6Q3NQ7V!#E7$8:Q7kQ7V!#9rA7o!#8o77nQ7p!#c\3!#8K,!#7:D!#?8-!sH:!}fD!#5BD!#4bD!#45a!%,P'65O!#4@18;!#4@~!#4@B!#:d+8<Q!#3}i7f!#3}G7f!#3}28=!#3}b!#3u$!#3mD7iQ80Q81Q82Q!~z-8!~z+>Q!~p/9O2S8?!~p487!#Hu$8@!~Z&@!~Z+A!~Z~0Q!~H0!#E7,^!~HR4SfJ!%>?$8Bf?!%1k%X!#Rc$p+01MQ2>fJ!#YOT]!#YO;]O2O1S8CO3S8!#YOB8!#YOD8CO2S8!#YO:8!#YO87V!sT9!#Y558FO2S8Gf6g05WiS8H!#:?&UQ8GQ1}Q3WO3Q3XO3S8I!#QD%!sE0!&&p,S8J!sH7!&&x,S8K!sH7!&'$1S8L!sL7!&'0&S8M!sE7!&'8/S8N!sJ7!&'@&S8O!sE7!&'H+S8P!sD4!&'M&S8QO2S8RO2S8SO2S8TO2S8UO2S8VO2S8WO2!%Dx'fJQ8FQ1!%G|&S8XQ4e!sD&3!s2$!$_t$3XO2!zk&!%Hj'8YfA!%DM'1!$eV'3L=S8Z!s}/2f0Q8Yi2e1en10112900021012e0!%J,$e!sl&8X!s5&4S!uL$!t:,[Q4!t{3!tJ4Q8ZQ1}!tE1[!t@41!t1&8IeQ8HQ8JQ8W!v-3IO3S8\Q4c!s?%!yW%Q4c!v+%!yf&!v/'IO2S8]fB!t^8!st%!tY$]!us5!zX'!uv+\!s8,!uy&!t+$^!ut,I!uo>!t7&^!uj5!s},8J!um%KQ8V!um3YO3S8_Q4a!um,tpQ4a!um,t!um,YO2S8`fC!um<Y!t\%`!um9t!um/_!s8,!um&!t+$a!um,Y!um>!t7&a!um9!s}%8K!um%LQ8U!um22:O3S8bQ4_!s?'!~I'Q4_!$l6&!~\+!uu&2:O2S8cfD!uu;2:!td%c!{Y6!#3R,!uy+b!s<1!u}%!t4%d!u}+!%Vg/!u}2!t?'d!{X6!t%08L!v%%MQ8T!xp3nO3S8eQ4]!s?'_Q4]!uz'_!xj+nO2S8ffE!xj<n!tZ%f!us7_!ul-e!s5&!xd&!s~$g!xd,n!xd>!t1&g!ue7!sz$8M!u^%NQ8S!xa31O3S8hQ4[!{P'!#7?$Q4[!{R'!#IK&!x]&1O2S8ifF!x]<!#3v%i!{T7!#8D&!um+h!s:/!xY&!t0$j!xY,!#58=!t;'j!{X7!t#,8N!uw%OQ8R!uw24XO3S8kQ4Y!#8;&`Q4Y!#8;&`!um'4XO2S8lfG!um;4X!tX%l!#8#6`!uh-k!s5&!uc%!s~%m!uc+!%b}/!uc2!t1'm!#7p6!sz$8O!u^%PQ8Q!u^23IO3S8nQ4!#5B%!&MG$4!%$?%!#<;$!ub&3IO2S8ofH!ub;3!#6]%o!xQ72pb!ud-n!s7+!uf%!t&%p!uf+3!#7l=!t5'p!xK7!s|&8Pe!}p3KO3S8qQ4!xX'3cQ4R!x?'c!}p+KO2S8rfI!}p<K!tL%r!x?7c!uY-q!s5&!}p&!s~$s!}p,K!}p>!t1&s!x?7!sz$8QeO4!s$1!'#T\!#AU$O:eS8t!y43DO3S8uQ4g!s?'iQ4g!#5E&i!y0+DO2S8vf@!y0<D!uH%v!#5E6i!vS-u!s5&!y+&!s~$w!y+,D!y+>!t1&w!#5E6!t1-!#D=+DO!'%u$S8xeQ8xeS8yf8!$A++Zf6!$A+0S8zeQ!s&2f9!'%g%6!'%g'8{eQ!s&2f;!$+W+6!'%z08|eQ!s&2g05X!uR%Vp+01]!#\U,8}!s>$!sr'7Q!$sj@f0!'&M$i2f!xy&B012ff4!y1'f1O6O8!#Mj$OCi2g4Hen!#QM$g!#vf$:Q7@O1Q7AQ36!$$U'!#}I17IQ!#{W$7KQ7NQ7OQ7PQ!#zMAQ7U!#tV%!#x`,!#yB/X!sF5!sf0Y!sF/!#xq5!#xN+f!#x'$S8~!#R#$!s<&0!#y<,!#xq&!#v\,90Q8~Q!#xq/!#vW/X`!#xq<!td$aQ35Q9!#S=$af0Q!#xa5]!tQ%7:Q7^O1S9!$=B%!s7$_O!ua+`!#zY-92Q9!s@+b!#zU0YA!#x;C!%3$&!tY%92!tm$Y!s+$9f0Q7c!#q~5!#pd2{Q!#x|$2\!$ty-!$HL6!#wqBg05YbS93!#_@9O6S9!$R:D!#[X+!so;gO6!#ZJ[!#Z>37iQ39!wS'5Q4?!#3`&!#w?,2!#eZ$69O2S96Q6y!#w?,96Q6sO2O3!sm+!#Y\K!$9V/`!$9V0!#wa4p+01Y!$Hr&!$=|%!#w`-Q7k!#}S2!x^9!uU$!#wX-7l!$?b%97!#vV6!y<+!#wG&98!#wG97m!#wP<e!#wG-99!#ez^!y-;sO6!#f;~!#f;n!#ru}7z!#d5@65!$xY/!#eX,!#q<d!s+$!#d=%Q!zH57~!|3+!#d=/84!#d+%86Q1Af:f9O2O2Q!#o7x!&5C%!#ntW>!#cR,!#ni&Q!}$>98!|6897Q99!#nf`!#6GD!{Q~!{QP!#n-}8<Q66!{#-!#l>p!xG695!zv1!#k|&8?Q1Af9!#wA$Q!#kSx!zv0!#kJQ!zv0!#k@7^Q8}!#Gq$f!s6$Yp+01XQ5q!%HC3Q8}O2S9:O1S9;p!$8N$Q!%H<'9:O2S9<!%E7%_O1!%Ln%!#<c$!%H/,9;Q9<!%H&I9:Q9:!#Kn%9:O2!%F^$_!t3,!%G'/!tC$S9=!%JR<]O2S9>O1S9?!%Hs%!tw%!u<,>O!%JR,_!%JR19@!uI:?Q2MQ9>O!%JRJ9>Q9>!uN'>!%JR,_O1Q!%J7'_O1O!%J7>Q!%J2$!v,/9=!%I{&WO4Q9@Q!%Iv$`!%Iv1`O!%Iv6!#Kp%_!uj1A!%J'1!s7$!#Aa$!vR&AO2S9BQ9A!%J',9A!%J'-9B!%J'<!tD&`!tD/O2!t,$!%Kf5aO2S9C!ta3C!ta3CO2S9DQ9C!ta/C!ta0D!%Kf@!$@#%!'GU+!%-?6!&aP4!#Gw&6JO3Q!%=:+!%Kx:!%KY$!%#8/3!s625Q7q!#Ur%!$8eB!$rOO!%22B!&R-%IO2S9EQ2|!%Zc%65!&,k$9F!#?-+!#}XV9FQ!&J=/7{!'D#G!$u&P!$4g89O6!uqBx!uf07dO3S9G!ufbG!uf1!tj::O6O!'G#b9E!%9e,wQ5Q!%{~+!s}B9!%R#Z!uD:;O6!#=?04<!#=9g!$xd&B012Bi2h4__p!%Q=$hi2i4__p!$7v$i!}tCS!&`1$!~q$f4Q1<!$MU%9H!#3?-HQ1@O2!%+l$!sZ&!$_h%f1Q1<f4Q7}O2S9I!s[/I!s[%!#FP$1?f6!sK$!#Ps'f5!#5G+f6!#PT,Q1>f=Q1A!$8P$!sb%5f6!%,gY!#?0-!'Fa/!s+$h!s+$i!#QE-d!tr'!'Gy$!'5^%!#7V4d!#7V13:!sP4!su&O2!'GQ+!s`%!#9{$fO1f3f2f4f6f8p+01]!$+a&i2j3z1!#]g$ji2k3H!s3&k!s+$]!s+$^!s+$!%T2+!xC&!%x~=!{Z:3!|pU!$E+'5QO3S9JQ2|!&kC+!#QCD!'&|,!$4k\9J!$4kG9J!'QC/!&`uT!zn$5zf1!zb/3jQ!$3f'7hO!$rP$h!'N3$!zT;!$Pq0^f2!#@5%!xb%p+01UQ!#i131mO3S9K!tX+f!&I1/!zJ&^!zJ1O!&C9k!$UG:7dO3!&B0h58!#\?'!&At&!vo$!&AV>!#Io2O!&AV'!#jp3!v`%2f0!#o}%mO2!#l&6!vp-8}!#C}$L!#k2+9KQ!s5%!#oj%mO2S9M!#oj+m!#oj=!tK%9M!#l=5!t1/!#l='1mO3!s@$S9NeQ9N!#r^3fO3S9OQ4i!#gs+4i!#o1&bO2!#LU%!v&:f!#mt$B!u{7!#u/,9O!s5&!uh&fO2S9P!uh,f!uh>!t1%9P!#o#6b!uh7fO3!s@$S9QeQ9QeQ8yf9f;f4!'sK/!'rU2!#o^'!&av%:!$z#$!'qy,25Q26Q27!|h$f7f6f5f4g05ZF!#p%%bf>!#p'0f@f3O:f2f1f0O8pB!#h<%!s+A12!s+%1OA!zE$XOCi2l5Hmore!s?$lf0O1n200112R01021112e1112[!sW$R!s+$!&t8$Hi2m2M!$\L$m!s+$Si2n3HAG!s3$n!s+$Ji2o3ZRs!s3$o!s+$I!sj-XOCOAOH!&J2$3DO2f2O6OAO<OAQ!&J<$OAO!sQ%M!s+$!%|_$Ki2p3LSP!s3$pi2q3LG!s3%qi2r3LT!s3%ri2s3LA!tq%si2t3LA!&>D$ti2u3LA!#eo$ui2v3LA!}P%vi2w3LA!#5@$wi2x3LA!$_6$xi2y1!uw%y!s+$ni2z3HST!s3$zi2{4HCr!t-%{i2|4Hl1!#Tq$|i2}4Hl1!sn%}!'A}5{fzO2fyfxO5fwO3!wS%!'o_$w!s+$v!s+$u!s+$!'\[$!#s`$r!s+$q!s+$pO4i2~5Hret!%'Q$~i304Hre!sW$30i315Hprom!s5$1i325Hspal!s5$2i334Hs!'a;$33i345Hz!sR'4i353Hsp!s3$5i366Hpcei!s`%6i373Hp!yp$37i384H!s{'8i393Hpb!s3$9i3:5Hro!sz&:i3;3Hn!u[$3;i3<6Hbits!tN%<i3=5!s6$!s5$=i3>4HtyD!s4$>i3?4HtyC!s4$?i3@7Hlens15!s7$@i3A7Hcode!ss&Ai3B6H!#w4'3Bi3C5Hof!sE&Ci3D4Hof!sC%Di3E3Hwf!s3$Ei3F3Hc!s3%Fi3G3Hl!s3%GfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!}}'f3!}\&Ii3H4C_lfi3I4C_cfi3J4C_wfi3K5C_ofsi3L6!s/$2i3M7C_!u&$i3N8!s1&2i3O8C_!uc%i3P5C_tyCi3Q!s/$Di3R6C_bitsi3S7!s0%2i3T4C_nxi3U6C_roomi3V4C_pbi3W5C_pali3X4C_p0i3Y7C_!xH$i3Z4C_spi3[6C_zromi3\5C_sp2i3]6C_s!s^$^6C_p!sC$_5C_reti3`6!s/$2n>0!s#01!s'%1I113H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`i3a2C'pB213!%1;$G!s+$!'%U$I!s+$J!s+$!'f,$L!s+$M!s+$N!s+$O!s+$!'eG$!'dxGi3b2I!t-$3!$sX$8f0O!sN%8o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_phase_s : forall Rb l M MD T,
  0 < codes -> m_halted MD = None -> PR Rb l ->
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (sp - 192) 192 ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 168) 320 lf ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (fun _ => 0) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp - 192) 192 ->
     mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M' (p + 168) 320 lf ->
     mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M' (sp + -136) 16 cA ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95916 (zupd R' []) M' MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95860 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T Hc0 Hh HP Wf Hlens Hcnt K.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (Hcnt0 : mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (cnt 0)).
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
    2 <= mx -> realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96196 (zupd R' []) M MD) T.
Definition Klow (bitsv : Z) (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kA7 = bitsv -> (forall j, 2 <= j <= 15 -> cA j = 0) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97504 (zupd R' []) M MD) T.

Lemma max_stage_2 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 2 < j <= 15 -> cA j = 0) ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96180 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96160 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96140 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96120 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96100 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96080 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96060 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96040 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96020 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96000 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95980 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95960 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95940 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA -> mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M pb bits ->
  Kmax bits M MD T -> Klow bits M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95916 (zupd Rb l) M MD) T.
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
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96256 (zupd R' []) M MD) T.
(* [comment removed for export] *)
Definition Kmax0 (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R', PR R' [] -> mx = 0 -> realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97540 (zupd R' []) M MD) T.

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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  (forall R', PR R' [] -> zget_l R' [] kT1 = mn -> zget_l R' [] kT0 = mx -> zget_l R' [] kA7 = r7 ->
     zget_l R' [] kT3 = 1 -> zget_l R' [] kT2 = cA 15 ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96248 (zupd R' []) M MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96220 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#'r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g01f0S10g03OWQ10g000]S11g0000S12Q11O1g001;S13g001[g002;S14Q11O2S15O1S16g002`S17g004>S18g0054S19Q11g03P8S1:g03PRS1;g00gES1<g05[mp,2lfp,8lens_ofsp,5codesO3S1=f6O2O1S1>f7O2g01kWS1?g00]AS1@g00]]S1Ag0095S1BO1!sL&l2S1Cf7Q1=O2O2S1DQ1?Q1@Q!sQ$8PS1EQ1BO1O1S1F!sK$S1G!sF$=!sI%^;S1HQ!s%&!sO&IO1S1JO1S1K!s{%LQ11!s~+!sM$f0O2S1MQ1Cf0f:O2O2g006SS1N!uz%Y9S1O!s1$5]X!um?Pf1O3S1Qg00j^S1RO3S1SpB1000i202jjpB1120S1TQ1Ng006mS1Ug007Og0082S1VQ1E!s%4!u?&WO1S1XO1S1YO1S1ZO1S1[!sA%\!xV$9Zf6!s/$:QS1]Q1\O!t\$^g03Q2S1_p,1p!u/6p,2pbp,2spp,3vg!s+$tpg03R_S1`p,2tyO1f:f9O:S1aQ!v3&0;3S1bf;f:g05_DS1cO3f<O3S1d!sI%Q1bf<f;g03V;O3g00hBS1eQ1e!t9$g00h_S1f!u]-HQ!uT%gO1!s$%S1hO2S1ig03U^S1jQ1Ff!y/$O3S1k!t4,=f<g05`cO3Q1<Q1=f>!sI%l!sI,>f=g03T?S1mO3Q1=O3S1n!sE,?f>g03WZS1oO3f:O3S1p!sD,@f?g05bBS1qO3!yJ'O3S1r!sJ,Af@g05caS1sO3Q!yD$Q1PQ1KO3S1tO3S1ug00l^Q1Fg00`Ag00a:g00bgp,4RCa!}`%dG!s4/ef!s4+O4S1vf@Q1i!tN$!xo$w!t5+O2S1xO6S1yQ!~T&Q!x\RQ!xW,0g00gbS1zQ!~~%{O:!u],1Q1{Q1cO3g05e@!{q?|O3!s],2!s]$!wA'!s>,3!s>$oO3fB!s=/4!s=$!w30!sC,5!sC$!w+$t!yn$n@S1}Q1vg00ocS1~Q1v!s^$!yo/!s%8E!s21!|u%20O1S2!z@&!zH+22O1S23O1S24!s=/5g011CS26f6Q1{O2fHfGO5fFO3!~T%!s+Ai212R'!~r$1S27Q!u=$Q!u83!tr-22!tf38Q26fDfCO2fBfAO5f@O3S29!tLG!s+Yi222r7!u&$2i231T!s1$3i242MD!s2$4i251M!s1$5i261l!s1$6i272Rb!s2$7i281m!s1$8S2:i294fuelpB0129!xU$!{+'6Q17Q18Q1!s=%:Q1>g01`NS2;O2Q1DQ1LQ1TQ1^Q1aQ1dQ1kQ1lQ1nQ1pQ1rQ1uQ1yQ27g03\SQ29g03]2S2<!sp$;!#34%EO2S2=O1S2>Q!s}%@g03]YS2?Q1RQ2=O2Q1RO2S2@g01b[S2AQ10!t^%g01b;S2B!sZ%^6S2CQ2>Q11Q!sc$f0O2i2:1x!uQ$:S2DQ2=O1g01eKS2E!sj$!sp%1!t^$1f0!sP%Q2BQ2Dg03^XS2FQ2=Q2=g01>4S2G!t+$=O2O<Q2;!tp$!s9$1RO2O<f>O4Q2@g03_ES2HQ1R!u\&FO2S2IO2g021=S2JQ1?Q1C!se$IO2!|m&!uh&IO2S2KQ2IO3O2!#;q%2I!t0$!sO'KQ1RO3O2O2!s[&!t4%G!s8$11p-0!s%%!uS'1g01TkS2Lg014KS2Mg03_gS2Ng03`SS2!#<M$3a<S2P!t/$;O2S2QQ!s?+eS2R!s1%b!~h%f!}h%2S2SQ!sZ$g01_oS2TQ2TQ2;!|,%UO2S2VO3S2W!sK%!sC+2S2XO3O3g03boS2YO2Q1zQ2M!#3s$3!s0$g03c[S2Z!t'%57S2[Q11f2O2S2\f1Q!s5%3O2S2]O4S2^g015US2_!#BX%163S2`g016WS2a!s;'7BS2bg017aS2cQ2cg018AS2dg0205S2eQ!sQ&Q2bQ!sG$Q2dg01jLS2f!sB:8aS2g!sB:9ES2h!u8%:0S2i!yB'S2jg01k0S2kg01`mS2l!sL%;:S2m!sL$E!w%+nQ!s9&BO2S2oO3S2pO4g01;]S2qO7Q!tM9Q!tH$!sb'H!su+rg03d9S2sQ2pO4Q2qO7O7Q!uU9!t%Bpg01:SS2tQ2j!sq&g020YS2u!s]7f5O6S2v!t>$1]Q2cO1Q2`!tFVrQ!tA/!srD!uQ:!tr96O6!tLBoQ2kQ2n!tL&S2w!tQ/!s{97O6S2xO8O8O8g01<!tw-dO2S2yg01=Bf0f2Q2Gg01>NS2zg01>nS2{!~W%!s6$?Nf0f!~V${O3dg01@:!yi%f1O3O4S2|i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x2!s4$?i2@4__x3!s4$@i2A4__p!sP%Ai2B4__p!sP%Bi2C4__p!sP%C!#4-4Q!#5I-1<f!#Ik$2}!#5%&f2Q2}!#5F-}!|4$f!#5:$1@f3!#5V%?f6Q1Cf!s@&f8!#;o712>!s+$?!s+$@!s+$A!s+$B!s+$Cf0g03d`S2~!#KN-!#70'f!}Z$3S30f1Q1=fIf2f3fAO9i2D7__arith!v\$Di2E2z8!s2$Ei2F2H!s2%Fi2G6Hfuel0!s6$GO2i2H1K!v=$Hi2I4Hcnt!s4$Ii2J3LT!vf%Ji2K3LT!ve%Ki2L3LA7!s3$Li2M3LT!#:?$Mi2N3LT4!s3$Ni2O3LA6!s3$Oi2P3LT!wj%Pi2Q2HP!s2$Qi2R2Hh!s2$Ri2S2Hz!s2$Si2T4Hm!x`&Ti2U2Hm!s2$Ui2V5H!#>X'V!s+$!sM%!tn%!tM%5!s+$!tL%!ty%8Q10Q2!zU%!#?0=Q2Tf8O1!#?/Np,1Cg03e=S31p,2ty!#G%:p,2nxp,4bitsp,2cfp,2wf!#Hb$!#HO,ret!#F&0!#F3-!#Eg$32O1S33O1S3!#EQ%S35O1S36p,2zcO>Q!tYm!sz&!#E_/!#E9$FfEO2fDfCO5fBO3f!|g%!#SK$R!|Y$37Q1!{=%fjS38!|E%!sG&!ti$f1!w2%C!s4+!uq:!s%/[!#Fo0!uw'9O1S3:O2O2!#El&W1i!|h$W!tg&!t],hLS3;!t]3c!t]0c!t]K!s%439!to7!ty/<O1S3=O1!t{,!tv:io!ts3w!ts0!s4%Q!um/!sp'!sV%!xh+O2!s9$e!#NY62Q38!sF&R!s;-1@!s3'!u|7HQ1WO1S3>O1S3?!uT/@O2!u?1!sz,O2S3A!t#$2lf!t\1f1O!{<$BQ1K!x1,X1s!uG$XQ1Ng03kQS3C!{@$g03mHO3!v9%!tv0HQ!tb%D!vE%?!#6<$!{S&!sH$IO1S3EO3Q11Q!t]$Q3BQ3E!v`0X!vp,Q1NQ!tD,o?O3!tA3ZO1!sS,!#7a'!tA&!vh&!tM&K!w/,2nx!w\,2nxg0416!#Sy%O2Q3;O2Q2J!u5'2pb!sO$1pg042nO2!#R_&!sA24SO2!#:R$NQ11g0469S3Fp,1pQ1wO2Q1RO3!#;9$p,1p!tO,!sc$6YO2S3G!#3L$!tj,zcQ36O2!~u$!s='g048?!ua$[O1O2S3H!s\,!sO$!|IT!{x$!s$>S3I!xA%N!x#$F!t4&!uK+2J!x9$Gg049d!tu%3H!u[%!v,-;J!#6b&!#\W$B!t'$2!s;%!yg'!v<$!s7$!|w%!#7;=!uLDI!uLA!s$%S3J!#bB$4;hg04=MS3Kg04?0S3L!#X6+wfvg00<US3MO3!#^u&Q1fQ35!wJ%NO3S3OO1Q3KQ!s_5?SS3PO3!#['$O3!sM;A2S3Q!sM%t!sM>EOS3!yb$!#[m&!sQ=FnS3S!u$$!z%&!#Z'3EQ20O1S3T!v3-2Q1jQ1F!#4s/O2S3U!t7=HMS3VO3!#\c+!sO;IlS3W!vb&!t]3EQ!tU,S3X!vx%Y!sr=KKS3ZO3!}>$!sL%!sI4LjS3[!t=:!#\d&33!y'22S3\O3!#8t$!s$/!#<y5wfvO2fuftO5fsO3flQ3O!tR,xfwQ!xg/!s@,yfxQ!xZ/!s@,zfyQ!xM3!sD,{fzQ!x@$3U!s=/|f{Q!wF1!sB,}f|Q!w9$3Y!s=/~f}Q!v\-!s?+p+01@f~Q!vU$3\O3!s=$!#9I'!~U$O2S3]g05fkS3^!#=D$!}s&Q1QO2S3_!s4$Q!#9v-!sm$1Q2LQ2MQ2N!#VK$Q2V!s/'XQ2QO3S3`O3Q!#UX0S3a!#U[&Q!#UV&C[S3bQ11O1f!s;&Q2\f2Q!s;&O4O4S3cQ!#UT%!#OpR!#OU?jQ2tQ2o!#OU&3d!#P,Dt!#S|%20O2S3e!#Sl'S3f!#RW_3e!t&$i!s2$@O2!tb+g!s},!uY9!u+Gk!t$':!t$+O7O8O8Q2yQ2|!#P`$!#PT$!#PK$pB012>!s+$?!x]&!yO&@f0f!|]$Q1@f2!tz$!#F/+!ye$hQ1Cf2!#B/2!#O#1!#@`+!#k5'f3O3S3if1fOO4!#ND&Y1H!s1$Yi2Z2_H!t`$Zi2[1j!s1$[!uL$]!tk$_Q1CQ1Q!#CP4[Q3^p+01C!{D0!tD&!s?%3S3j!#;5%j!{Q026!sG$p+01BO2!#Lf&g01@YS3kQ!|v+D!sM$Q1Y!|t&NQ11f0!}+$i2\1!#NR$\S3lf3g01HgS3m!t&&!s`%O2Q1YO2S3ng01JGS3o!s|2O6!~6&3n!~&%!tL/E!sS$Q1J!tL0!~n&!tI'pf5Q!tD+!sX%O2Q1JO2S3qQ!t?%!so-!t?,q!#3_&!tA/F!sU$Q1E!#D:%r!uo2Y!tG,sf7!tG,!s^%O2Q3rO2S3t!tG&!su&3r!tG/t!#5?$!tE/G!sS$Q1HQ!#O#$u!uh2!#63&!tJ'vf9!tJ,!sc%O2Q3uO2S3w!tJ&!sz&3u!tJ/w!#7#,!tO/H!sX$Q33!uf2U!tB,xf;!tB,!sV%O2Q33O2S3y!tB&!sm-!tB,y!#8Z$!t=/I!sS$Q21!t=1!#9H,!tD'zf=!tD,!s]%O2Q21O2S3{!tD&!st-!tD,{!#:>/!tK/J!sZ$Q20!w'2!#;/$!tG'|f?!tG,!sY%O2!#5w%}!tG&!sp-!tG,}!#;y'!tC/K!sV$Q1W!tC4g!tC-~fA!tC,!sY%O2Q1WO2S40!tC&!sp-!tC+4!sp+!tC0L!sV$!#Uu'!xI1N!tE+41fC!tE,!s[%O2!#eY,42!tJ&!sw3!tO,2!sw$!tL0M!sX$Q1X!xS2t!tG,3fz!tG,!sV%O2Q1XO2S44!tB&!sm-!t=,4!sm$!t=0N!sS$!|R$rO1S45!tE2!#xk&!tJ'6f|!tJ,!sc%O2Q45O2S47!tJ&!sz&45!tJ/7!sr,!tO0O!sX$Q3?!xQ1!vl$!tD&f~!tA,!sU%O2Q3?O2S48!tA&!sl-!tA,8p!xy$!t>1P!sU$Q32!u_2=!uZ,9p+01!yi-!sY%O2Q32O2S4:!tB&!sp-!tB,:!#|m$!t@/Q!sS$Q1EQ1JO1S4;!tH2<Q1=p+01SO2!tR'p+01!ys-!sh%O2Q4;O2S4<!tO&!t#&4;!tO/<!sw,RO2!tY2R!s]$Q1g!tQ2eQ1i!#J<%+01TO2!tY1E!tY,!sh%O2Q1gO2S4=!tY&!t#-!tY,=!t#3S!t#%!ta0S!se$Q1I!xn4U!tQ/G!tQ,!sX%O2Q1IO2S4>!tQ&!so-!tQ,>!uF%3g04BB!#IV$f@Q1{!u&,p+01Pg01MPS4?Q1VQ1ZO1S4!#Vt$!$$G'!s%2!$$t7Y!#K61!s$4S4Ag01N3S4Bg01NOS4CQ4@Q4AO2dO3Q!tM%20O1S4DQ1AQ4;O1S4EQ4BQ4CQ4DQ4E!sP$S4FQ4?Q4DQ1w!sC,1w!sC&G!sp&33O1S4HQ1R!sK'HQ1R!sK&I!w_$wQ1x!w1$g05h`g05jOg05l!vT$Jp!{l%!wr%!x71UO!{p$J!wx+Q1ef0!#uJ$4K!sT3V!sT%L!x>'!sz&!se-f0Q!sE-1!#E:$!#JG$!#JB0Q2\f1!#J,+S4M!#J'+!#Fw=g01<=S4!y&%!s+$2o!#G,%1hO2O3S4Og04I5S4!#z`$!sA%FO2S4QQ2nO3O3S4RQ2sQ4R!#t>&!#GUM!vA&!vD&hO2S4S!v>%!#Gf$S4TQ4TO3!#G<1+01V!#[k%!#G&$Q1e!vU$RO2g04IXS4UQ4JO1O6Q3mf@!}K$f1O6!#qL+!#NW2!#}7'UO1S4VO2S4WQ!#N\64X!w@+!w'/!#vzf4O6S4Y!#KpAn!#Lr+1KO2S4Z!#Mv+4[!#x[Z!tA@!t;%A!#=V'\!#Oy04]Q2wO7S4^!#NEn1w!#NEU!s+$A!#vz,?f2Q1@f!vJ'_O2S4`Q!$Ax0!uJ$aQ1Cf1f2!z4%bQ1?Q!#Nc&!#UY$!#vd?Af0Q1G!#9U%Vp!#?N&NO5!z^%S4cfBp+01UQ4cO2g05JeS4d!#Mw/UO3S4e!{&&5KES4f!#7T&!s<$3S4gg05KeS4hQ4gO1O2Q!sI+!so/VO3!sV&iQ4hQ4iO1!$7E9!s%'23O1S4jO1S4k!#7;+lQ26fBQ2LQ15g01UKS4mQ14!t7$H!#=J%n!tH0WO3S4oO4Q1{O3O2p+01Tp+01SO5p+01R!#qs$!uJ%o!tr&pg05L>S4qg05MdS4rQ1vQ4lfC!tG%Q!tB+!t:2XO3S4s!t:&S4t!va$!t@,Q4?Q!#:K8!s58!s8'4;!#:G>!v6%u!#9,&@Q4u!#9,%vg05NDS4wQ!#9z+R!#9z,!#9U&x!#9z&uO1S4yQ1AQ34O1S4z!sS'yQ4z!sS&{g05mmS4|g05o\S4}g061KS4~!yw$!#8|&s!v2$!$%X$5TCS50g05TaS51!#9p%O1S52Q4r!#CO'53Q2z!#np%2zQ50f0O1!sG$!s8%f1Q2{O3S54!#nW+2zf0!s<$!s[,1!s[&!sK%S55Q54!sD,2!sD0g05U>f0O1f0n20010!s#$12!s-%0i2]1b!tl$]S56!sh$5!|g$]S57f0Q5!{H1YO3S58!#<E$59!~J+!tK'1!$&@%5:!u$+11f2f1O3S5;!uJ,1!sO%3S5<!sa,2!~n$5=!sa$!uQ'>Q5;!sI,3f2O2S5?!sI-g05U`!tE%!uX9!uS$8i2^1n!s1$^S5@!u/&5!#3P$8!s+$^S5Af0!ud0ZO3S5BQ1R!#5-&!#>?2[!u@$O2S5C!#:/C!#6}Bs!$2w+S5D!#9EY3!#;%;3O6O7S5E!t#+5D!#8&I!#7|'!#Hj&RO3S5F!#_>+!uw$G!wa%H!xb'!sM&I!#7d9!w1$@!w40[O3S5J!#z=,5Jf3fGO4S5K!#7s$O3!#_T$!#?c%YQ3FQ4sQ3JO2S5Lg05V@S5MQ4s!wv:!wlE!w?E!v`-!#cyf!u1$N!#?/+5O!w\R5FQ5H!#;{-!#sn$!w=A58!w,/8f1fE!#c[&O2O6g063:!$Jn2!#:?,5PfCQ!#8GG!#8P@!s%'3DO!#8JAO1S5Q!#8L+5Q!#Kg'!#K_$32O1S5!#8F,5!#8F%5SQ5!th%H!#?]&!#KB,!#B8&dO3g064`g066Og068>!#87,p+01X!ye$!#=a-eQ5P!sg$WO1S5TO2Q26fD!#<%21Ig069mS5U!v9$e!#Wg,2S5V!#BG$!#<\358!#<L&5W!#=e&V!w4$!#=e$T!#9G&g04Wi!$Qq54jO1S5X!vZ,YfCQ1IQ!tU'!uI&!tX,ZO2S5[Q5Z!xE5g06:TS5\!z'$[Q5Zg06;0Q5Z!#Cs+!#HhO!#GQD!#FMD!#G\FfQ3<O1S5]O2Q2t!#M{+4\O3S5^!#MJ'!sq?5^!#G=,A!sw&_!#GEe4`Q!#Fi$1@Q5]Q1ef2!wU/`O2Q1CQ5`Q!t<$!#G%MYp!#[N&Q!#G%&O2O4g01KlS5aQ1vQ!x{$!zf4Q5ZO4Q4tO3S5bp!#CYG!s/2H!~M7!#WA4!s%14n!z_%cO1S5d!zo,eO1!s$KS5f!~x-f!~+&!vf$g!#3$+45O1S5h!#3$,h!#3$%iQ5i!#3$+5eO1S5j!#3'+5j!~~'<Xg06>Gg06@6!~~-!#]u+XO2S5k!#316YQ!#3%;4;!~v&!$QR&!~q51I!}j&Y!y;/lO4Q5WO3S5m!#3'?Q!xe%!#7r-!~y/n!#Ig5;!u'$k!tb05bO3!y-RE!xz4EQ3XO!x<Bo!x<-o!#86$5gQ4G!s%$!wm%F!#7j,F!we'Aeg06CTg06EC!we0!#[B0X!#~c'!wj2n!wj=1g!wj&F!#7X7!vM$!xt+YO2!vW1mO3!wgA4dQ5ZQ1=!#Pf-!s7%3S5pQ4hQ5p!#Q+05l!sD&q!sD$q!#Pw@24O1S5r!w%,sQ26fE!u\8!vM3Z!vM%!uoGZ!uo2!{+;Z!{+/t!#;H8B!#R&&3!v[,W!v`$!v[%U!#R0,5t!v'&uQ4qQ!#Q~$5sfF!uVH[!uVM[O2S5v!$\3,5w!u\>[!u\/x!u\9J!u\0S5y!z_$!ub,!#SRB!#BC1!#77C!s%$5c!}6?!s$;S5z!}N-!#S/%5{Q4wQ5iQ!#Se$!#S]$!tp0EQ!#7|+!sm%|!#Sv+5|!sm&}g06G2S5~g06HaS60g06JPS61p+01P!}~&5wQ53Q56Q!#QO'!wb-\!z:/S6!$eS%63Q5@Q!#O>$!sS-]!sS14!#OH,!#b~4WQ2Q!#bk465!#bkN!#?J>!#@#%n!#@#$66Q2s!#`q,6!$[lZ!#cUFk!t7/8O7S69!t<,!u&FlQ!#L=%nO3!#BU+!~^&3S6:!#R406;!#b+[!#h}%f!#d<-6<f0O3S6=Q1?f3!$YU$!#i2$6>!sX+Q1<!$Yl$!x_/?!#QS$6@!#B6D!$Hz++01^!#46$^Q1=f3!#4;%S6A!#QS<5w!#OH$6BQ5MQ5w!uH,!yVP!xsE!x#/!$8z[6:!#G;G6:Q2kQ!#Qk-6C!xG[6=Q6>!$4e+6?!#Fw$6?!#Q}@!wg;\!wg%\Q1=f!s7$T!#G',6!#A?6!#;[+6DfFQ!#7$J!#713!#@e:S6!#v+'@Q6E!#@]'!#QK%DQ1A!#v_$6!#@b'DQ6!#@b$Q4Ig06L?g06Mng06O]!#5e-1=Q!#@S46D!#@S'G!#:854K!#:O5!#;\6\!#;\@6!#=u>\!}Z/G!#;?7!#[=-\O3!#;L06H!#>/&Y!wS$!#>/$W!#wR1!uu525!um:f0O4Q!s|Bp+01FQ26!#>t5IQ1=O4Q5yO3S6IO2S6Jg05WiS6K!#3m&bQ6JQ1{Q3MO3Q3NO3S6L!$VW'!sE-!$H1,S6M!sH7!$H9,S6N!sH7!$HA1S6O!sL7!$HI&S6P!sE7!$HQ/S6Q!sJ7!$HY&S6R!sE7!$Ha+S6S!sD4!$Hc&S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2!$&['fFQ6I!|^$B!uP%[Q41!sD&3NQ41!$zS%3NO2S6\Q3mfF!sU+2S6]f=O6S6^!t['U!s+$1g03L=S6_!t'/2f0Q6]i2_1en10112:00021012_0!$5j$e!sl&6[!s5&3m!uR$!t=,`Q3o!u%2!$'m'!tJ'Q6_Q1{!s\/af0Q6`!tC41!t4&6LeQ6KQ6MQ6Z!v73WO3S6bQ3~!#]-%!y`$Q3~!v5%!yo&2S6c!v8&!w1$df>O6S6e!tg6!sz%!v%$d!u|5!zg'!v#+b!s8,!v&&!t/$f!u},W!ux>!sR$gf0Q6f!us5!t$,6M!uv%NQ6Y!uv220O3S6hQ3|!uv,tpQ3|!uv,t!uv$i!uv%20O2S6jf?O6S6k!uv920!uv%j!uv9t!uv/h!s8,!uv%!t/%l!uv+!$>>/!uv2!sR%mf0Q6l!uv9!t$%6N!uv%OQ6X!uv3!{z$nQ3z!s?'!~d'Q3z!%'V&!~w+2S6o!u~&!s3$pf@O6S6q!u~:!{y&p!{t6!#3s,!v&+n!s<1!v-&!t7$r!v-,!{x>!sR%sf0Q6r!{s6!t+06O!v2%PQ6W!v2233O3S6tQ3x!#3-&UQ3x!#3-&UO2S6u!u|%33O2S6vfAO6S6w!u|933!u|%v!~r7U!uu-t!s5&!un%!t%%x!un+!$Fu/!un2!sR%yf0Q6x!~c7!s}$6P!ug%QQ6V!ug3uO3S6zQ3v!{k'!$Pv%3v!{m'!#lG&S6{!uq&uO2S6|fBO6S6}!uq:u!uq%|!{o7!#8w&!uv+z!s:/!u{&!t3$~!u{,u!u{>uO2S70f0Q6~!{s7!t&,6Q!v$%RQ6U!v$3rO3S71Q3s!xi'YQ3s!xi'YO2S72!uv&rO2S73fCO6S74!uv:r!uv$73!xi7Y!uq,71!s5&!ul&!t%$5!ul,r!ul>!sR$6f0Q75!xi7!s}$6R!ug%SQ6T!#8N2JO3S77Q3p!xi'2pbQ3p!xf'2pbO2S78!#8L%JO2S79fDO6S7:!uk91J!uk%9!xc72pb!um-7!s7+!#8J%!t,$;!#8J+J!#8J=!sR$<f0Q7;!x]7!t#&6Se!uh3YO3S7=Q3l!xQ'\Q3l!xQ'\O2S7>!ud&!x^$?fEO6S7@!ud:Y!ud%?!xQ7\!ub-=!s5&!u`&!t%$A!u`,Y!u`>!sR$Bf0Q7A!xQ7!s}$6TeO4!s$1!%G`\!#BN$O:!vY4IO3S7C!s9$N!#}N%|!$,^'7DQ!#r/$1|Q1=g06QLQ1P!#Gz&!#{|S!#Q%V4Q!$:&/!#{yDtQ!$;w'S7EO7S7F!#RRB4]Q7EO7!#QQBS7!#<&$!#Q<$Ff0O2Q1@f0Q!%Tk%7HQ1?Q4aQ4_!$_`/>S7If0!$LZ+S7J!#P{$!st'!%U3$!%VW&7KQ4d!#QM$]O2S7L!#fM'!s;'3S7MQ4hQ7MO1O2S7N!sH,!#Vw$O3S7O!sH$OO1S7P!zD&3i!#Ww$7Q!#dB&!#WE$_O3S7R!#34%+01`!{E$KQ1Si2`3H!%Up%`!u|$0Q!$<J/!sU$O2S7SQ!$aV$`!u=&f9!sU$`f4f0f3O!%/b$_!$46$hQ7RO1S7Tp+01Vf!#MU$!s%$!$C;:4VO1S7UO2S7V!$k0,R!s/$SQ!%Ad$!#_d3!$0O+^!zYBg05YbS7W!#XaU!$0a$!%;4&O6S7X!#_qZ]!$+?Gr!#YG'!$k2_!#ax%!st'S7Y!su+4^!%<x$!#ZHK@!x0,!#3L%f1O3Q2~!$6]%7Z!|$&1Cf1!%:T&!#5o$ef!%SO+2S7[f4O3S7\!y|1f3O2S7]Q1Cf3f4!#[75!#[=6@!}&+af5f1f4f6O6!#[+&!u,$^f0O1n200112X00021112_1112^!sN$X!{%%!{^%O!#>P'|Q1=O3eO!#>a91IO2f0!#9f%IO2S7^!#GT6|!#9@,C!s5&!#9@%!s[$_!#9@+I!#9@=!sR$`f0Q7_!#GF6!t4-!#S{'!$Vp$!t?%!#Aa02O3S7aQ49!s?'=Q49!#JQ&=O2S7b!#Aa%2O2S7cf9O6S7d!u~932!#<6$c!ut7=!ut-a!s5&!#Aa%!t%$e!#Aa+2!#Aa=!sR$ff0Q7e!ut7=!ut6!$^>$=O3S7geQ7g!u{4?O3S7!|1$!{2&p!$HA$!#;Z&i!#6#+UQ7i!#B5%!$Ur$!v<&?O2S7jf:O6S7!#P`93?!v<%!#P`6!#tf$!v>+h!s7+!v@&!t,$!#P^+!$a2/!v@3!sR$mf0Q7!#P^6!t81!vB,?!#}Z%O3S7neQ7n!vD345O3S7oQ46!s?'!$5K&6!yF'!~3,p!v5%45O2S7qf;O6S7r!v5945!v5%q!yK7!sx&!v8,o!s:/!v;%!t3%s!v;+!$eb/!v;2!sR%tf0Q7s!yU7!t>3!v>+!$gS$!sE'S7ueQ7u!#B93XO3S7vQ4!$a,'tQ43!v<'tO2S7w!#3+%XO2S7xf<O6S7y!v791X!v7%x!v77t!v2-v!s5&!#3R%!t%$z!#3R+X!#3R=!sR${f0Q7z!v,7t!#3R6XO!%cr$S7|eQ7|eO7Q1eQ1=Q1RO2Q4UQ1=O1O6Q!#33$OAOCi2a5Hlas!%IW$a!#>Q&5uO1Q4qQ2{!#}-'!#k+4!#y?-5}Q5~Q60Q!#xM31!$ME%Q5!%Oo$!}p'}!$M+6!$La+f!$L>$S7!#:U%!s<&0!$MO,!$M+&!$JY,80Q7~Q!$M+/!$JT/X`!$M+<!tg$]S81Q2zQ8!#:a$]S82f0Q6!$g;$!$Ld-:!tW%4hQ5;O1S8!t2&!s7$<O!uj+=!$Nr-84Q8!u2+?!$Nn0YA!$L>>i2b1y!to$!$Nv$:S85!ta&84!tx$!%d^$:S86f0Q!#{d1!#J;2!#tkD!#B[967O6S8!#u/N!so;;O6!#t,]!#@Z'88Q6>Q6@!s8+!#t&@Q!#xF;!#x;4!#F|14W!#Fi,Q!#F^>!v|E8!#~^]7E!%\2\!#OA?!$bE$!#Ga&Q68!t6-!#xz$!wuY88!#~%$4_O2Q1?Q!#Dh&!%:S%!%-{'eQ1<!#E#$!#~4,89!#yR$89!#yR8!$AQ<p!#yI/Sp+01T!#EH+O6!sF%5x!#sE$5yO2S8:!$qI%!#5;,p+01Ug01aP!%lx-Q5xO2S8!~W$<p!$,s&@!%iW%8;O2S8=Q2B!sA%1O2Q!%lx,Q2B!sR$CQ8<Q8=Q!%lLDQ2FQ8;Q8;!#:N%8;O2O!tF%!t3,!sB&!tC-S8>O<Q!%o&'5vO1S8?Q2T!te,!u&+5vO2Q1e!su-!#>q'O2S8@!u7:?Q2D!t#$!u<J5vQ5!#cz%!tA$O<!t],!s:$V!#55&A!u@-!t+%0!t+,2T!sy$BQ8Ag054`!v%38>O<!v?%TO4Q8@g055Dp+01^O1!z-&!sS%^!wc%!%od+!#{U%]!uu1B!%N2%!%aL&!s7$!#<k$!xa&BO2S8CQ8B!%aO,8BQ!%oo,8CQ!%oo6!t?&^!t?/O2!t$$!td,p+01_O2S8D!tW3D!tW3DO2S8EQ8D!tW/D!tW0E!tW8p!#V;$O!%qK/!%dI2!#5q7!#UP+!#Ux&7U!u?$3!sG&!#U}'4!$6V$!#Ut?!$v^$!s+5[Q11f5O2f5!$vw+f4!s2-!%B>,f1Q2]O4!#^ACe!#6=Ox!#UhA!%nz$YO2S8FQ2s!$6%&!s=%WO2S8GQ2rO3S8H!#V4+!#7RV8H!%mi0!$a498O6!#W?G!u|Q!t:99!%nGF!v1'8G!$9C&r!$;G$8IO3S8J!v4bJ!v4H:!v4J!t9@FQ2tQ66!t9'!srB!#]aV8IQ2sQ8G!#]a'!#>3Z!u|9;!wvDrQ2k!tN-7!$>cH!%Jo%!#_h'8!s$'!#]ULi2c4__x!%ky$ci2d4__x!%l%$d!#?C%B012B!s+$Ci2e4__p!sT%ei2f4__p!sT%f!#4uBJQ1?f5!#5m$f4!#?f$2O2S8K!#6;-KQ1RO2f6!#6/$!sZ$8!sZ&1Q1<f4Q7[O2S8L!s[/L!s[%9!#6O$@f6!sK$!#No&ef5!#8>+f6!#`+,Q1?f=Q1Cf6f7!sb'5f6!#A/9!#_V=!s+$c!s+$d!#AM$!s+$!%s[%!s+$e!s+$f!$<?3b!tw'!%tx$3!%ua'!#:M+b!#:M130!sK/!sk&O2f1!s4'!#<^%dO1f3f2f4f6f7p+01ZO?!#Br$i2g2z9!s2$gi2h2H!s2%!%tj$E!s+$Fi2i4cstr!s4$i!s+$GO!#i#'!#LSj!{F@5^!#h01!}MC!$c^a!#He$!$c@P!tk+!%RnS!z\$5V!#gV/!$c:+!#\D&!$c0+!#gd$!zG;!#fq'\!$Bv&!$n,%!wu7!#t_D!#sA,7F!uNCQ11Q!#ra$!#r}$1O2!#rh3Q!#rY96!&3b$7LQ!#r'$7OQ7PQ7Qf0Q!#qO3!#s8-!|$$a!#CO2S!t;$!#qf,!#qT-e!s-&!sY/!#qc=!#q['!#4|0!$z@2!#poBQ!#o|~2k!#;_+!#;a[7Y!#;7\v!tqBn!#qo:!#px&!#:KN!#:/%!wU/!#pn/!|;$O2Q7\!#81/6Q1Cf4f5O2S8M!#9+'!#po&4O2Q8M!#8B?!#8<6!$M14aO2!#q+2p+01YO!&+%$!#q1Wp+01PQ!$G,-8:Q!$G,/8!$FA0!sE&!$G,-8O!sH7!$G,-8P!sH7!$G,28Q!sL7!$G,'8R!sE7!$G,08S!sJ7!$G,'8T!sE7!$G,,8U!sD4!$G,'8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\!$G,05y!$G,,8]Q41Q!$FU3Q6_!sN/!$FP$!$/A6!$FK,8]!$FK+8:!$Em,8^!#hX$!tG/!#h]5af0Q8^!$/@6!s|$8!$@K$8OQ8\!uE3WO3S8_Q3~Q!$Eb7!sI%!$EbJ8_!$Eb/8:!#Mk%`!u<,!$Eb8gf0Q8!$HL5!su,8!$?S$8PQ8[!u:220O3S8aQ3|Q!$D~7!sI%!$D~J8a!$D~/8:!$DR$8b!u:+!$D~9mf0Q8b!u:9!su%8!$>~$8QQ8Z!u:3!yh$cQ3zQ!$D:7!sI%!$D:N8c!$D:38:!$Cf$8d!uB,!yg9sf0Q8d!#o;6!sy/8!$>D$8RQ8Y!uF233O3S8eQ3xQ!$C\7!sI%!$C\G8e!$C\+8:!$C0$8f!u8+!$C\9yf0Q8!$LA5!sr&8!$=f$8SQ8X!u13uO3S8gQ3vQ!$Bt7!sI%!$BtL8g!$Bt18:!$BH$8h!u;,!$Bt770f0Q8h!yi7!sw,8S!u@%TQ8W!u@3rO3S8iQ3sQ!$B>7!sI%!$B>G8i!$B>+8:!$Aj$8j!u6,!$B>776f0Q8j!wK7!sr$8T!u1%UQ8V!#4F2JO3S8kQ3pQ!$A\7!sI%!$A\I8k!$A\-8:!$A0$8l!#4D+!$A\77<f0Q8!$O}7!st&8Ue!u-3YO3S8mQ3lQ!$@~7!sI%!$@~G8m!$@~+8:!#]L%n!u&,!$@~77Bf0Q8n!w97!sr$8V!$@sn8:!$@s45y!$@s$8o!s9$N!$@s$6G!$a^'!#h%%x!#Sr+!v>2!$2-$!$1|75x!v>-o!s5&!v>&IO2S8p!v>,!$1|77`f0Q8!#6A41!t%0!#>g'1IO3!s@$S8qeQ8q!u`4gO3S8r!u`/!$f0,!#Km%O!%\]@!%\HI!#_v%4RQ4QO3Q2s!s7'OQ!%\9$4QQ66O3O3!#Q?'!%[}T4TQ1FO2!s1$!%[~%Q6<!u;'!%[y2\!%[y1!x<8g!$7D,gO2!#:[6!vP-5xO2O2S8!#6>-rQ8!#69,1gO2S8t!xV,g!$'$=!tK%8t!x^6!t1/!x^,gO3!s@$S8ueQ8u!x^34;O3S8vQ!x^/<Q1=!xX%!xVi!$wE%!$wk&!xB$!x@]1<!&%q$!#wX+!s9$!xD%!xB7Q1=!x@A4;!x@,4;!x@88;!x,-v!s5&!x,%4;O2S8w!x,+!%mj/!x,2!t8&8w!x,7;!x,64;O3!s@$S8xeQ8x!x,332O3S8yQ49Q!$<47!sI%2!$<4F8y!$<4+8:!$;`$8z!#;W+!$<477ff0Q8!$2K7=!uE6!$<%+8{eQ8{!uE4?O3S8|Q7iQ7!#Fw9!$;=L8|p!$;=,8:!$:i$8}!uI,!$;=77mf0Q8}!#;k5!$;23!uK&!$;2,8~eQ8~!|s45O3S90Q46Q!$:U7!sI%2!$:UK90!$:U18:!$:%$91!zE,!$:U77tf0Q91!wv7!$:J5!zB&!$:J092eQ92!#9-3XO3S93Q43Q!$9w7!sI%2!$9wF93!$9w+8:!$9K$94!#5u+!$9w77{f0Q94!uO7t!#5m6!$9l'95eQ95ep!&-V+FOCi2j5HmorepB012j!#WQ/1!#WQ4Q3mfC!#7B$4O6OA!s6%!~K$5O6OAO<!sH&IO2S96f3O6O@OCi2k2Z!$$=$k!$:c&4p!$:c-4l!%Qv8vQ!%a}%xQ4{Q4|Q4}Q!%a&37}Q81Q82f0Q59Q85Q86f0Q!%[m>!#d>E!#^y85DO6S9!#__C!%W9,9!#gNJ!%V=,!$6@'98Q5HQ5I!$6@BAQ!%Z/;5LQ5M!%dH&1Q!&AG,!&@sD!u_E!&?lD!&?7,!%Y@$!#jSO98Q1?Q5GQ1@!%nP&!&fC$!&>F03O2Q1Cf3!$46G!&>I,!%Y_$fb!%-R-p+01CQ26!zO$O2S99!#_v/99Q!#_v/9:!#]Z/!sE&!#_v-9;!sH7!#_v-9<!sH7!#_v29=!sL7!#_v'9>!sE7!#_v09?!sJ7!#_v'9@!sE7!#_v,9A!sD4!#_v'9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9H!#_v-CQ4t!#_v,9I!%#}2!%#r$C!#_6,9Jf:!#?T7!sp-2f0Q9J!#N[6!#`@,9I!#`@+99!t0/KQ3o!ti2!t@6af0Q9K!t3<9:eQ6KQ9;Q9H!ug3WO3S9L!%#U5!%#G$C!#_Z$9Mf;!u`<!#``$9M!#>S5!#``19L!#``/99!t+&N!u\,!#``<9N!t/?9;!uZ%<Q9G!uZ220O3S9O!%#95!%#'$C!#_z$9Pf<!uZ;!#a$%9P!tQ9!#a$-9O!#a$/99!t+&Q!uZ+!#a$=9Q!t/?9<!uZ%=Q9F!uZ3!zr$R!$~u9!$~c$C!#`>$9Sf=!u^<!zo&S!#>e6!#aL49R!#aL399!t4&T!uf,!#aL<9T!t7C9=!uj%>Q9E!uj233O3S9U!$~U2!$~J$C!#`i$9Vf>!uc;!#ai%9V!|G7!#EC,9U!#ai+99!s~&W!uU+!#ai=9W!t%<9>!uN%?Q9D!uN3uO3S9X!$~<7!$~+$C!#a%$9Yf?!uS<!#b3$9Y!yg7!#b329X!#b3199!t0&Z!u],!#b3<9Z!t3A9?!ub%@Q9C!ub3rO3S9[!$}v2!$}k$C!#aP$9\f@!u]<!#bP$9\!w/7!#bP,9[!#bP+99!s~&]!uS,!#bP<9]!t%<9@!uN%AQ9B!#6V2JO3S9^!$}]4!$}P$C!#ak$9_fA!#6U;!#bo$9_!vz7!#bo/9^!#bo-99!t&&`!#6S+!#bo<9`!t,>9Ae!uM3YO3S9a!$}B2!$}7$C!#b4$9bfB!uK<!#c4$9b!vr7!#c4,9a!#c4+99!s~&c!uG,!#c4<9c!t%<9B!#c4n99!#c42!ti%IO3S9dQ7!~4&p+01XQ!$|y,!s7$g06S:!$|{$!sG&GQ!$y],P!#Y&+!uP$!$4YT!$3L,4^!$22P!$-_'!&]z%4b!$1`=Yp+01Q!#IX%Dp+01Nf0O7!wa'!ud%!$p}$!#N:$!y-:!#e|$96!#8]6!$ol,9d!$pz+99!#O:%e!y-,!#e|<9e!t%B!#Dm'!$po6!#3'$2O3S9f!$po2!$pd$C!#ZS$9gf6!#4Z;!#[S$9g!tX7!#ZP,9f!#[S+99!s~&h!#4Z+!#[S<9h!t%B!#GJ+!#[S'9ieQ9i!ub4?O3S9j!s9$N!$pV'S!$ed'9k!{E,RQ9k!$pV+RO!#7b&?O2S9lf7!v-<!#\<$9!#oz4!t;$R!v0-j!s7+!v2&!t&$m!v2,!#\<<9m!t,D!v4,!#\<%RO3S9neQ9n!v63!#\<$!$pH8!$p8$C!#[T%pf8!uo;!#\^%9!#|j7!#\^3!$p5299!t0&q!uu+!#\^>!#]kG!ux+!#\^2reQ9r!#5:3XO3S9s!$p&2!$ow$C!#[{%tf9!~L<!#\{$9t!ti7!#\{-s!#\{+99!s~&u!~L,!#\{=u!t%B!~L,!#\{+veQ9veO7OCi2l2NZ!{Q$l!#\nBO!&kc$P!s+$O!s+$N!s+$M!s+$L!s+$!#XX$Ji2m3LS!sQ%mi2n3LG!s3%ni2o3LT!s3%oi2p3LA!';d$pi2q3LA1!s3$qi2r3LA!#8k$ri2s3LA!#6y$si2t3LA!$Af$ti2u3LA!#V?$ui2v1R!s1$vi2w3HRm!s3$wi2x3HC!$GB$x!&x[4p+01Ap+01@O2f~f}O5f|O3!#_{$u!s+$!$ra$s!s+$r!s+$q!s+$p!s+$o!s+$!&;T$mO4i2y5Hret!$97$yi2z4Hre!si%zi2{5Hpro!'<K${i2|5Hspa!'<K$|i2}4Hs!'B+%}i2~5Hz!sR'~i303Hs!tA$30i316Hpcei!s`$31i323Hp0!s3$2i334H!s{&33i343Hpb!s3$4i355Hro!sz%35i363Hnx!s3$6i376Hbits!tN$37i385!s6$!s5$8i394HtyD!s4$9i3:4HtyC!s4$:i3;7Hlens15!s7$;i3<7Hcode!ss&<i3=6!s7%!s6$=i3>5Hof!sE&>i3?4Hof!sC%?i3@3Hwf!s3$@i3A3Hc!s3%Ai3B3Hl!s3%BfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OIi3C4C_lfi3D4C_cfi3E4C_wfi3F5C_ofsi3G6!s/$2i3H7C_!u&$i3I8!s1&2i3J8C_!uc%i3K5C_tyCi3L!s/$Di3M6C_bitsi3N7!s0%2i3O4C_nxi3P6C_roomi3Q4C_pbi3R5C_pali3S4C_p0i3T7C_!xH$i3U4C_spi3V6C_zromi3W5C_sp2i3X6C_s!s^$Y6C_p!sC$Z5C_reti3[6!s/$2n>0!s#01!s'%1I113C13D13E13F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[i3\2C'pB213\pB012!&w^$I!s+$J!s+$!'Fp$L!s+$M!s+$N!s+$O!s+$!'Eq%!s+$R!s+$S!s+$T!s+$U!s+$!'ENMi3]2I!tR$3]!s8$9f0O!sT%9o").
Qed.

(* [comment removed for export] *)
Lemma rootmin_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits -> zget_l Rb l kT0 = mx -> zget_l Rb l kT2 = cA 15 ->
  2 <= mx ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kleft M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96196 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#+$Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000]S11O1g001;S12g001[g002;S13Q11O2S14O1S15g002`g004>g0054g006SS16g006mS17g007Og0082S18g008PS19Q!s%1g0095S1:O1O1S1;O1S1<O1S1=O1S1>O1S1?!sA%@O1S1Ag009ZS1Bf!tn%:QS1CQ!sB%DO3g03Q2S1Ep,1pp,8lens_ofsp,5codesp,2pbp,2spp,3vg!s+$tpg03R_S1Fp,2tyO1f5f4O:Q16Q11g00;3S1Gf6f5g03WZS1HO3p,4bitsO3!sK%Q1Gf7f6g03T?S1IO3g05[mp,2lf!tR6O3S1J!sa/8f7g05caS1K!u7$Y9S1L!tJ$5]X!sl?Mg00]]S1Ng00^;S1OQ!s%&!vj&PO1S1QO1S1RO3S1SO3g00]AS1TQ1N!wC$!sO&UQ1JO2g00l^Q1Ug00`Ag00a:g00bgp,4RCa!w4%dG!s4/ef!s4+O4S1Vf8g00hBS1W!w%$g00h_S1X!x[-OQ!xJ%Y!tF%Z!s,%[O2S1\!tb$!xc$]Q!uv$Q1MO2O6g06Tjf9f8f7O3p,1Cg03e=S1^!wu$!v>;p,2nx!wn&p,2cfp,2wf!y,%!xr-ret!v&'!s%2!ve,_O1S1`!s2%a!s,%bO1S1cp,2zcO>Q!tYn!sz%g00n@S1dQ1Vg00ocS1eQ1V!tw-O!tw1!s%/9!s21!u:&fO1S1gO1S1hO1!s$,S1iO1S1jO1S1k!s=/lg011CS1mf>f=O2f<f;O5f:O3f0!zX$1kWS1nQ1Tg00j^S1of0O2S1pg01l2S1qf0g03fjS1rO2O2Q!sQ$Q1o!vA$f1O1O2Q1q!s4+!wI:!s%/!~b&s!s,%t!u;1uO1S1vO2O2pB1000i201ipB1120!y^$nQ1pQ!tc&hLS1w!tc3c!tc0c!tcK!s%5u!tg/!s$7S1xO1!tx,!ts:io!tp3w!tp0!s4%Q!uj/!sp'!sV%!zC+O2!s9$W!#3I62Q1r!sF&o!s;/T!s3'!uy7OQ!#7J$yO1S1z!uQ-2!u<1!sw,O2S1{!s|$2lf!tY1f1O2O1S1|Q1R!x',11s!uD$1Q16g03kQS1}!|p$g03mHO3!v6%!ts0OQ1y!tT'n!#6Y$!}$&!sE$PO1S1~O3!tq${!uh$|Q1~!vZ0!w\-!sg$!tA+o?O3!t>3>O1!sS,!#6M$:O!tA'!vb&!tM&R!w%,2nx!wV,2nxg0416!#9l%O2Q1wO2g021=S20!u:'2pb!sT$1pg042nO2!#90&!sA24SO2O3O2!#:U&469S21p,1pQ1]O2Q1oO3Q1q!tU$1p!tT,!sc$6YO2S22!#4~$!to,zcQ1cO2p,2s!sX+g048?!uf$?O1O2S23!s\,!sO$!|EUx!|:;!s$%S24!v<%6Q11Q21!t4&!uK+!{[%22g049d!tu%23!u[%!v,-;J!#6a&!#:-$:!yD%!s;%!yi'!v<$!s7$!|v%!#8m=!s%C!u'$!s$DS25O2O2g06V\!#?T$gbS26g014KS27O1Q12Q27O1g0157S28Q11f!w=$9g015US2:Q!#C/$163S2;g016WS2<!s;'7BS2=g017aS2>Q2>g018AS2?g018aS2@Q!sQ&Q2=Q!sG$Q!sB$9ES2A!#86$:0S2B!|E$UO2S2Cg01:SS2Dg01;:S2E!sA$:O2S2FO4g01;]S2GO7S2HQ1CQ2>O1Q!t59Q!t0$Q!t'&!|N%O2S2IQ2DQ2FO4Q!sn%JO8g01<`!sj,?O2S2Kg01=Bf0f2g01>4S2Lg01>NS2Mg01>nS2N!xk%!s6$?Nf0f2O2Q2NO3dg01@:!tD$of1O3O4S2Oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125S2P!su$TQ1Uf0O2S2Q!~s-!wv%R!#3p,5S2Sf0Q1JffO2i267__arith!t&$6O!#6D$n!si-g05e@!#D8=2T!{^&TQ1JO2S2!wr$V!sk'JQ1RO2S2W!t#66XS!#@F<!#4|$4S2X!t-&X!sp$O2S2Y!so&2TQ2XO2S2Z!}W'XQ2M!yR$6Z@S2[!#5^'!tg$\!s5,n010!s#$20000S2]!sd$M!s+$[Q2T!vh%^f0Q2T!sR1i271r!vK$7O3S2_O2S2`O2S2aO2S2bO2Q1nQ2VQ2bQ1dQ1VQ!#Au%lQ1mfqfpO2fofnO5fmO3f0!sP'nQ2WQ2a!sY6uftO2fsfrO5fq!sY%!sP%nQ2YQ2`!sY6yfxO2fwfvO5fu!sY%!sP%nQ2ZQ2_!sY6}f|O2f{fzO5fy!sY%!sP%1!vx%f0Q2]O3S2c!sl$RQ1Tf1!xH&dO2S2eQ10!|1%15!sY$AQ1Bp+01CO1Q1DO3S2fQ!#M1QQ!#M++2f1O:S2g!#L#+3f2Q1HO3f6O3S2h!s?,4f3Q1IO3Q1JO3S2i!s@,5f4Q1KO3Q1SO3S2jg04;hS2kg04=MS2lg04?0S2m!sX,6f5g00<US2nO3!#:6$spQ1XQ1bO1S2oO2S2pO3S2qO1Q2lQ!sb5?SS2rO3!uM%O3!sM;A2S2s!sM%t!sM>EOS2tO3!v7,!sQ=FnS2u!u'$!#<Y%!#9B0!#Ho$fO1S2v!#8c,2g03U^S2wQ1U!#CO/O2S2x!t<=HMS2yO3!~u,!sO;IlS2z!vj&!tb39Q!tZ%S2{!t]'S2|!sr=KKS2}O3!yS$!sL%!sI4LjS2~!t=:!#Kv'`!#;`12S30O3!#GP$!s$/!|F1!#L~-OQ1kO1S3!#<J+32Q1mf6f5O2S33p+01Ip+01HO5p+01GO3S34f3Q2q!u$,7f6Q!yB/!s@,8f7Q!y5/!s@,9f8Q!y$3!sD,:f9Q!xs$2x!s=/;f:Q!wt1!sB,<f;Q!wg$2|!s=/=f<Q!w2-!s?,>f=Q!w$$30O3Q1mf?f>O2S35!~n'g01@YS3!sV'@f?Q1=O!#G3$6!#3`$30O3i281zpB0128S37f1g01HgS38Q1mf@f?O2Q1=O2S39g01JGS3:!sp+O6!t\&39!tS%!t:+Af@Q1Q!t:0!u6&!t7';f3Q!t2%Af@O2Q1QO2S3<Q3:!sc+!t,,<!us'!t/+BfA!xp$PO1S3!uK22|!t5,>f5!t5&BfAO2Q3!uA$?Q3:!si$3!u<0?!wA%!t3+CfB!yw$_O1S3@!uD2!x/'!t8'Af7!t8&CfBO2Q3@O2S3BQ3:!sn$3@!t8/B!xo-!t=+DfCQ1`!uB2x!t0,Cf9!t0&DfCO2Q1`O2S3DQ3:!sa+!t0,D!z8%!t'+EfDQ1g!t'1!zx-!t2'Ef;!t2&EfDO2Q1gO2S3FQ3:!sh+!t2,F!{b0!t9+FfEQ1f!vM2!|M%!t5'Gf=!t5&FfEO2Q1fO2S3HQ3:!sd+!t5,H!}3+!t1+GfFQ1;!t14g!t1-If?!t1&GfFO2Q1;O2S3JQ3:!sd+!t1,J!~X+!t1+HfG!xk$:!~7%!wY-!t3-KfA!t3&HfGO2!sW+2S3LQ3:!sk1!t=,L!sk$!t:,IfHQ1<!wc2S!t5,MfC!t5&IfHO2Q1<O2S3NQ3:!sa+!t',N!sa$!t',JfIQ1_!t'2JO3S3O!t-'PfE!t-&JfIO2Q1_O2S3QQ3:!sd+!t-,Q!sd$!t-,KfJQ1z!t-0fO!u2'fG!t#&KfJO2Q1zO2S3RQ3:!s]+!t#,RfNO3g01KlS3SQ1VQ32f<Q26Q14O1S3Tp+01_p+01^p+01]g01MPS3UQ18Q1>O1S3V!#Uj&O!#9_0!s%2O!s5B3=O1S3WO1S3X!#:>1!s$>S3Yg01N3S3Zg01NOS3[Q3VQ3YO2d!uM$O2S3\Q!t~&fO1S3]Q1]Q3ZQ3[Q!s2$!sP$Q3U!s4$U!s@-U!s@+18Q1`O1S3^Q1NQ3XO1S3_!sP'^Q3_!t<&6Z]g06\Lg06^;fJ!wt&2p!wk$!#<:-WQ32!vU$;O1S3`O2Q1mf=g01TkS3aQ14g01UKS3bQ1!xP%YQ1Wf0!t8$O4Q3TO3O2p+01`!we$!#<S$^!xm'!y<'!#CE,!#=M'=!vX,cO2S3d!tj4N!wo4jO1S3eO1S3f!sd,g!u%$Q!t|$Q!tw-f0!toG!z$%gf<!sg5Q3d!sh&S3h!z<2!wm$!z/>!#ei4!s>29!sG1!s%2Q!yu5i!s93!s$=S3j!y&'VQ3j!yT&\!yq'NQ!{D%k!yy,3k!z;0N!z`&l!sH-l!sH$S3m!sK$!z>%iO1S3n!z>-n!z>'_jg06aYg06cH!z>+1J!z>7gQ!z6+!wJ49!v%$S3o!z4%1X!#6^%O4Q3h!xHG!#D[-!yK,!x\5!t0$!to$!t12S3p!xiR!xH2s!wn?q!wn-q!wn519Q3!|6$S3r!wQ-r!ws0o!#30,o!wk&s!wk,1:O1!wh,!s7&!sM&tg06e7g06ffg06hUfJ!vU4!vX%e!u',!vZ6W!s}+4Q3pO3S3u!vRU!s>%t!vH;v!vH-v!vH6_O1S3w!vC-w!uZ&xQ3sQ!u`$jDg06l3g06mbfJg06oQg03PRS3yQ1JO1S3z!vO+1m!~p6P!u^/uO3S3{O2S3|Q!#:;3fOg01aPg03P8S3}Q3yg00gES3~!yz$!#^6'40O1S41Q3zO2Q1Tg03]YS42Q1oQ40O2S43Q!s4%1JO2S44O2g01b[g01f0S45!wD$}g01b;S46!sg%^6Q41Q43g01eKS47Q11Q!sP%11Q3yQ11f0i291x!|6$9Q4!}Q$!t4$f0O2!s<%S48g03^XS49Q40Q40Q2L!sM$!tc$:O<Q3zQ44Q!t,9!t$,48Q49!ui$J!sh&!u?%;O<O<g03_ES4<!uV'Q20Q1n!#h}$!sN&=!#>[%44Q1J!#i_$!#]s'oO2!sD-oO3O2O2!s2$1Q!s{%40!s{2!u5%>!s]'3Q40!s{-40!s{03!s{-3Q11p-0!s%+!uf&11Q3aQ27g03_gS4?g03`SS4@Q11g03a<S4!#d~%_oS4BQ!s%$g01`NS4C!{=$4D!xu%EQ!s[+e!s-%bN!t/$!#4<&Q!sp$Q4DO2S4FO3!s6'CO2S4GO3O3g03boS4HO2Q26Q27!#F6$!#gn&3c[S4IQ11Q!#gt$2O2S4Jf!s5'3O2O4Q!#g}%Q2;!#gH8205S4K!#gd9jLS4L!s^;YS4M!sB7f5O6S4N!#gSAFg03d9S4Og01`m!s9$!#hP$!#H='4PQ2IO3S4Q!#gh%O7Q!t\9!t9A4QQ2D!#hl&oO2S4R!sw&Q!u7:6O6!t<$!#im'!vZ8Q!vU9!tr;!t::7O6!vHB!v5%9!v5+SQ4OQ4P!v3bPQ2DQ!v$D8!v$I!u7AC!t9$!u#'!#mcIF!s[$S!#mS&4TO8O8O8Q2KQ2O!#lJ$!#l>$!#l5$pB0125i2:4__x!#5G$:i2;4__x!#>{$;i2<4__p!#lW$<i2=4__p!sP%=i2>4__p!sP%>i2?4__p!sz%?!#3%820Q1nf3!#N<'3~f2!#8R-U!#42-U!z6$f4O2!#4j&f!#M8%f2f3O3S4V!sS'f3!sR%7!#^a$TQ1Uf4!s0$f3f4!#{+,!s+/125!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f!#z%%!t2%3Q!#70&f1!s6&>Q1Jf3f1f2f4p+01\O:!#o/$i2@3z17!s3$@i2A3H!s3&Ai2B3z16!s3$Bi2C3H!s3&CO4!vF$!#4e$!#4c&Q29!#4@AQ!#su,!{?W!#s|%I!z+'!sSBg01k0S4W!#tV+O7!y|C!s`$Q!#q50!xj,Q1q!s3'f!$+M25f0Q1Jp+01XO!t#%6!vCZ!|JE!#5G%RO2S4X!|U+Y!~%D!wEEHQ4YO7!}DE!tN$Tf0!tS&Z!{5&!|-$[!v]'Uf!{O%f2!sM&\!{K4!vV'fZ!vX%3!vX,!wJ0f0O2S4]Q1qf0!wV,O2S4^!}r&!w/3!#<+$!s+529f1g01C[S4_!uw$O4f1Q!s2D!w|C!{6^!#8S$=O2S4`!{AH4`Q4W!{n,!#6v,!#8993O6!x?C!#69$!vj&4^f2!#403<!#3j&!$=N'f2O!#3u$f2f1!x%'pB!#xK$D2jj!s{$DfJg05WiS4a!sf'GQ3|Q3TQ2nO3Q2pO3S4b!x^$!sE2!#lR,S4c!sH7!#lZ,S4d!sH7!#lb1S4e!sL7!#lj&S4f!sE7!#lr/S4g!sJ7!#lz&S4h!sE7!#m&+S4i!sD4!#m/&S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2!#`Y+<Q3{!#B3'3S4qQ3K!#\%+3K!#I9%2pO2S4rQ38f<!#Bb-sf!#`\+17!s+$1g03L=S4t!t$/2f0Q4si2E1en10112900021012E0!#e6$e!#HR&q!s5&38Q3|!t:/uQ3:!t~2!tJ4Q4tQ3T!s\/vf0Q4u!tC41!t4&4beQ4aQ4cQ4p!v43;O3S4wQ3I!s?%!y]%Q3I!v2%!yl&2S4x!v5&;O2S4yf4!td9!sw$!u~$y!uy5!za'!u|+w!s8,!v#&!t+$z!uz,;!uu>!sR${f0Q4z!up5!t$,4c!us%dQ4o!us3fO3S4|Q3G!us,tpQ3G!us,t!us$}!us&fO2S4~f5!us<f!us%~!us9t!us/|!s8,!us&fO2S50!us,f!us>!sR$1f0Q50!us9!t$%4d!us%eQ4n!us3gO3S52Q3E!s?'!~['Q3E!#R3&!~n+2S53!u{&gO2S54f6!u{<g!u{$54!{k6!#3g,!v#'52!s<1!v'&!t4$5!v',g!v'>!sR$6f0Q55!{j6!t+04e!v/%fQ4m!v/3`O3S57Q3C!~z'xQ3C!~z'xO2S58!uy&`O2S59f7!uy<`!uy%9!~f7x!ur-7!s5&!uk&!s~$:!uk,`!uk>!sR$;f0Q5:!~W7!s}$4f!ud%gQ4l!ud23@O3S5<Q3A!{b'!$CV%3A!{d'!$F0&S5=!un%3@O2S5>f8!un;3@!un%>!{f7!#8e&!us+<!s:/!ux%!t0%?!ux+!#yU/!ux2!sR%@f0Q5?!{j7!t&,4g!u}%hQ4k!u}3=O3S5AQ3>!xc'|Q3>!xc'|O2S5B!us&=O2S5Cf9!us<=!us%C!xc7|!un-A!s5&!ui&!s~$D!ui,=!ui>!sR$Ef0Q5D!xc7!s}$4h!ud%iQ4j!{I3QO3S5FQ3;!xc'2pbQ3;!x`'2pbO2S5G!{M&QO2S5Hf:!{M<Q!uh%H!x]72pb!uj-F!s7+!{Q&!t&$I!{Q,Q!{Q>!sR$Jf0Q5I!xW7!t#&4ie!ue3!xK$KQ37!s?&30Q37!xK&30O2S5L!ua&!vw$Mf;!ua<!xK&M!xK630!u_-K!s5&!u]&!s~$N!u],!xK>!sR%Of0Q5N!xK6!s}%4jeO4!s$1!$:c\!#B3$O:!vV4PO3S5!$CL$6!#|H%!#Ji%3S5Q!#nG$S5R!#8t&!#UI'5S!v\:P!v\$!w1%PO2!#8h6!t/'!vh+P!s:/!vm&PO2S5T!vm,P!vm>!sR$Uf0Q5T!#8d6!t>3!#E:&g05_DS5VO3!uk/WeQ5W!vF4YO3S5X!vF0WQ1\Q2wQ1U!v6/YO2S5Z!#qz'!#RNA!#LB=g01<=S5[Q!#RB%BQ11Q3cO2O3Q4OQ!s?%!sE21[O2O3g04I!#Te$CQ2IO3O3!#MZ'!#QwC!ul%Wf0!t9$!$=X$f0!t#$Q5YO2O3!#QY&!$R|$1!#QT&!x{8Y!x{-Y!x{85Z!xv-X!s5&!xq&!vi$\!xq,Y!xq>!t8%5\!xn6!t1/!xi,3V;O3!sB$S5]eQ5]!xa33oO3S5^Q!xa-40!xF+4:!ui93o!ui,3o!ui84!#3K-^!s5&!#8p%oO2S5_!#8p+o!#8p=!t8%5_!ui6!t1/!{T-`cO!#mG$S5`eQ5`!{L4_O3S5aQ3P!s?'JQ3PQ4;!x1&_O2S5bf1!#69;_!ta%b!~T7J!ul-a!s5&!xW&!s~$c!xW,_!xW>!sR$df0Q5c!~J7J!uo5!$H`,5eeQ5e!um4zO3S5fQ!xX,fP!$4%'5g!sT%fOQ5g!#5]$fOO2!v0&zO2S5hf0!v0<z!v0%h!v05fO!v/-f!s4%!v-&!s|$i!v-,z!v->!sR$jf0Q5i!v-5!t2/!v,,HO3fOO3S5keQ5k!{^4WO3S5lQ5RQ!#83:3W!{K-W!#83Il!#8343WO2S5m!{U,W!{U>!sR$nf0Q5m!#83QbBS5o!#830peQ5p!xv4<O3S5qQ3M!s?'SQ3M!#;A&SO2S5!#V1&<O2S5sf2!xf<<!xf%s!v97S!v4-q!s5&!xh&!s~$t!xh,<!xh>!sR$uf0Q5t!v/7S!xi7!$Q8'5veQ5vep+01V!$SE+!$S&[0Q3T!$y1&Q1Gf1Q3TQ5VO3Q2TO!$I%,2!}F0!s>,3!zW+S!s=/4!sm$!x&0!sC,5!uH0Q2k!$Nh3Q!#_7/5wO1!sI9!$S'@Q!#_<1!sI;!$R{DQ!#_>-!sF;!$R%BQ!#_@-!sF;!$QQ<Q!#_B-O!$PvJ!$2,-!$7,%S5!$i6'S5yQ1m!t&$!$4>$fp+01e!$4>$dO3f5Q5w!tR,7!w;3!sA,8!w33!sA,9!w'7!sE,:!v{0!s>,;!vs5!sC,<!vk0!s>,=!vc2!s@,>!v^0Q1mf?!ul$S5z!|U+!#3\'@Q!#Ic$3Q37f1Q!$P`%!sV$!#Iz%{Q3:!sM,!~I+5{!$P]2!sI$QO3Q!$PF-!sp&QO2S5|Q3:!sM,!sp,|!$PH4Q!#Pn$3S5}Q!$P--!u?&~!#Q3$60Q3:!sS-6!#>5+60!$P62!sL$@O3Q!$Ol-!tm%3@O2S62Q3:!sM,!sp,2!$On7!u=$`O3Q!$OY-!ud&`O2S63Q3:!sM,!su,3!$O[2!sI$gO3Q!$O?-!sp&gO2S64Q3:!sM,!sp,4!$OA9!sP$fO3Q!$O%-!sw&fO2S65Q3:!sM,!sw,5p!$O'4!sL$;O3Q!$Nk-!ss&;O2S66Q3:!sM,!ss,6p!$Nm4!sL$!$Nn'!$NX-!sx&!#gl'67Q3:!sW2!t&,7!$NZ2!sN$<O3Q!$NE-!sz&<O2S68Q3:!sM,!sp,8!$NG2!xn$WO3Q5R!$N/+!y=&WO2S69Q3:!sM,!sp,9!#8O,!su+K!t@$!$N71l!$N74!ty&zO2S6:Q3:!s_,!t/,:fk!t%/L!sH$_O3Q3PfI!so&L!so&_O2S6;Q3:!sM,!so,;!$P'1M!sI$P!ts0Q2T!#E6'6<fK!t-&M!t-&PO2S6=Q3:!sc,!t-,=!sc$g071HS6>Q2TfnO2g071jS6?Q1q!s8&Q1TfnQ2TO2!$mk%!$|0$!s2%oO2Q2MQ!sV+!${'$fp!sV%!#8P-5yQ5~p+02Bp+02AO5p+02@O3f1!sa&qO2g05L>S6@Q2N!sY%fB!$>M$!s[&!sY$!$A599!s57!s>2!s/%Z!$AM8!s$3S6A!$A]+6A!$A8$6Bg072NS6CQ3x!$Ah,YO1S6D!$Ah+6D!sV&E!$Px%3@O1S6F!sS$<O1S6G!sS&6FQ6G!sS&Hg073@S6Ig074oS6Jg076^S6Kf!#hF&2T!xk&2M!wH$!xq$5O2S6LQ21Q38fC!z]$!s;$O2S6MQ2N!$PP0fr!si2Q2T!sj&NQ6LO2S6O!s[4!tG2f0Q21fs!t4+P!t4A^!sE/11!s%$n!ss,!$#g$6Q!sL$Q1qf2f1O2S6!$x?%Q1q!sI%!sX,!sG&S!s~&1000S6TQ6R!sI,3f!th$U!sI-g078M!sq%f0n20!$uh&12!s-%0i2F1m!tu$Fi2G1n!s1$GS6V!u'&6TpB112F!s+$GS6W!}7$fs!sE&!$%\9J!$$y-S6X!$,zb4W!$7F,6!$,o+6Y!$#nG:S6Z!wK'qf0!vh%[!w'%!$0D1!$53$S6\f0ftQ2Tf2!$#o&O3i2H2H0!s4$HQ21fr!yZ&]g05V@S6^!xp%!$0qT!$'s:JQ4YO7S6_!$4U_4R!%%S/!w3G!#^O$!{Q$!$+B&S6`!$1;GnQ4]Q4ZO2S6a!$0B&of!$4[$f!sz&!$4V1fsfq!$4R&O2S6bO6Q6NQ6^Q2T!$;S/3aQ27Q4?!$Fl$Q!$Fu&Q4FQ!$FC$Q!$F>8!$1,0!zV%f2!s65JO4!$0tP!viGE!u0$=O2S6c!$?~3!x~P!$0\94!$C]B6cQ2DQ!$7@'!tN\2JQ4N!sd-6`!$A_F!}8%!s+$<!s+$=!xB06[!$@l$4\O2!$6b12O2S6df5!s?,of3!y_%3!y_3!$@2<!$@+%f0Q2U!t+/sO2fsQ2Tf1fqp+01BO7!zA'O6Q38fB!#A+%ef6!s7+PO2S6ff4O6p+028Q5~Q!$3M-5~Q3!#S<-6!$1P0!sE&!$3M-6h!sH7!$3M-6i!sH7!$3M26j!sL7!$3M'6k!sE7!$3M06l!sJ7!$3M'6m!sE7!$3M,6!sD5!$3M'6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6u!$3M-BQ!#H%-S6v!$3M2!$3B$B!#Hb-wf9O6S6x!tP'!#[4'vf0Q6w!#\75!$3--6v!$3-+5~!s~/y!#O,'1!$3-=!t3$y!t3<6!#|F$6hQ6u!u]3;O3S6z!$2v5!$2h$B!#L9%{f:O6S6|!tI4{f0Q6{!tI5p!$2c16zp!$2c-5~!t#&}!uW,!$2c8!t/$}!t/?6!#|7$6iQ6t!uU3fO3S6~!$2X5!$2J$B!#O]$70f;O6S71!tL351f0Q70!tL9!$2E-6~p!$2E-5~!t#&2!uU,!$2E7!t/%2!t/?6i!uU%jQ6s!uU3gO3S73!$2:9!$2$$B!#S1$74f<O6S75!tP46f0Q7!$1{I73!$1{35~!t/&6!ua,!$1{7!t7%6!t7C6j!ue%kQ6r!ue3`O3S7!$1p3!$1e$B!#V[$78f=O6S79!tM4;f0Q78!|37!$1`,7!$1`,5~!sy&:!uP,!$1`7!t%%:!t%<6k!uI%lQ6q!uI23@O3S7;!$1U7!$1E$B!#Yz$7<f>O6S7=!tK4@f0Q7<!yX7!$1@27;!$1@15~!t'&>!uX+!$1@8!t3%!$2MA6l!u]%mQ6!$?e&5}!$1$2!$0u$B!#?w$7?f?O6S7@!t>4Ef0Q7?!vp7!$0p-}!s5&60Q6!#u-5!sl$60!sl<6m!u#%nQ6o!z%3QO3S7A!$0P4!$0C$B!#`F$7Bf@O6S7C!tH4Jf0Q7B!vN7!$0>/7A!$0>-5~!s}&D!z/,!$0>7!t,%D!t,>6ne!uH3=O3S7E!$032!$0$$B!#cX$7FfAO6S7G!t?4Of0Q7F!vh6!$/{-7E!$/{+5~!sy&H!uB,!$/{7!t%%H!t%<6o!$/pn5~Q3TO:eS7If5f4!vB3zO3S7!$x4$6!#[3%X!#[3'7!#>D%frQ!s1'!%I0-Q2]O2S7LQ2]!%I23S7M!s{,sf0!#U@2]Q11Q6!#CO&38fa!#ys$1O3S7N!s=,E!s=%2O3S7O!#Zc%!%XM'f4Q7MO3i2I1HpB112Ii2J3YA7!s3$Ji2K3X!s3&Ki2L4Hr7b!s4$Li2M2r7!ta$M!#G&0!uK$Q1T!tq$!%Ls$7P!t^,`!#XH%]O3S7Q!s>,D!s>/R!tw%!v>&SQ6>!s4,TQ6?Q7S!t0&2TO2S7UQ7LO3S7VQ7L!#^$%7SQ7U!t,&!%N%&f1!w07O3S7W!sP']!sP&2!wZ9XO3i2N4RTEQ!u~$Nf1!tZ$!t5+!u5$YQ1!$1}[Q2FQ4O!#RZ-!#Kp>S7Z!z9-!y<%1!s>$[!%Lu$!$0~%!sT$N!s+$Hf0O1!v:1TO3S7\!so$!u-5!#XYD4T!$ix_4SQ!$b@-!$ixK4O!#YX,7]!#O=J!u]&1T!#YL%7^Q6RQ4V!#NP:f0!z:%f2f6O4!vm9i2O1bn200212O000010211000!s'$fyO1i2P2b!#Z#$P!s+$!%9A$I!s+$J!s+$K!s+$LfrfqfpfSf6f0!#|Q&fr!}^$eQ2XfsO6Q!#OG%!#5n2jf0Q6!$V`7X!#6q,J!s5&!#6q%zO2S7_!#6q+!$,S7!t%$7_!t%B!#M\'1HO3!t4'!s@&!#>j%WO3S7`Q!#6,-!%XS$5Ta!$~g07aQ1o!s6'!}>3!%G>+7c!t1'!#4,%7cg078m!ss0g079OS7d!tv'!sA,3S7eQ7aO2Q7aQ2MQ7dQ7!uE+!#5#&!#3B%!t];O3f1!s\$!$hzv4O!$ku,!$hlL!$ddB4O!$u5+!$hzH5QQ4[!v821o!#f4&!$h]41p+02?O!$cZ+12Ef0O1g05KeQ7eO!#ea5!#][$!#5~II!v:1!u7:!u$3!xf'f0!tg-Gf0O1n1!}u$127!{F$112E1112G!}e'2127!#E`%WO2S7ff7O6S7g!|:4nf0Q7f!|:67!#CN-`!s5&!#G{%!sy$h!#G{+!$517!t%%h!t%B!}=+5oO3!s@%f8Q2PQ!%d|%p+02;!$pp+!$q\,JO2S7ieQ!s&2S7jO8OC!#4`$f0O1Q1Tfq!#sD$6@g05MdS7k!#rk=6BQ!#qB$6EQ6HQ6IQ6JQ!#p?96MQ7k!#ne<6O!sE4!se1P!se@2^!sE/!vt%!#oL'6Q!sC$Q1T!#k+$S7l!#oC%7^!sI'S!sf&1000S7mQ7l!s@'U!s@-g07:2!#o'@Q1y!tT$!$MK$9S7n!t]&7m!|U$!#?G$9S7o!#n~@!#=6O4T!#n<I7p!t\'^Q!u|'!#;\-S7q!te%t!#n,-!s-$HQ6]Q!#j0/!sq&!#j&;!#>E$BQ4CO1O2!#j7A!#qQa4S!#h$/!#g~]T!#g~3!#?eM2dQ!%hk$7l!#gR-2!#gR$!#xh'7r!#?}=1JQ2Tf}!#g0$!#@$%O2!#>]+!#ft$!%C]5!$70,7s!}g8!%HzG!s2+a!#}6=7t!#}6+7t!%?m'6E!#}1&^!%Bn,^!%Bn'7ug07:Rg07<Ag07>0!#322!%G907s!%G9'C!%?k3z!$QJ%o!%N?,S7vp+02C!uo$!$$u$A!#3\8!%Mv=!s%8OQ!&2Y0!s$1!tp:!%N8,S7w!th<!#l0$!$6z$!u[42T!%N:&7xO2S7y!#lV/7yQ!#lV/7z!#j:/!sE&!#lV-7{!sH7!#lV-7|!sH7!#lV27}!sL7!#lV'7~!sE7!#lV080!sJ7!#lV'81!sE7!#lV,82!sD4!#lV'83O2S84O2S85O2S86O2S87O2S88O2S89!#lV07x!#lV,8:Q3KQ!#l15t!sN/2!#l>F8:!#l>+7y!#l>,8;!#>R$!tG/!#l>98;!t3<7zeQ4aQ7{Q89!uE3;O3S8<Q3IQ!#ks5!u@%!$w`$!#k{F8<!#k{/7y!#k{$8=!u<,!#k{<8=!t/?7{!u:%|Q88!u:3fO3S8>Q3GQ!#kX4!u:&!$w#$!#k`F8>!#k`/7y!#k`$8?!u:,!#k`<8?!t/?7|!u:%}Q87!u:3gO3S8@Q3EQ!#k94!u:&!$v>$!#kAJ8@!#kA37y!#kA$8A!uB,!#kA<8A!t7C7}!uF%~Q86!uF3`O3S8BQ3CQ!#jy4!uF&!$uc$!#k%C8B!#k%+7y!#k%$8C!u8,!#k%<8C!t%<7~!u1$80Q85!u123@O3S8DQ3AQ!#j\4!u1%!$t~%!#jdH8D!#jd17y!#jd$8E!u;+!#jd=8E!t3A80!u@%1Q84!u@3=O3S8FQ3>Q!#jQ4!u@&!$n~$!#jYC8F!$tK+7y!#kT$8G!u6,!#f%8Ef0Q8G!t%<81!u1%2Q83!yV3QO3S8HQ3;Q!#jL4!yV&!$sl$!#jTE8H!#jT-7y!#jT$8I!yZ,!#jT<8I!t,>82e!u-3!w9$JQ37Q!#j44!u-&!w9&!#j<B8J!#j<+7y!#j<$8K!u&,!#j<<8K!t%<83!#j<n7yQ!$s-1!ti%_O3S8L!$g@8B!$G9$8M!%/U9!sf%2f0Q8!$vS6!$f2-8L!$g@+7y!s~&N!v@,!$g@75df0Q8N!t%B!#>i'!$g5+8OeQ8O!ub4PO3S8PQ6<!#Dg+6<!$~g&TO2!#HW&!u`9!$uW$6!#V-62T!u`-P!s5&!u`&PO2S8Q!u`,!$uF75Uf0Q8Q!t%B!u`+!$_g'S8ReQ8R!u`4zO3S8S!#o2+!#nb,!&9?$!#nc97NQ7O!%N>$!$JQ$!vF'7MO3S8!$BO$I!#n3$!#n+$!#m|$!st$MQ7PQ7QQ7RQ7UQ7TQ!#lU4!#l-+TQ7X!#i{%!#kb%!#kT$!#S?W6Y!#iOb!$?l/!sr'!#hzS6[Q1T!$G5$!#hwA]Q2T!#hw>!vK$\Q7ZQ!#m7$T!#m7:!#iC?!sY$!#i=P8T!#i3'!{m9!$o_$!#i4C8S!#i4+7y!#i4$8U!{m,!#i4<8U!t%B!~O,!#i477x!#i4$8VQ7cQ!#a,4!#<<%!$oQ$!#a5C8V!#a5+7y!#a5$8W!#<<+!#a5<8W!t%B!~,,!#a5'!}~3<O3S8X!$nw25!$9[&<O2S8Yf8O6S8Z!wv:!$no$8Y!#6D6!$ma,8X!$no+7y!t%&[!wv,!$no75uf0Q8[!t%B!wv,!$nd'8\eQ8\eQ7jO8Q1WQ2TQ1oO2g04IXS8]!{V$!#Xg'OA!#cY-!{W<!{S/i2R3YT!{f%Ri2S3YT!sF%S!s+$Ji2T3YT!~#%Ti2U3YT!~:%Ui2V4LSP!sT%Vi2W4LG!s4&Wi2X4LT!s4&Xi2Y3LA!%[,$Yi2Z3LA8!s3$Zi2[3LA9!s3$[i2\4LA1!s[%\i2]4LA1!th%]i2^4LA1!tI%^i2_2R!sN%_!$ZK3zp+01op+01n!$kE$mO3e!v4$^!s+$]!s+$\!s+$[!s+$Z!s+$Y!s+$X!s+$W!s+$VO!#4i$U!s+$T!~p-S!s+$Ri2`3HP!%aJ$`i2a2R'!s2$aOGOAOAQ!$~h$OA!x#$pQ3_O2g01\X!&%@$2oQ3_Q3c!$v]&W!s8%O2O2O5O6Q!%Mb$OA!u^$Ki2b3X!wb&bi2c3X!wO&ci2d3LS!x>%di2e3LG!s3%ei2f3LT!s3%fi2g3LA!sg%gi2h3LA!v{%hi2i3LA!st%ii2j3LA!x_%ji2k3LA!#6x$ki2l3LA5!s3$li2m1R!s1$m!wH032Q3!w<$Rp+01Q!wH%P!wH'l!s+$k!s+$!%Tw$i!s+$h!s+$g!s+$f!s+$!sV%d!wH&c!s+$b!s+$Ki2n3HP!w0%ni2o3Hh!s3%oi2p2l!%u&$pi2q2R!s2%q!s+$Li2r3H!$'h%r!s+$!$-6$cQ!&Ln02fQ2gQ2hQ2iQ2jQ34!$Kf7!#:O0p!s+$q!s>4M!$w;4p+0!&Mr$A!#]R,8^O1!sN>!$wE>!sN/!$wJ>!sN/!$wOB!sR/!$wT;!sK/!$wY@!sP/!$w^;!sK/!$wc:!sJ/!$whJlQ1m!s^,!$wD$@f~O5f}O3f{Q8^!t,0C!sR$!$wC8p+01D!sK$!$wH8p+01E!sK$!$wM<p+01F!sO$!$wR5p+0!sH&!$wW:p+01H!sM$!$w\5p!&Ko'!$wa7p+0!%gs$I!$wf/p+01K!sB$O2S8_!$wk3p+01L!sK$!$wp2!s@,O!$wu%8`Q3:!sW2!#;T'8`!$wz0p+01M!sS$!$x#2!s@,O!$x+%8a!t#&!sW-!t#,a!$x12p+01N!sU$Q3!u&$!$x3'!s@,!&IA&8b!t%&!sW-!t%,b!$x70p+01O!sS$!$x<2!s@,!$xA&8c!t#&!sW-!t#,c!$xF5p+01P!sX$!$xK2!s@,O!$xP%8d!t+&!sW-!t+,d!$xU0p+01Q!sS$!$xZ2!s@,O!$x_%8e!t#&!sW-!t#,e!$xd7p!#8@'!$xi2!s@,O!$xn%8f!t-&!sW-!t-,fp!$xs2p+01S!sV$!$xx2!s@,O!$x}%8g!t&&!sW-!t&,gp!$y&2p+01T!sV$!#hZ+!$y/,!sE,O!$y4-8h!t4&!sa3!t9,h!$y90p+01U!sX$!$y>&p!{,$!t4+!sC%O!$yF%8i!t/&!sZ-!t&,i!$yK0p+01V!sS$!$wV&p!z,%!t&'!sC%O!$w^%8j!t&&!sZ-!t&,j!$wc0p+01W!sS$!$y]2!'-G'S8!#=f$8p!yD$!tD+!s]%O!$ym%8l!tD&!st-!tD,l!'/=+6>!&fu-!$wH$!&g//8mQ1TQ1J!&v0'S8nQ2\O3Q2\!#SI%8mQ8!#pL&!$@x&!$E6&!$4h$!&gr;8oO2Q8o!$AI5!ur-!sl&3!sl;O3Q!&e%<_O!&e%$Q!&d>3z!&d>$!s<,4f3!xA%!%8905f4!y\%!xu$!#B\23p+01ep+01d!#B\$c!$4@3!#@PCS8p!#@S/!#<?15~p+01\p+01[!t2%ZO3i2s4STEP!sY$s!#WV'8m!wO8!x++!vb'!w798kQ!tY2!$|T'1l!#}~&!tX&!tV$!$|TZ!sA/g!#{3<!s$1S8!&BZ,8!&BZ$S8rQ6CQ6EQ3mQ6Hg07?_S8sg07ANS8tg07C=S8up+01Y!|u%!y\+!$z|,!${]-_!${]+8v!${$4!&G7%!${^+!vp+5O2S8w!${b$8x!s`4!tF6f0Q2!sx$!sb%yO2S8z!tAC!sn&f0O2S8{!sT/6VQ6W!#31'Q1JQ6ZQ6\!$6q$!s\&4!$0:38yQ6^!t2&!$w,U!&$@N!$-cFQ11Q4ZQ4[Q!$-96!$=p$Wp+01UO3S8|!uC&2S8}O6Q8wQ6^!w/-!uFxJ!uFW2R!uF:!w_'lfmO3S8~!uG+90O6Q8Mf7!$0^'!xI,!#_e%!~4'!%Wz'!uh~!uh&_!uhO1nQ6dQ4\O2S91!us5Q!ud'!$>l$!}Z%7If6f7f8O:!#YS%s!s+$!#b8$!$>:$!#9c:1JO2!$4B$!#5263O!#525!$>s$!#529!#3a0Q8sQ8tQ!#3R@8v!$>[4!}u/8x!sF4!sj5z!sjB{!sF/7nQ7o!~S07pQ7q!s8/!~S9!|?'!y~5!&P_5!&qc,92!#8WM!$7W9!&tb'!#84693!#84+93!$7W/mQ7ug07Dlg07F[g07HJ!wT-Q!&WS792!$7@$7vp+01]!u-$!#<4$[!w'9!#=w07w!s]<!$;H$!#j%&1J!}>~!}>%H!}>W4[Q!}39!#6:%!$7t:1J!$7t&94O2S95!}Y+!$7|-!s=$!#YP,96!$5`/!sE&!$7|-97!sH7!$7|-98!sH7!$7|299!sL7!$7|'9:!sE7!$7|09;!sJ7!$7|'9<!sE7!$7|,9=!sD4!$7|'9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9D!$7|094!#LD+S9E!$7|;!sN-!$7|G9E!$7|+95!sb,S9F!#ja$!tG/!#pi5vf0Q9F!t3<96eQ4aQ97Q9D!uE3;O3S9G!$7|;!sI%!$7|J9G!$7|/95!#Q6$9H!u<,!$7|<9H!t/?97!u:%8Q9C!u:3fO3S9I!$7|;!sI%!$7|J9I!$7|/95!#TN$9J!u:,!$7|<9J!t/?98!u:%9Q9B!u:3gO3S9K!$7|;!sI%!$7|N9K!$7|395!#Wr$9L!uB,!$7|<9L!t7C99!uF%:Q9A!uF3`O3S9M!$7|;!sI%!$7|G9M!$7|+95!#[,$9N!u8,!$7|<9N!t%<9:!u1%;Q9@!u123@O3S9O!$7|;!sI%!$7|L9O!$7|195!#^H$9P!u;+!$7|=9P!t3A9;!u@%<Q9?!u@3=O3S9Q!$7|;!sI%!$7|G9Q!$7|+95!#aY$9R!u6,!$7|<9R!t%<9<!u1%=Q9>!yV3QO3S9S!$7|;!sI%!$7|I9S!$7|-95!#dk$9T!yZ,!$7|<9T!t,>9=e!u-3!w9$U!$7|;!sI%!$7|G9U!$7|+95!#gp$9V!u&,!$7|<9V!t%<9>!$7|n95!$7|494!$2^$9W!$7p%!u{9!$+6=!$6\-9W!$7_+95!#^t$9X!u{,!$+6<9X!t%B!#>L'!#`R$JO3S9YeQ9Y!uE4_O3S9Z!$:C5!#H^%!uX9!$:9I9Z!uX1_O2S9[!uX,!$:9<9[!uXL!#^m&S9\eQ9\!uX4<O3S9]Q3MQ!$+77!sI%!$+7G9]!$+7+95!#f7$9^!uE,!$+7<9^!t%B!uE,!#`u&S9_eQ9_eO:!&yZ&oO2Q8]Q1JO1!#MF'!$+/'!#QZ3!$4l<IfH!$ip%!$+A't3LA!%G-$ti2u3L!$#]%ui2v3L!$#]%v!s+$d!s+$e!s+$!'Qx$g!s+$!'P_$i!s+$j!s+$k!s+$l!s+$m!#b/28_p!'AZ4!#~q]2!ux+i2w4MNR!$'C$w!$hN$!$hL'1012!#TF%!vH%i2x2!sR&x!sREy4MX1!$:6$y!sT+1!sT;z3MN!&g3$z!sS?2!sS${5Hret!$,0${i2|4Hret!s4$|i2}5Hpro!%ZO$}i2~5Hspa!vF%~i304Hs!&h6$30i315Hz!sR&31i323Hsp!s3$2i336Hpcei!s`$33i343Hp!t}$34i354H!s{&35i363Hpb!s3$6i375Hro!sz&7i383Hnx!s3$8i396Hbits!tN%9i3:5!s6$!s5$:i3;4HtyD!s4$;i3<4Hty!zo$3<i3=7Hlens!vp%3=i3>7Hcode!ss&>i3?6!s7%!s6$?i3@5Hof!sE&@i3A4Hof!sC%Ai3B3Hw!y/$3Bi3C3Hc!s3%Ci3D3Hl!s3%DfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:!'rY$f6f5f4f3f!$n}$Ii3E4C_lfi3F4C_cfi3G4C_wfi3H5C_ofsi3I6!s/$2i3J7C_!u&$i3K8!s1&2i3L8C_!uc%i3M5C_tyCi3N!s/$Di3O6C_bitsi3P7!s0%2i3Q4C_nxi3R6C_roomi3S4C_pbi3T5C_pali3U4C_p0i3V7C_!xH$i3W4C_spi3X6C_zromi3Y5C_sp2i3Z6C_s!s^$[6C_p!sC$\5C_reti3]6!s/$2n>0!s#0!zo'I113E13F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]i3^2C'pB213^i3_2KL!wd$_i3`4Hcn!{_$3`i3a4Hm!&p{$3apB012v!s+$u!s+$ti3b2HP!sD$bi3c2Hh!s2$ci3d1!~2$3di3e2M!z=%ei3f1M!s1$fi3g1!{Q%gi3h2R!{P%ho").
Qed.

(* [comment removed for export] *)
Lemma maxlow_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits ->
  (forall jj, 2 <= jj <= 15 -> cA jj = 0) ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA ->
  Kleft M MD T -> Kmax0 M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97504 (zupd Rb l) M MD) T.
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
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (fun _ => 0) -> mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M pb bits ->
  Kmax0 M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 95860 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T av Hc0 Hh HP LA7 Hcnt HB32 K0.
  pose proof C as C'. open_itc C'.
  assert (ZALL : forall jj, cA jj = 0).
  { intros jj. rewrite cntA_eq, Hc0. unfold cntK. rewrite itm_count_k_0 by lia. apply it_zero_count_spec. }
  assert (MX0 : mx = 0) by (unfold mxA; apply mx_zero; intros; apply ZALL).
  assert (Hcnt' : mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 cA).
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
End S_It1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.I9S Require Import Base.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require Import ZTac ZArr ZArr4 IDefs ISpecs ITac.
Import S_It0. Import S_It1.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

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
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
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
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (sp - 192) 192 /\ mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M p 7176 /\
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 168) 320 lf /\
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 808) 288 (arr_get work1Ar) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 160) (p + 1384 + 4 * nx) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -184) (isD ty) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -176) (isL ty) /\
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (EXA ty p) (NE ty) (it_extra ty work1Ar) /\ mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (BSA ty p) (NE ty) (it_base ty work1Ar).
(* [comment removed for export] *)
Definition smem (st : ItSt) (M : mem) : Prop :=
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (arr_get (t_count st)) /\
  mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 1384) 1444 (arr_get (t_tbl st)).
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
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97000 (zupd R' []) M MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 96924 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#/EOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g07J9g0000S10g000]S11O1g001;S12g001[S13g002;S14Q11O2S15O1S16g002`g004>g0054g006SS17g006mS18g007Og0082S19g008PS1:Q!s%1g0095S1;O1O1S1<O1S1=O1S1>O1S1?O1S1@!sA%A!tb$9Zf!tk%:QS1BQ1AO1O3g07KhS1Cf5f4O2g07MVS1Df7f6f5!sD$OCf5O1g07Pof9O1g01kWS1Eg00]AS1Fg00j^S1Gg07R\S1Hf:O1O2g01l2S1IQ!s7%g00]]S1J!u65^;S1KQ!u2%LO1S1MO1!s$'S1NO2O2Q1EQ1FQ!t1$TJS1Of;O1O2Q1IQ!s2%Q!t#4!s%4@O1S1PO1S1Q!t-,!t2%RO1S1SO1S1T!t<%Fg07V6S1Up,2tyO1Q1Of<!t@&g00gES1VQ1Of=O1Q!sK+!vY$WgS1W!s7+pB1000Q17g03kQS1X!s@$g03mHS1YO3S1Z!u:&>!sp1!s_'0Q11O1Q1Cf0g00gbS1[Q!yS%\O2Q1Df@f1Q1\O3Q17Q11g00;3S1]f2Q1\g00ZA!x-$YKS1^g07[8!tN&7\kp,2lfO1p,8lens_ofsp,2nxg06XS!sB$!s@05codesp,4bitsO4S1_g05[m!sO;O3S1`O6S1afAO2!tl'Q1]f3!tg%Xb!tg$^XS1bQ1afBO2O3g00n@S1cg00`Ag00a:g00bgp,4RCa!zu%dG!s4/ef!s4+O4S1dg00ocS1eQ1d!y#1K!s+'K!s2-!s8/!s5%!|T&fO1S1gO1S1h!y</iO1S1j!s2%k!s?,g011CS1lf4Q1\O2f@f?O5f>O3!x2%!s+5i202R'pB1120p,1Cg03e=S1m!wb$!wA=2nx!wF&p,2cfp,2wfp,1pp,2pbp,2spp,3ret!{q:K!uU+nO1S1oO1S1pO1S1qO1S1rO1S1sO1S1tp,2zcO>Q!t_n!sz%Q1c!w_$!we2!wG/:Q!w+%uO!}X2vQ1l!vx$2f>f=O5f<O3f0!yj$!~x&f0O2S1wQ1If0g03fjS1x!#3A/!u?$f1!}|&!s4+Q!~R%!wa'11i!w`$1!t&'!sx+hLS1y!sx3c!sx0!s4%!#4:E!s%5S!u^%z!uo1!u{1{O1S1|O1S1}!u%,!t|:io!ty3w!ty0w!us5!sp'!sV%!x_+!#5f%0hBS1~!~J72Q1x!sK$!s^$!s;,F!s3'Q1NO2!tp1!sN,O2S20!sS$2lfQ!t00f1O2O1S2!vp%!y>+!{,%2!sA$3O1S24!x,,21s!u=$2Q1Z!us%!tS,!sj%LO1S25!v#%E!#4F$!{+&Q1JQ!s|%6O3Q11Q!tf$Q21Q26!vB02!vR,!sg$!#7|'o?S27O3!tD3?O1S28!sY,F!s<$;O!tG'!vK&!tS%24!vj,2n!vw'~!#7C%416!#8r'Q1yO2g021=S29!u@'2pb!sT$1pg042n!#6{+!sA24SO2O3O2!#9-&469S2:p,1p!tk$>O1S2;O2Q1GO3Q1I!t]$1p!t\,!sk$6YO2S2<!#38$!tw,zcQ1tO2!~a$!s='g048?!t%$@O1S2=O2S2>!s_,!sR$!|GU|!|==!y;%?!vG%7!x=$:!t4%!uN,29!xO$<g049d!tx%2>!u^%!v8-;J!#4v$g00h_S2@!tH$!zC$O2!s@%O3!|w-!s7$!|t%!#75=!s%C!u0$!s$DS2AO2O2g04;hS2Bg04=MS2Cg04?0S2Dg07`FS2EfqfpO2S2FO1Q2CQ2D!#<~+qfpg03WZS2!xW$_O3!sJ;T?S2HO3Q1`!sJ<0EOS2IO3!#@X,!sQ;5bBS2JO3g07b4!#9_%1!ts$K!sZ=caS2L!sZ$cZ!sZ0M!ta=NIS2NO3!}%'!sO=OhS2OO3Q2@!sOBQGS2PO3Q1Vg01A7S2Q!xR'!#4H%RQ1_O2!t@+2S2S!st%!sq4RfS2TO3!|E%spQ!ys&!s%%KQ1=O1S2U!x^+2S2VO3O1O2!s$3!#<J0vQ1l!xb%fofnO5fmO3fkQ2F!tN,rfqQ!xa+!s=,sfrQ!xT+!s=,tfsQ!xG3!sD,uftQ2JO3Q2K!s=/vfuQ2LO3Q2M!s=/wfvQ!wX1!sB,xfwQ!wK1!sB,yfxQ!w>$2S!s=/zfyQ!vb$2VO3Q2B!wz3{fzg00<US2W!w/2s!vp%XO3S2Y!x[5!s_%?SS2ZO3p,3vgp!y&7!sM%A2S2[!sM%t!sM>FnS2\!tU$!#6C%Q!#E}5fO1S2]O1S2^O1S2_!xk,`g03U^S2aQ2R!#=8/O2S2b!tE=IlS2c!ut&!tB3:Q!t:%d!#3X&e!t:%f!su=KKS2gO3p,2pb!{?4!sI%LjS2h!t@:!#HI'oO1S2iO1S2j!#5%-kO2S2l!{N3!{H6{fzO2fyfxO5fwO3f9Q2Y!tW,|f{Q!x%/!s@,}f|Q!wt/!s@,~f}Q!wg$2b!s=-p+01@f~Q!vb$2f!s@2A!sE$Q!v0-!sE0B!sJ$Q!v+$2l!za7p+01C!sQ$g07e@S2mO3Q1Hp+01DO1O3S2n!wP4!sZ/5_DS2oO3g07f_S2p!s_+!s\@3V;S2q!s\$hMS2r!s\I7j<S2s!s\$k[S2t!s\I0D0S2u!s\$mJS2v!s\JBQS2w!|<CKQ2^!yN%x!y[,O2S2yQ2a!sW$<O1S2zg07o9S2{!tJ'2O2!tNCHMS2|O3Q2QQ2Rg080hS2}!sf,!{`2!sa0UdS2~O3g082WS30g084=S31!sc'1!#7l4!{F5!sw,O2p!z#+O5f~O3f{Q2n!tI0D!sU$Q2oO3Q!xr%E!#6>/!s8$!sO$Q2qO3Q!x`%F!sJ4F!sO$Q2sO3Q!xN%G!sJ4G!sO$Q2uO3Q!x<%H!sJ4!z~$GQ!x/'!wU%2zQ!wH%I!wH'!sZ0I!s_$Q!w;,Q!w6%J!w6%!sR0J!sW$Q2~O3Q30Q!vz%K!vz%!|r+g00^`S32Q1d!sU%1V!#E@%tO2Q1tO4S3!xs,!sN,!z';!s%122O1S34O1S35!z:-!#4w&36O4!t&'g00l^S37Q2R!tZ+2`!t1&2e!sV%8!#Z2$6!t_,!sV1lQ1Ng03Y9S39Q11g085k!#TM=wfO4S3:O2S3;!s{,g00k<S3<!s},f!wf/!#K;%O2S3=!u5,Q!sV-!#@:7!#Xw+2S3>g087YS3?!#>j&!snM:Q1gO1S3@O1S3AO1S3B!s|'Cg089>S3D!s|6!vF/g08:c!#DL-3EQ!#_y'g08<HS3F!s5$Q!v;%G!v;%!sm5>9!sm0H!sm0?^S3I!sm/JO6!#Bx4!~49K!{;%!~4$!{Z%O5p!|x$3p!}|$33!zK,J!zK$36O4!to0KQ2`Q!yI+!sA0L!yA%Q3;O6!w8,MQ2fQ3=O4!s9,NQ3>Q!wm-!s@,OQ3CQ!w1-!t-0PQ!vq/Q3G!tN2QQ!vJ/Q3JO6!#;<-g05GJS3Kg08ANS3Lp+01UO1Q3:O3S3M!zg,8C=S3NQ!#R;&!~B&UO!#Uf1!s%m23O1S3OO1S3P!~/5!s$GS3QO!#Os+!u$,O2Q1I!u72RO1S3R!y@&1!{3,!uh-!#7K$!sW$G!#5V'!s;-_O3!sb0!tD%!#6a$!tD$!s@-!~8$!sB9!#Z8-Q2;!~]%S!u=-!#3u%D]S3Tp+01WO1f1O3S3U!uO&U!#_,131jpB1123!t3:1J!#6W3KQ!~T%VO1S3W!vq/X!t_%Y!t_5FMS3Z!t_0[!t_&[Q!#^c3!#>+1g05B>S3\!yp$T!wn,2;!#=p0!sH&Z!sH,3X!#NC6!~I9!t#$S!~I%R!|'$!~I%P!~I%KQ3MQ!{J5VO1Q!y`7V!y`1!sM$!yX+!yP6W!yP7W!yP-!yH0X!t+%!y@0Y!s:%1Q!x~4!vS&\!w@']!th&]!#b343!sU$!x-3!vr&]!sg'^!sg&^!x%6!wR1!tG'!wt&!wo6]!wo+g08H;Q1E!v<'F!#Dz:!s%5nO1S3_O1S3`!~J62S3aQ3EO!#]w%Q3EQ2aQ2R!#5P+O2S3bO2S3cQ2y!wj%S3d!tZ03aQ3H!si,HQ!sW%e!sW-f!vU-EO2S3g!s7&3c!#^~%S3h!sJ-HO2S3i!sJ'e!sJ+j!s9$IQ1G!tp1k!s_$!#7T'!#vo$S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2!u9$dQ3q!{Z9_p+01^!{Z%]!wq%!{Z$[O3f0!s_'EQ3fQ3p!sh9cp+01b!sh%ap+01`!sh%_!sh%!s_%EQ3gQ3o!sh9gp+01f!sh%ep+01d!sh%c!sh%!s_%EQ3hQ3n!sh9kp+01j!sh%ip+01h!sh%g!sh%!s_%EQ3iQ3m!sh9op+01n!sh%mp+01l!sh%k!sh%!s_%EQ3jQ3l!sh823p+022!sh$21p+020!sh%o!sh%jQ3lg08In!#6\2!x2&r!}$4:!|y%s!|y&s!}b6g08Ka!sw3!yG,O2S3t!s~-!#A:'!t$%u!t$&u!t$9MS!tU$!sg/F!sg1v!sg&v!sg6!sP%1X!s%$!sg'1Uf0!#4g%!s2&!#>]&P!#95$wO2O2f0Q1[g014KS3xO1Q12Q3xO1g01C[S3yQ!$':$15US3z!s3'jLS3{g016WS3|!s;'7BS3}g017aS3~Q3~g018AS40g018aS41Q!sQ&Q3}Q!sG$Q!sB$9ES42Q11g01:0S43!w#$GO2S44g01:SS45Q!s<&JQ2dO1S46O2S47O4g01;]S48O7Q!t,9Q!t$$Q47Q!sk+3wO2S49O4Q48O7O7g01<`!sb+40O2S4:g01=Bf0f2g01>4S4;g01>NS4<g01>nS4=O2Q17Q!s6$?Nf0f2O2Q4=O3dg01@:!u9%f1O3O4S4>i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!x/,46!x'%46Q!wr'i277__arith!sT$7!x]/Q!#:3&F!s3'!s^&eQ1[Q!xL/Q!xG&Q!xB&Q3{!v^9!vu@4!vu$!vj'S4?!sVB9!sV0O7Q4:Q4>!v5%!v%%!ux3!wt%@Q1FQ3w!u{+!up5g08ODS4A!uu-4A!uu~!uu-4!uE&Q4?!uHG1GO2Q4@!u=9Q27!u8-27!u8,i281cn011280003010101!sg$8!sg/!#4;'!si%!#K/'!sk$g05XDS4BQ3KQ3Lp+02;O1Q3K!#5b1f0!#_J$2<O1O3S4C!#3~$4C!#3~%i291apB0129p+01oQ3:fUO6!#6P4!sm&;!sm%D!sm&D!sm&Q!tW/<!tW&!u'0!t[0=O1!#w<$IQ1V!sB&1!sB&>!#YZ$!ut/!$302!t~2VO6!t;6!u&,<!t<5!sC,=!t=E!#:D%<!uv%2!$3u&g01@YS4EQ!#ZK&2=!sM$Q1pO!#59$7!uj%!#ZV&!#uC%3i2:1z!u:$:fbg01HgS4F!t3&!si%O2Q1pO2S4Gg01JGS4H!t,2O6!#D<%4G!t,,>!t,%Q!ta/>!s_$Q3_!ta1!#\e,2@O1O2O3!t_&dQ!tZ+!sb%O2Q3_O2S4IQ!tU%!sy-!tU,I!sy0?!sy%!tX0?!sb$Q1L!tX1!#^s32!~V$!t`-f!t`,!sj%O2Q1LO2S4J!t`&!t%-!t`,J!t%6@!t%'!th0@!sj$Q2]!vB2vp+02BO1!tX+h!tX,!sZ%O2Q2]O2S4K!tX&!sq-!tX,K!sq&A!wd4A!sZ$Q3O!tH2tp+02C!tH-j!tH,!sZ%O2Q3OO2S4L!tH&!sq-!tH,L!sq&B!tH4B!sZ$Q2U!tH2rp+02D!tH-l!tH,!sZ%O2Q2UO2S4M!tH&!sq-!tH,M!sq&C!tH4C!sZ$Q22!tH2pp+02E!tH-n!tH,!sZ%O2Q22O2S4N!tH&!sq-!tH,N!sq&D!tH4D!sZ$Q1?!z@2!sr$F!tH-p!tH,!sZ%O2Q1?O2S4O!tH&!sq-!tH,O!sq&E!tH4E!sZ$Q1>!uj2l!tA'S4Pfr!tD,!sV%O2Q1>O2S4Q!tD&!sm-!tD,Q!#p~$!t=/F!sS$Q23!t=0!#qm%!t?'Rft!t?,!sX%O2Q23O2S4S!t?&!so-!t?,S!#r^&!tA/G!sU$Q34!uX2f!t?,Tfv!t?,!sV%O2Q34O2S4U!t?&!sm-!t?,U!#t<$!t=/!sS%Q1o!t=2!uV-Vfx!t=,!sV%O2Q1oO2S4W!t=&!sm-!t=,W!#um$!t=/I!sS$Q1f!vo2!#vW$!t@'Xfz!t@,!sY%O2Q1fO2S4Y!t@&!sp-!t@,Y!#wI'!tC/J!sV$Q1<!tC4g!tC-Zf|!tC,!sY%O2Q1<O2S4[!tC&!sp-!tC,[!#y$'!tC/K!sV$Q1K!$$#'!v|-X!tE,\f~!tE,!s[%O2!s]+2S4]!tJ&!sw3!tO,]!sw$!tL0L!sX$Q3@!tG2V!tG,^p+01A!tJ,!sY%O2Q3@O2S4_!tE&!sp-!t@,_!$%t$!t@/M!sS$Q2^!t@2S!t@,`p+01C!t@,!sY%O2Q2^O2S4a!t@&!sp-!t@,a!$'M$!t@/N!sS$Q2d!t@2!$+9&!tE'bp+01E!tE,!s^%O2Q2dO2S4c!tE&!su-!tE,c!$,0,!tJ/O!sX$Q25!#5X1J!tJ2dp+01G!tJ,!s^%O2Q25O2S4e!tJ&!su-!tJ,e!$-p,!tJ/P!sX$Q1=!un2M!tE,fp+01I!tE,!sY%O2Q1=O2S4g!tE&!sp-!tE,g!$0N$!t@/Q!sS$Q1KQ34O1S4h!tH2K!tH,ip+01K!tH,!sa%O2Q4hO2S4j!tH&!sx&4h!tH/j!$2/$!tH/R!sS$Q1g!w-2!$2u+!tG'kp+01M!tG,!s`%O2Q1gO2S4l!tG&!sw-!tG,l!$3n/!tN/S!sZ$Q1n!tN2`!tG,mp+01O!tG,!sY%O2Q1nO2S4n!tG&!sp-!tG,n!$5N$!t@/T!sS$Q1M!t@2_!t@,op+01Q!t@,!sY%O2Q1MO2S4p!t@&!sp-!t@,p!sp$g04PIS4q!#\'$fHQ1\!tr,!v@$g01MPS4rQ19!$E#$4s!#pT,!#{&4!s>+!sG2!s%/!sm$t!#dI5!s$8S4ug01N3S4vg01NOS4wQ4sQ4uO2d!u8$R0S4xQ!tq&fO1S4yQ1J!#m+$4zQ4vQ4wQ4yQ4z!sX$S4{Q4rQ!sK&OO1S4|!sK-|!sK$!su'nO1S4}Q28!sH'}Q28!sm&~g08Q;g08Rjg08TYp!{1%!x2%!w@$VO!$M7$!#`1-~Q1vQ2zO2Q1lfIg01TkS50Q15g01UKS51Q14!s[$hg04YQS52f0Q2:Q28Q2=O2O2O4Q1\O3!#`k$!xa&5!z&%!y0&Q!x?&!$D/4KQ1uO1S53O1S54O1S5!$#g'fHQ!tU$Q!tP-Q52!u@-28O2S56!tN&S57!yA2!vt$!y4S!s51!#v=LS5!wY+sQ5!wY&59g08VHS5:Q4{Q!xV&}Q!xN,}!xN'S5;g08W4g08Xcg08Z!u9$Pg04WiS5<!v]1KQ!vE,S5=fH!wc$8\AS5>Q2:Q56Q2AO2!t&$S5?!#l=&!vW'O2S5@Q!vM4g06:TS5AQ11Q5?Q5@g08\aS5B!yS2!#Z:0g0157S5CQ11f!t$$DQ!#bW+63S5E!#Z27!#Z`[g01;:S5F!tY$;O2S5G!#]g&5H!sfA5Gg01k0S5I!#c$&NO2S5J!#]w'S5KQ1BQ3~!#\Q<!t2EQ!t,,JQ1{O1S5LO2S5M!t5+O8!#\f:i2;4__x1!|E$;Q11Q!#iq,!v}%NQ1If1Q5L!#gz1;!#LV'WO1p!#@N$S5O!#]K$O2O4g04ZZS5PQ1dQ!yJ$!|l6@O4Q57O3S5Q!|ZLK!|Z7!#t>63AO1!s$IS5R!|Z-R!#6V%!uu$S!|T'yQ24!#5|+24!#5|%{g08^Rg08`Ag08b0p!#5Z,2l!#5S55=!#5S+!v161~f0!|N0W!|N%TO2O4!va7T!s=92!se,Q28!#63+3!#67?g04BBS5U!#6<3KQ!#6+$V!vQ'!x>81~Q2lQ5@O2S5WO4Q5QO3S5X!xII!x1/!x:1!$$c-!x'7Y!x'-Y!#54%Z!#;%+2iO1S5[!x',5[!sK&\!xK&19!$G:$5]Q1G!sN&!s2$!sN&^!$26'!#4I+g08c_g08eNg08g=!xf$fv!xh&5WQ!#@A-!v5%T!#\p+!sD$!#5153c[S5_!sh$CQ11f2O2S5`f!#h_'O4S5a!#hd'!~w?g01<=S5b!sr$!s+%G!#3,%2k!$lb$4I5S5cQ11!s>'RO2S5dQ!#5B%!$S]%2S5eO3O3S5fg03d9S5gQ5f!#iK'!#3^8!#3V$i2<4__x2!s4$<!uj'7!s+$~!{P&kO2!{U%f!#uy$5hQ5hO3!#3i$!s+$<!#3o/,1pO2!#j8&~!w/$GO2g04IXS5iQ5WO1O6!vz6Q!#8v+Q!#8q9!#73,5K!#62<!#6&2!#5x&!#y2$!#5x-Q!#5e&S5jfN!#:t,5jO2g01KlS5k!#<X3!|q?:Q3_O1S5l!#hB2VO1O3S5mO4Q5XO3p!#@#_!s;-!$B>6!s$3S5n!}7-n!#5o$!#67$5\Q4r!|Y$!#O#$!|j-!$ZB&dO3g08hlg08j[g08lJ!|Y$g071HS5o!xS$m!sU,S5p!$xG11jS5qQ1IQ!s@1!#l-05pO2g06Z@S5r!sO2O3Q5rQ1~!vq3W!#WS$!tG'!t&04<Q!tB%!s]5X!s]1S5s!td>sO2!$qS9!x}+3O1S5tO1S5!$qR'S5vQ1lfL!#7$8!t^2Z!y0%w!ta/x!#9&45lQ5w!#9A7!#4l$!#:1-Z!sl%y!#:1:y!#:1@Z!#:153O3S5z!#:8$W!{7%5p+02UO3f1!w/9Y!w/3{!y/15L>S5|g05MdS5}Q1dQ5vfLQ5z!t2,!t0$!#:,<!#?S:!s21!$[n'!s$BS5~!|5-~!#9Q$60g08n9S61Q!#NT-2]O1S62!#:Q+62!sV&!#NW&!~f$64!u,$oO1S65!sS&64Q65!sS&6g08nkS67g090ZS68g092IS69p+02T!#Nh&!zM+!#7D$4<g05TCS6:Q5rQ2:!wA6[!yj$6;!wD-6<!#Iy$2:f0!s0$S6=O2O1S6>Q5}!#NW+!#;e$x!t:+Q!t5$!#OH$!tX,!sg%?!sg%@!sg-S6A!u,<!sq%Q6<f0!s_%B!tH0<Q1E!sO+f0O1!sD$!s8%f1Q4=O3S6C!$sd+4<f0!s<$!s[,1!s[&!sK%S6DQ6C!sD,2!sD0g05U>f0O1f0n20010!s#$12!s-%0i2=1b!ti$=S6E!sh$DpB1!s5$Ff0!u?%!{7/S6GQ1!$ye'!tB$5rf1f0O2S6H!tw&If2f!sR$I!u>'I!sI%!sX,!sG&J!sX$!u?'KQ6I!sI,3f2O2S6L!sI-g078M!sq%!uF;>1m!uF$>i2?1n!s1$?S6M!u'&6K!uT$>!s+$?S6N!#AN$!yo2\!yo%O!yo/P!xY2!#=q5a!#=qB!#MY@!#AU0!tI-QO3S6RQ5IQ5e!#O[&6S!#>d'6S!#>dB!#A00I!#A&$!t/-T!wS%U!sB&!tK0V!wL%W!#?8-!#AG+!v1+!v`2]!v`%Xf3O3!#NJ%3i2@1H!s3$@!#Ar%@Q6?g05V@S6Y!v}2!#AmS!#Qo\!$1d1!#Rhm!#3F$Z!#So+6[!wqCS6\!|k'wQ1Ff0!$/<%!#Ci-!$xC$S6]!wZ/S6^!wW/fP!#Ev&O2S6_O6Q2:Q5x!ta&`Q6Y!#5U&!w0~!w03!#Uy+!#PV$!v4'a!w;C!$4PE6R!#J''!sS?!|V%!wZ-!#H0F1!$A@,T!wB%b!$2g+6VO2Q1IQ6V!w`&!#WE16;fO!wS/cO6Q4FfL!#j$$6df6O6Q!#HP5!#BG'!#>mM!s/'5l!#>636e!#>6+6e!#GE+!#>'&5lO1S6f!#>',f!#=V%g!sK'G!sC,!#QK&6hQ5^g0948g095gg097!to$Tg099ES6i!#Tr6tO1S6j!uU/!#C,03`Q1GO4S6kQ5zO3S6l!utC!#AN1:!s%Cs!v;3m!vN3!sA,!#Ju,6!#Ju%6h!#A6%2^O1S6o!tX$qO1S6p!#A6&oQ6p!#Ju%9:gg09<Vg09>E!#A&$6lQ16p+02LQ1lfM!uw&6k!#F/56<!#GM76;!#GMI[!#7n$q!#GM96q!#GM@[!#GM8O3S6rO2S6sg05WiS6tQ2EQ6sQ1\O2S6u!#>]%11Q1]!s=%!%#U+S6v!sE7!%#]&S6w!sE7!%#e1S6x!sL7!%#m&S6y!sE7!%#u&S6z!sE7!%#}/S6{!sJ7!%$,/S6|!sJ7!%$5&S6}!sB4!%$:&S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q6t!sj4WO3Q2XO3S77!tM7!${<,S78!sH7!${D,S79!sH7!${L&S7:!sE7!${Q&S7;!sE7!${S+S7<!sD4!${R&S7=O2S7>O2S7?O2S7@O2S7AO2!#w$'fMQ6r!~1$!w5%7BQ4\!#c^&X!s2$;!s2%O2S7CQ4FfM!sU+2S7Df>!#vj'18!s+$1g03L=S7E!t$/2f0Q7Di2A1xi2B1en10112A00021012B0!$+S$e!sq&7B!s5&4F!uJ$!t?,FQ4H!u'2!tO4Q7EQ1\!s\/Gf0Q7F!tC41!t4&77eQ6tQ78Q7A!v93<O3S7HQ4Z!s?%!xf%!s5$;!s5+O2S7I!v:&<O2S7Jf?!td8!sw%!v'$J!uy5!yj'!u|+H!s8,!v#&!t+$K!uz,<!uu>!sR$Lf0Q7K!up5!t$,78!us%9Q7@!us3!z?$MQ4X!us,tp!s5$!us't!us$N!us&fO2S7Of@!us<f!us%O!us9t!us/M!s8,!us&!t+$P!us,f!us>!sR$Qf0Q7P!us9!t$%79!us%:Q7?!us3oO3S7RQ4V!{v'b!s2$!{v%bO2S7S!um&oO2S7TfA!um<o!um%T!{]7b!uj-R!s5&!ug&!s~$U!ug,o!ug>!sR$Vf0Q7U!{N7!s}$7:!ud%;Q7>!ud234O3S7WQ4!#V-&2f!s2$!ud%!vl$X!ud%34O2S7YfB!ud;34!ud%Y!ud7f!ud-W!s5&!ud%!s~%Z!ud+!$<y/!ud2!sR%[f0Q7Z!ud7!s}$7;!ud%<Q7=!ud223O3S7\Q4R!{?'2pb!s4$;!s4'O2S7]!uh%23O2S7^fC!uh;23!uh%^!{=72p!xP/\!s7+!ul%!t&%_!ul+!$A$/!ul2!sR%`f0Q7_!{;7!t#&7<e!{13>O3S7aQ4!#ta,4P!xK'lO2S7b!{1&>O2S7cfD!{1<>!ua%c!xK7l!u_-a!s5&!{1&!s~$d!{1,>!{1>!sR$ef0Q7d!xK7!s}$7=eO4!s$,Q6u!x[$6vQ76!ut3MO3S7fQ4o!s?'_!s2$!#KA$_O2S7g!ut&MO2S7hf5!ut<M!ut%h!ut61_!ut-f!s5&!ut&!s~$i!ut,M!ut>!sR$jf0Q7i!ut6!s}%6v!s&&tQ6wQ75!uh3nO3S7kQ4m!s?'`!s2$!uh%`O2S7l!uh&nO2S7mf6!uh<n!uh%m!uh7`!uh-k!s5&!uh&!s~$n!uh,n!uh>!sR$of0Q7n!uh7!s}$6w!s&&tQ6xQ74!uh3gO3S7pQ4k!s?'!#X<'4k!uo'!#_L,7q!uv&gO2S7rf7!uv<g!uv%r!uv7!#GT+!u}+p!s<1!v+&!t4$s!v+,g!v+>!sR$tf0Q7s!v+7!t+/6x!s&&tQ6yQ73!v324hO3S7uQ4i!~U'K!s2$!~U%KO2S7v!u}%4hO2S7wf8!u};4h!u}%w!~U7K!uv-u!s5&!uo%!s~%x!uo+!$@N/!uo2!sR%yf0Q7x!~U7!s}$6y!s&&tQ6zQ7!#FG3=O3S7zQ4f!uh'M!s2$!uh%!|h${!xg&=O2S7|f9!xg<=!uh%|!uh7M!uh-z!s5&!xY&!s~$}!xY,=!xY>!sR$~f0Q7}!uh7!s}$6z!s&&tQ6{Q71!#:h25O3S80Q4d!s?'!#w%&d!{]'!#bJ'81!#:n%5O2S82f:!#:n;5!ur$82!{[7!#N}&!uw'8!s:0!#:t%!t0$3!#:t+5!#:t=!sR$4f0Q83!{W7!t&,6{!s&&tQ6|Q70!v%3dO3S85Q4b!xk'!#PT$!s7$;!s7-O2S86!v%&dO2S87f;!v%<d!v%%7!xu7@!v%35!s:/!v%&!t0$8!v%,d!v%>!sR$9f0Q88!y#7!t&,6|!s&&tQ6}Q6~!v%3^O3S8:Q4`!v%'S!s2$!u|%SO2S8;!uw&^O2S8<f<!uw<^!uw%<!uw7S!ur-:!s5&!um&!s~$=!um,^!um>!sR$>f0Q8=!um7!s}$6}!s&%!u_13@O3S8?Q4^!u_'V!s2$!u_%VO2S8@!#F5%@O2S8Af=!u_;3@!u_%A!u_7V!u_-?!s5&!#F5%!s~$B!#F5+@!#F5=!sR$Cf0Q8B!u_7!s}$6~!s&$!#@l-!#@r%1CQ6sQ1\O2e!#W[6!%QM'!#w_%8D!#V86!%KF'!sL'E!sL7!%KH'!sL'F!sL7!%KJ'!sL'G!sL7!%KL'!sL'H!sL7!%KN7!#_C$O2S8IO3S8J!s_7!%KS1!#_v%8KO3S8L!sT4!%KU-!sQ$1S8MO3S8NO2S8OO2S8PO2S8QO2S8RO2S8S!#X}4?O3S8T!s9$7!$7b%!#u-+!#z`%8U!s\'!#`u'8U!#79&!#ao+!#:+%?O2S8VfE!#:+;?!z[%V!#786!xb,!zb+T!s<1!#::%!t4$W!#::+?!#::=!sR$Xf0Q8W!#7<6!t+/8D!zN$8EQ8S!#4722O3S8Y!vI/!z;%!vI0!#YR%!zV,Q8!#YV%!zi-!vI&2!x}$[fF!#4_;!%,d$8[!}~7p!vI5Y!s<1!#4m%!t4$\!#4m+2!#4m=!sR$]f0Q8\!~47!t+/8E!vI%FQ8R!vI3UO3S8^!vI0r!vI4_!vI'!}S'Q8_!vI'r!vI3UO2S8`fG!vI<U!vI%`!vI7r!vI5^!s<1!vI&!t4$a!vI,U!vI>!sR$bf0Q8a!vI7!t+/8F!vI%GQ8Q!#8D2OO3S8c!vI0t!vI4!#AH&!#4P'Q8!#AJ&!#4c+!vI&3!~X$efH!#8l;O!vI%!#c@7t!vI5c!s<1!#8z%!t4$f!#8z+O!#8z=!sR$gf0Q8f!vI7!t+/8G!vI%HQ8P!yl3]O3S8h!vI0v!vI4!#J?'!#7M&Q8!#JF'v!yl3]O2S8jfI!yl<]!vI%j!vI7v!vI5h!s<1!yl&!t4$k!yl,]!yl>!sR$lf0Q8k!vI7!t+/8H!vI%JQ8O!#7}2LO3S8m!vI/!#:/4\O!$~b/S8n!sl&8IQ8n!vR&8I!#8#'LO2S8ofJ!#8#;L!vK%o!vK68I!vD-m!s5&!#7q%!s~$p!#7q+L!#7q=!sR$qf0Q8p!v=6!s}%8J!v6%LQ8N!||3_O3S8r!v6/!#<^-!v0%!v-+s!v-'KQ8s!v-'K!|v+_O2S8tfK!|v<_!v-%t!v-7!#Pw,8r!s5&!|h&!s~$u!|h,_!|h>!sR$vf0Q8u!v-7!s}$8L!#_'3pO3S8w!u}/!#?/'\O1!|]/x!uz'MQ8x!uz'M!y&+pO2S8yfL!y&<p!uz%y!uz7!#Q1,8w!s5&!y&&!s~$z!y&,p!y&>!sR${f0Q8z!uz7!s}$8N!#E\1Q1D!|Y$!#B'$!tH$!y@1`O3S8|!vA/1^Q1a!vA%2!$=u-3KQ3:Q3K!tm'Gg09@4S8}!tu&4<Q1!$-I$1O2S8~!$HK-!#BN0S9!$6&,!#['-Q51!ss&1GQ90O4Q4<Q8~g02=]S9!#[i-90!sT-g09@QS92!%Fx&f0Q1VQ9!#[5-2S93O3O1!%H+&f0Q!s7$4!tA-JQ1rO1S94!$&I$95n!$;S&20000!s401S96O3!v=&9Q5o!$=k297!$Jg%!s>1!$JE06<O2Q6GO3S98Q5rQ!$;Y-O2S99!$KV/6X!#Up,9:!sQ1;!t$19:O2S9!#y^'GQ!wm/8~f1!w10!$9a1_!wk%=O4S9>!sW%Q!wD1=!wr/!w?,!si$VQ9=!tj1?!w@/Q3:Q!s8$4Q!w$C@O3!$JD<^!ts%A!v2/B!tF1C!~#'!ur'9>O3O!$W\$@!%LE$!vR0BO2S9Dp-0!v8'!$7o2!$Z_$!s+-!$Z\%f2!s<'`f2!$Zq,9EO4!s71Ff2Q5DO4S9G!$@i`FQ11!#V|$9HQ45!$@z&!$[$$!#|5'9IQ6QO3S9!$hi&S9!$XZ,!tFV9JQ5IQ9H!su+L!su'g020YS9M!sc7f4O6S9NO8!$B5Hi2C4__p!$i3$C!wV-Ff1Q6TO2S9OQ6Wf4!$8e'!$A~1!s+$CS9Pf0!{h;!{71!yr2`!yr%Q!{LAQ!z+1R!{L4R!{L8S9SO3!$10-Q9Qf1f6O!v$%7!z],n200212=0000102!sk$11000i2D2b!%I}$D!s+$=!%G5%[O1fu!#98+!uk4!$X^/!sX'!#W%/9T!#7A/g09B=Q1aO1S9UO1S9V!#7L2T!#7L&Q91Q9VQ9T!vT4Q9U!t</VQ9TQ9VO2S9W!vR&!sH1!s=$!vW21!~}5XO3!#<H+1G!#:W+[O2S9Y!sB-!#@?1`O2f0!#@l%`O!#da6!sd/8|!s5&!#@F%`O2S9!#{;,`!#@F=!sR$[f0Q9!#{;6!tr0!#X>&3`O3!t?'!#=A/5lO3S9!$FJ$!#=A&b!#=AG6Og09CjS9]!w\'!#:Z-97Q98Q!#9b'9;Q!#9-'9=Q!sZ,!#74&!#6U'!sA,!#6U2!#6CD9F!$ir-!#5a_!#5V$!$F'+!#55^!$FJ$!#55'!sr+!#4jL!#4b$Q!#4%,9Q!vH-!~Yd!~SD6;!t=-!|106;!yG,!|1$^!|1<5l!|1,5l!|19!sd-9\!s5&!|1%5lO2S9!$%X+5l!|1=!sR%`f0Q9!$%X5!t40!|1+5lO3!s@%O5i2E2zL!v-$EO?OAOCi2F3Cw!#93$F!#=|45{O2Q5|Q4=!$ap=60Q!$`G$63Q66Q67Q68Q!$_DBQ6>!$YO%!$^P:@!sF-S9a!sp>B!sp0!$]x4!$]U+f!$]2$S9b!$]x1!$^C+!$]x&!$[_,9cQ9bQ!$]x/!$[Z-5X`!$]x<!td$=S9dQ4<Q9c!$]s%9ef0Q!$]a46H!tW&Ff!$uL$9f!tv'Ff0f1O2S9g!sR'J!$_k-9hQ9f!s@'L!$_g/7:2!$]I@G1y!tt$G!s+$AS9i!tf&9h!t}$G!s+$AS9jf0Q!$\w~!$\w%G!#C%,eQ6QO3!#Aw'k!#3k+k!$\dPFf0!$S0%Ff1Q1~f!&LO,!$S90!$\L'6X!ua,!$\7-!s-$!$\2-Q6_O6Q6`Q6cO6Q!$SX$g09DGS9!%>I,Q5wO2Q5q!|p2w!$Tl$5w!#AW-!#BO05wO2O3!s:16;!$q7+!#M</O!$Ud%O!sv0!&cB:!$Re+S9mQ1lfP!$NK59B!$Oi79A!$OiI^!#Cz$n!$Oi99n!$Oi@^!$p899o!$p8$[p+02Z!$p8$Y!#Lr$!v00X!#4r-9mfPQ9o!s^,!s\$!$odH!s8/!$UK,!&C@/!s$<S9p!$Tw+9!$TJ$S9qQ61Q5\Q!$o8$64Q2;!$o$+2;!sL&rg09DiS9sg09FXS9tg09HGS9up+02X!#5p=!$n{&9=!$nV$!$nL%9v!#6z49AQ!#6c?!sq$9=!$ml%9w!sh/9dQ9e!$ku$!#R,2xQ9iQ9jf0!#Iy/!#3@~!$hs+9y!#35+y!#35O9gQ!#6y&!~s2!#Lk1a!#I~$z!#30K!$h7-6\Q!$dd1T!$`7,9{!$dd$9A!$dd$9|Q6YQ9A!vW8!$ddC!$ck,!$g+DQ11Q6bQ!$f`0f0Q9=fS!tp/}!$b%$P!$7<$9~f:O6fQ!#?,$IQ1V!t|$!#44-!%l0+Q1!}0$R!sS+Op!#PZ$!sW0!%n|-aO!%n|$I!#^d1bO!%m?1!u:$9f0Q3:f{O6Q1IQ!wg/O2!#W[CDf2Q5`!#H9bI!zL0!#H9_5eQ5IQ9I!#H9b!#Uu0f0O2S:!$uu%2O2S:1!#U}C:2f0g03d`!{--!{z2c!{z$:3f5f1!#H{&i2H3HcB!s3$!$q;$Hi2I2HH!tf$Ig05KeQ1ZO1S:4eQ:4Q4BQ11Q2K!tz$7Q11Q4FfS!$<W%!#4#&f=Q3Eg09J6S:5!t\$p,1pf0!#Gh,4FfR!s\$Q3EO3!s}'M!s}0T!$9a$:6!t$-?Q3Hg09K_S:7!t$,!%^f/FfS!s_$Q3HO3g09MH!#<L2!#91+jO1S:8O1S:9O1S::!#8d':;fT!#<38!vt2!{M$S:<!#`Q,:=!#=-7:<!#=-Ib!sl%>!#=-9:>!#=-@b!#=-9:?p+02_p+02^p+02]!#<L6K!v>1!s>/!#<X-!sD8KQ!'24$!s$QS:@!#<o+:@!$j;&Nk!%6a%63g09OWg09QFg09S5p+02\!#;X7!%Eb0:;!%Eb'U!vN5g069mS:A!ux$VQ:3f0!%T,%!wi8:!%1C-:!#BW8:3!xOJc!sl%C!xO;C!xOAc!xO;D!%F}&`!xX$!#BY$^!#>M'!%RW2!x3'!{g%EO1S:F!w\,GfT!t[$!v@+!#m20:HO2S:IQ:HQ!yo5!%RU$!sD$g06;0Q:H!#59,1Q50Q3xg03_gg03`SS:J!$eW$a<S:K!%Cf$_oS:LQ:Lg01`NS:!'6{$2Q!sP$Q!sK$Q:LQ!s>$2!s6'MO2O3O3g03boO2!#9<&O3S:N!#iv8CQ11f3O2S:O!#iY-!%Ei/:P!#A3`e!#ZxO!${09!#ha95O6!#k%F1<O2S:QQ45Q!%TN-:R!#;C^g01`mS:S!t5$GQ5eO3S:TQ5IQ:Q!#Cp&:U!$}Y`!%%e$@!%UO$:VO2Q45Q:T!$}iG!tZ%!%V#'S:WO7O8!#l,LJ4__x!|I%J!#=<31Q9OQ1Ef4Q1Ff3!&AP&:X!#B>$f2!yk%Yf4O2S:!'+a%Q:VQ1Vf3!s;%!&P`%:[Q5LO2S:\!#RL,!#>#<J!#>,$f0Q3k!&H+-!#5]':3f9f\f4O7!#D=&O4!%ag%!~0$!#3t5HO4Q:?O3S:]!#8oE!#8Z4!$|P7!s5'!%g/M:^!#8V,^!$|@$4x!%`y&~g09Tdg09VSg09XB!#8T$:]Q16!#6r6VQ:!#ES/O4Q:DO3Q16!%dm3KQ!#5M+fV!#6w9!&4v3d!#3_$_!#5k0`!#7?&!w-6`!#9R;_!#9R-a!#9R8_!#9RId!sl%b!tT;b!#9R@d!$}n:O3S:cp+02a!#9W+Q59Q!%ec'5;g09Z1g09[`g09]O!y^$Q:c!wh9!vs8e!vs%d!vs1e!vs>e!vs<d!vs/f!vs9d!vsJ!&z[$:g!tT;g!vsAe!vs=!v;$!#=-4KQ!#<~$!&iw'S:ifX!s{$!%hb$!v\7f!v\%j!v\1k!%lH$:l!%i<,:m!uU&:kO2S:n!uJ7l!ua9k!w7<j!#`H,!w48j!w4Jf!u/%o!w4;o!w4Af!{%?pp+02!{-$b!{3$!#@9&mQ:nQ5BQ:k!#84/!#>w,!#>Fg!%j}+:q!#<kB!#=5D!#<Mb4!#<=/S:rQ!#;kP!#;c;:0Q:XQ!#;?'1GQ:[O2Q!#;'j!{^2g!{^%sf9f`f8!#;@/!%kg$!|J$!y_6nO4Q:pO3S:t!y,3!%kgD!s8;!s;'3VO1!s$IS:u!#;@,u!%<241pO1S:v!%;m+:v!#b`$:w!sK,35O1S:x!sK-x!#<2%{g09_>g09`mg09b\p+02`Q:tQ1!$sz&3!#Mc$!#MV1i!#MV'Z!v\32i!%l:/!#493h!wY%y!#490zO2S:{!~5;{!~5;:z!#8O=z!#4>;y!#4>By!#4>Ih!u4%|!tQ;|!#4>@h!#4><O3S:}!#Ns&ep+02!&b-$2c!#Ns+!t#4!w:+:!%_c/S:~!to:52Q:~!va>~!va<s!vaCs!vaJg!tp$;0!tQ:;0!vaAg!va?Q16!~F&!#CZ/!#<%+;1!{#:Q3EQ!zN&:}O3S;!wN-!wL$!~eF!#Xp:!~b%BO1!s$GS;3!~`,;3!~`,!%wD'6!~6,26!~6-dKg09f:g09gip+02bQ;2!~6-HQ!~65;1!~6+\!x'8!~6>j!~6$;4!z70;5O2S;6!xJ7!w,+!sE91hQ;6!xi;;5!zr=;5!z7;;4!zrB;4!zrJj!uS%7!tQ;7!zrAj!zr?O3S;8!~W'gp+02f!~W%e!~W;!vh+!wa;i!wa%9!wa1:O2S;;!u9;;!wB<:!wB>:!wB<9!wBC9!wBJi!u4%<!tQ;<!wBAi!wBAQ16g09iX!#^M6kO1S;=!}O'!|0:Q3H!{8';8O3S;>!x6,!x4$!#zW<!#3&-!#3Q4pO!#30C?!#30,?!%PF%gQ:wQ5^!'/g2Q;5g09kBg09m1g09n`!#51&1GQ;>!#3-+!ypAk!yp%@!yp1AO2S;BO2S;C!si$!$<}&!sq@l!sq%D!sq1EO2S;FO2S;G!{e+1!#z';!$K'&1Q:OO4S;H!%~qG!%d7+!%~T$5dQ!#]R%eQ9I!}J'IQ5gQ;!#r-'!#G&KS;J!u$-!$7P$!#6F-!#r#%;KO!s,$LQ;LO3!#Fw4S;M!%d,/;DQ3E!#zV&!|p$C!&iz$5iQ;CO1O6!sA$E!vL=!v<-!#Jc:q!#uY_!#_M$!#uY'S;N!#KZB:rQ;N!#K,$!w#OO!u[,:0Q1IQ;Kf3O!'gr+Q:YO2Q:Z!#K%3!w&4Pf0!#Ju7;@f=f<!#uq&!|/&!~]<B!#;69;!#l+8;B!#6j;A!#6j=!$1B;;@!#6jB@!#6jIk!};%Q!tQ;Q!#6j@k!#6j@!#B~%!&631KQ!#6b,^!t,33`Q2:!$Px-;E!%Y8%QO1S;R!tx:!w_&F!w_;G!uV9F!w_<E!w_>E!w_<D!w_CD!w_Jl!w_%S!tQ;S!w_Al!w_CO3S;Tp+02ip+02hp+02gQ5ZQ!&8H$5^!'Af2Q;Eg0:0Og0:2>g0:3m!#;7&1HQ;T!#9E0H!#8R;m!#8R$U!#8R0VO2S;WO2S;X!si$!#9E,!sq=n!sq%Y!#fh/!$oN,Q;JQ!#6Q2YQ3H!#6Q/X!#6Q+X!#6Q,;OQ!#30<Uf?f>!#30&S;ZfcQ;EQ;ZO2!v#&!{8DVO3Q!{0<;X!{$8!#Gq%W!s\;W!{0<V!{0>V!{0<U!{0CU!{0Jm!xR%[!tQ;[!{0Am!{0E!#Wr3!$+:&a!$,r42KQ!$,m-!&lL/Ff`!$,m$!&\R,!#M\%!sG'b!$,m$;\!s{1MQ!$,h-!&ng/Ffa!$,h$2M!&9t$aQ1lfb!vp6!$^x,!{T430!{T%]!|G1^O3S;!#m45!z15^!z1&S;!#nI;!|z+;^O2S;a!#6I9!zG&a!x>;a!zG<^!zG>^!zG<!&;X,S;b!zJ9]!zJI!vd$2S;c!tT;c!zJ@30!zJEO3S;dO2S!%Z#$2EQ;eQ1\O2S;f!%7p/!s=$!%n~,;g!sE7!%n~';h!sE7!%n~2;i!sL7!%n~';j!sE7!%n~';k!sE7!%n~0;l!sJ7!%n~0;m!sJ7!%n~';n!sB4!%n~';oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;v!%n~1!sj&!%n~';w!tM7!%n~-;x!sH7!%n~-;y!sH7!%n~';z!sE7!%n~';{!sE7!%n~,;|!sD4!%n~';}O2S;~O2S<0O2S<1O2S<2!%=#-bQ;dQ1!%n~'<3!%n~2!%ns$b!sJ+2S<4fS!$\o7!sp-2f0Q<4!%/#6!%nd,<3!%nd+;e!t0/5Q4H!ti2!t@6Gf0Q<5!%-p6!s|$;!%X=$;xQ<!ug4<O3S<6!%nT5!%nF$b!$-h$<7fT!u`<!%nF$<!%LG5!%nF2<6!%nF/;e!t+&8!u\,!%nF8Lf0Q<!%L85!su,;!%Wd$;yQ<1!uZ3fO3S<9!%n;5!%n,$b!%lS$<!'8E%!uZ8!%n,$<:!uZ9!%n,-<9!%n,/;e!t+&;!uZ,!%n,8Qf0Q<;!uZ9!su%;!%WV$;zQ<0!uZ3oO3S<<!%mz2!%mo$b!%lC$<=!'8v$!uW8!%mo$<=!zh7!%hE,<<!%mo+;e!s~&>!uQ,!%mo8Vf0Q<>!z^7!sr$;!%W<$;{Q;~!uN234O3S<?!%md2!%mY$b!%l,$<@fW!uN;!%mY%<@!uN7!%mY,<?!%mY+;e!s~&A!uN+!%mY9[f0Q<A!uN7!sr$;!%Va$;|Q;}!uN223O3S<B!%mN4!%mA$b!%ki$<CfX!uP;!%mA%<C!zQ7!%mA/<B!%mA-;e!t&&D!uT+!%mA9`f0Q<D!zO7!st&;|e!zE3>O3S<E!%m62!%m'$b!%kW$<FfY!zE<!%m'$<F!wu7!%m',<E!%m'+;e!s~&G!zE,!%m'8ef0Q<G!wu7!sr$;}!%lx0;f!x,%gQ;v!u^3MO3S<H!%lx2!%lm$b!%kA$<I!%=C9!sf%!u^$I!u^6!%lm-<H!%lm+;e!s~&J!u^,!%lm8jf0Q<!%~U4!%lb&;g!s&%6tQ;hQ;u!uR3nO3S<K!%lb2!%lW$b!%k'$<L!%<g9!sf%!uR$L!uR7!%lW,<K!%lW+;e!s~&M!uR,!%lW8of0Q<M!uR7!sr$;h!s&%6tQ;iQ;t!uR3gO3S<N!%lL9!%l:$b!$ZB$<O!%<F9!sm%!uY$!&#d5!#Dh-!u`+N!s<1!ug&!t4$P!ug,!%l:8tf0Q<!&#a5!sy1;i!s&%6tQ;jQ;s!un24hO3S<Q!%l/2!%k|$b!%jP$<Rf1!ug;!%k|%<R!}N7!%B',<Q!%k|+;e!s~&S!uY+!%k|9yf0Q<S!}N7!sr$;j!s&%6tQ;kQ;r!xB3=O3S<T!%kq27{Q;\f0!x1<!%k\$;\!uH7!%AQ,<T!%k\+;e!#Q^$<U!w{,!%k\8~f0Q<!&%u7!sr$;k!s&%6tQ;lQ;q!#8k25O3S<V!%kQ7!%kA$b!%ic$<WfO!#8n;!%kA$<W!zb7!#K@&!u\+V!s:/!#8t%!t0$X!#8t+!%kA784f0Q<X!z^7!sw,;l!s&%6tQ;mQ;p!uf3dO3S<Y!%k67!%j~$b!%9J$<ZfP!uf<!%j~$<Z!x?7!%j~2<Y!%j~1;e!t0&[!uf,!%j~789f0Q<[!xI7!sw,;m!s&%6tQ;nQ;o!uf3^O3S<\!%js2!%jh$b!%i<$<]fQ!ua<!%jh$<]!ua7!%jh,<\!%jh+;e!s~&^!uW,!%jh78>f0Q<^!uW7!sr$;n!s&%!uI13@O3S<_!%j]2!%jR$b!%h~$<`fR!uI;!%jR%<!%\/7!%jR,<_!%jR+;e!s~&a!#C-+!%jR78Cf0Q<!%[n7!sr$;o!s&$O!%jG7;eQ!%jG4!#Pm%!%jG'!#\7%<b!#QY6!%jG'!sL'c!sL7!%jG'!sL'd!sL7!%jG'!sL'e!sL7!%jG'!sL'!#Xt7!%jG7!#Zk$O2S<gO3S<!#Xo7!%jG1!#[F%<iO3S<j!sT4!%jG-!sQ$1S<kO3S<lO2S<mO2S<nO2S<oO2S<pO2S<q!#TF4?O3S<!%V8/!w>%1O!%S4+<!#;<'!#\E'<s!%jG-!tw%!#=z%?O2S<tfZ!#8o;!%jG$<!%V>6!xb-!zW+r!s<1!#8}%!t4$u!#8}+!%jG78Xf0Q<!%VA6!sy0<b!zC$<cQ<!#9$32O3S<v!v>/!z0%!v>0w!}R'!zK'Q<w!%j<-!v>/2!xr$xf[!#43;!%j<$<x!}h7p!v>5v!s<1!#4A%!t4$y!#4A+!%j<78]f0Q<y!}v7!sy/<c!v>%dQ<!#9X3UO3S<z!v>0r!v>4{!v>'!}='Q<{!%j1-!v>0UO2S<|f\!v><!%j1$<!&'}7r!v>5z!s<1!v>&!t4$}!v>,!%j178bf0Q<!&+$7!sy/<d!v>%eQ<!#:023OO3S<~!v>0t!v>3=!#Vs&!#4/'Q=0!%i~-!v>/3OO2S=1f]!#8@;!%i~$=1!v>7t!v>5~!s<1!#8N%!t4$2!#8N+!%i~78gf0Q=2!v>7!sy/<e!v>%fQ<n!yV3]O3S=!'MR0v!v>4!&8Z&!#6y'Q=4!%is-!yV0]O2S=5f^!yV<!%is$=5!v>7v!v>4=!#8@/!yV+!t4$6!yV,!%is78lf0Q=6!v>7!sy/<!#Rn$<hQ<m!#7F2LO3S=7!v>/!#9P41O!%ih0=8!sl&<gQ=8!vG&<g!#7H'LO2S=9f_!#7H;!%ih$=9!v@6<g!v9-7!s5&!#7:%!s~$:!#7:+!%ih78qf0Q=!#`~41!sr&<!#Ps$<jQ<l!|[3_O3S=;!v'/!#;t-!u}%!u{+<!u{'iQ=<!u{'i!|U+_O2S==f`!|U<!%i]$=!#`G6<i!u{-;!s5&!|G&!s~$!#`G+!%i]88vf0Q=!#`G6!sr%<j!#[G3pO3S=?!ur/!#>:'!$,s$!uo+!&U:&<kQ=@!uo'k!xl+pO2S=Afa!xl<!%iR$=!&046<k!uo-?!s5&!xl&!s~$B!xl,!%iR78{f0Q=!&0%6!sr%<l!%iG730!#A'$!t=$!y&1`O3S=!$=,0!%Un%31!%S+?!#yh0!#za4!vr$S=!$=V0=E!#z7%!%Y`=!#Az0S=!+ss'!%is==FO!%YM,!#Y3+=F!%]&8!%ii$=F!tk1G!%ii1!s7$!%eNC=HO!%iP/;b!s|1I!%ha%!s>1!%@00;bO2Q5r!sJ2O3S=J!v9&=D!u}9S=KQ!'6D<32O!'2;0=L!sc1M!tV1=LO2S=N!xQJ4!wg%!%E>/S=PO3S=Q!xT7!%je1=O!w{:OO2S=R!w~0=QO!%ac/!t4%S!wdFTO!%j4<33!v=3!$3q0=V!%iTID!$~R/2Q9EO4S=W!'&me:Q!%ha$=XQ5I!$};&fO2S=Y!%9Mf=YQ45Q=X!%9MbS=Z!vI,6UQ1Ff2Q6VO2!%9EC=[!%[A'!z-C5!z-%\!wj1]!#3Y3!y{0\O4S=^O!%\60=\f1fK!%\64!{t2UO2S=_Q!%O&/!z\%`!%N53=!%N5%!{u1Q=RO3S=a!{H2\O2S=b!%N|6!ui26!ui%cO2S=d!t,$c!ut1e!vZJ8O!%AZ1S=fO3S=g!$2F$=h!}b>92Q=gO1S=i!}90!sf$jO4S=k!%k|4=l!}-'!uT>7!uT%mO2S=n!$pn%=iQ=hg0:5\!tC$O4!#;v&!tp-=kO3O3ei2K2H!%YV$K!%Dt&=m!u[1o!}x=!}Vb:QQ5IQ!}=o!%/4'!}=^p!uf-I!%[x%=q!}F$f1!}EGr!}EL9!x+%!$h%0=t!}E495O3S=u!}71s!}74K!%fG61!%fG6!}f,!sUH!%J\$30O!+k$%!#B4&;`!%rNC3!yl$!#X;+S=v!#<u,!%r<3=vO!%r<0=v!%r<<!t&%VQ=v!%r<$=w!%r<2!#Ni$w!%r<F=xO!%i1,;`!#CL+0O2S=y!sB,!#Hv2!%r<'b!%r<:!sd/=C!s5&!#H}%`O2S=z!#H}+!%r<79[f0Q=!&0U6!tg0!#`$&3`O3!t4'!#F'/5lO3S={!s9$7!%r10!#F'A!#4e-EO3!%la+!#CC/=IQ=JQ!#B/'=MQ!#AA'=S!sZ-!#?9&=VQ=ZQ!#:_,!t5/]!t50!#9wK=_Q=`Q=aQ!#8m'=dQ!#84'=j!sz-!#6`&=n!%sh2=k!%sh'!#5o$=oQ=pQ!~:-!tx/t!tx/!}c%|!}c~!}cZ_!uU-!{S1_!xt,!{S$}!{S<!%q^+b!%q^:!sd/={!s5&!{S%5lO2S=~!{S+!%q^89`f0Q=~!{S7}!{S65lO3!s@%O5i2L3LT!#81$Li2M3LT!$Q4$M!s+$E!s+%OH!s40G!s-%Q4Ff[!#y4$7!$QO&OA!sB,Y!#{r$6!sB,O<!sn0A!s41O<Q!%Rv$gO2S>0f>O6!sI&!%sD$Mi2N3Hty!s3$Ni2O3Hwm!s3$OOCi2P3Cw!z?%P!#=0&!%jk-!%ef$!'VL$!%ef9!%dG-9rQ9sQ9tQ!%cvC9v!'S+49AQ!'RL>9w!sY/6EQ6Ff0Q9xQ6MQ6N!%c=~!%c=-!'M2/>1!#>@'>1!%c=O=qQ:1!%c=7!u9,9z!%c$@9{O6Q9|Q9}O6Q!%`a$!'Cd3!s%$:9O1S>2!$`+'!%juL!s/$!,5K-O1O1S>!$zy,>!$zy+5\Q!'C'%:7Gg0:96g0::e!xx%!'EM4!t_0!$Od41GO4S>4Q9oO3S>5!t~N1!$qD3!'BS<O1S>6!uD-6!uD+6g!'B[%5]Q9!'u`&!s2$!%W6%:<Tg0:>Cg0:@2!u[%>5!$[o+>!$Qr99=!$YyA9=!$YyI_O1O2S>!$zl:>!$zlA_!$RU:Q16Q!'Gu4!%^H+fR!s}33`Q94O4S>8!usCQ!usCQ!usJ`!us%9!us;9!usA`!%>P=>:p+02]p+02\!z5$!'I{B!,XZ3S>;!yj-;!'IA-6o!+2z+!s2$!yd'Aag0:CPg0:E?!{N$Q>:!ydFz!voCz!voJa!vo%!$}6:>!$}6Aa!yd>p!+9E$l!%P{'!y>/:?!w;%=O2S>>Q!$YU$>>!$YU$>?!#~~/!s=$!$YU,>@!sE7!$YU'>A!sE7!$YU2>B!sL7!$YU'>C!sE7!$YU'>D!sE7!$YU0>E!sJ7!$YU0>F!sJ7!$YU'>G!sB4!$YU'>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>O!$YU1!sj&!$YU'>P!tM7!$YU->Q!sH7!$YU->R!sH7!$YU'>S!sE7!$YU'>T!sE7!$YU,>U!sD4!$YU'>VO2S>WO2S>XO2S>YO2S>Z!$+5-TQ>=Q!$Wj'S>[!$YU8T!sJ+2S>\!&o,9!sp-2f0Q>!$=Z7!$YU,>[!$YU+>>!t0/]Q4H!ti2!t@6Gf0Q>]!#v]6!s|$>PeQ6tQ>QQ>Z!ug3<O3S>^!$YU;T!$XO$>_!&nD9!si%!u[$!&9}4!$YU3>^!$YU/>>!t+&`!u\,!$YU<>!$6y4!$YU,>Q!uZ%RQ>Y!uZ3!yT$a!$YU;T!#e^$>b!&mU9!si%!uZ$b!uZ9!$YU->a!$YU/>>!t+&c!uZ,!$YU<>c!uZ9!su%>R!uZ%SQ>X!uZ3oO3S>d!$YU8T!$XU$>!&lc:!sf%!uW$!&lc7!$TY,>d!$YU+>>!s~&f!uQ,!$YU<>!&lJ7!sr$>S!uN%TQ>W!uN234O3S>g!$YU8T!$XU$>h!&kh9!sf%!uN$!'?m6!$YU->g!$YU+>>!s~&i!uN+!$YU=>!'?b6!sr%>T!uN%UQ>V!uN223O3S>j!$YU:T!$XQ$>k!$TP9!sh%!uP$k!zQ7!$YU/>j!$YU->>!t&&l!uT+!$YU=>l!zO7!st&>Ue!zE3>O3S>m!$YU8T!$XU$>n!$TI9!sf%!uK$n!wu7!$YU,>m!$YU+>>!s~&o!zE,!$YU<>o!wu7!sr$>V!$YU0>?!x,%@Q>O!u^3MO3S>p!$YU8T!$XU$>q!'319!sf%!u^$q!u^6!$YU->p!$YU+>>!s~&r!u^,!$YU<>!'Be4!$YU&>@!s&%6tQ>AQ>N!uR3nO3S>s!$YU8T!$XU$>t!'2|9!sf%!uR$!$?~7!$YU,>s!$YU+>>!s~&u!uR,!$YU<>!$?p7!sr$>A!s&%6tQ>BQ>M!uR3gO3S>v!$YU<!#Xo$!uO:!$YK$>0!uO7!#D^+!uV+v!s<1!u]&gO2S>w!u],!$YK<>w!u]7!sy/>B!s&%6tQ>CQ>L!ud24hO3S>x!$YK8T!$XK$>y!'_g9!sf%!ug$!&qT6!$YK->x!$YK+>>!s~&z!uY+!$YK=>!#gr6!sr%>C!s&%6tQ>DQ>K!x83=O3S>{!$YK5:6!'_<9!s\%2f0Q:6!uH7!$YK,>{!$YK+>>!$YK$>|!w{,!$YK<>|!uH7!sr$>D!s&%6tQ>EQ>J!#8a25O3S>}!$YK=T!$XA$>~!'^~9!sk%!wy$~!zb7!$YK2>}!s:/!#8j%5O2S?0!#8j+!$YK<?0!z^7!sw,>E!s&%6tQ>FQ>I!uf3dO3S?1!$YK=T!$XA$?2!'_$9!sk%2f0Q?!#g$6!$YK3?1!$YK1>>!t0&3!uf,!$YK<?!'HC6!sw->F!s&%6tQ>GQ>H!uf3^O3S?4!$YK8T!$XK$?5!'^y9!sf%!ua$!$BN7!$YK,?4!$YK+>>!s~&6!uW,!$YK<?!$B@7!sr$>G!s&%!uI13@O3S?7!$YK8T!$XK$?8!'^a9!sf%!uI$8!uI7!$YK,?7!$YK+>>!s~&9!#B|+!$YK<?9!uI7!sr$>H!s&$O!$YK7>>!$YK5!#Pc%!'Dl+!&<w$?:!#QO6!'Dl+!sL&;!sL7!'Dl+!sL&<!sL7!'Dl+!sL&=!sL7!'Dl+!sL&>!sL7!'Dl8bO!$YK$??O3S?!#Y+7!'Dl2!&>q$?AO3S?B!sT4!'Dl/bO1O1S?CO3S?DO2S?EO2S?FO2S?GO2S?HO2S?I!#T<4!t[$!%S+$7!&I^-cO!$C,+?!#8h'!wY'Q?K!$YK-!tw%!#@K%?O2S?L!$pG9!tA%!zP$!$rz7!xb,!zW+J!s<1!#8}%!t4$M!#8}+!$YK<?!$s07!sy/?!'nH$?;Q?!#6@32O3S?N!v>/!z0%!v>0!#F:&!zK+Q?O!$YK-!v>/2!xr$PfM!#43;!$YK$?P!}h7p!v>5N!s<1!#4A%!t4$Q!#4A+!$YK<?Q!}v7!sy/?!%;y$?<Q?!#6p3UO3S?R!v>0r!v>4!'HW&!}=+Q?S!$YK-!v>0UO2S?TfN!v><!$YK$?!'tn7r!v>5R!s<1!v>&!t4$U!v>,!$YK<?!$qz7!sy/?<!v>%=Q?G!#7e2OO3S?V!v>0t!v>4!#TA&!#4/'Q?W!$YK-!v>/3OO2S?X!$rS9!tA%!v>$X!v>7t!v>5V!s<1!#8N%!t4$Y!#8N+!$YK<?Y!v>7!sy/?=!v>%>Q?F!yV3]O3S?Z!v>0v!v>4[!v>'!#6y&Q?[!$YK-!yV0]O2S?\!$s'9!tA%!v>$!#ah7v!v>5Z!s<1!yV&!t4$!#aq+!$YK=?!#al7!sy/?>!v>%@Q?E!#7F2LO3S?!'NF/!#9P4cO!$YK0?!'NV&??Q?!'NO&??!#7H'LO2S?`!$sb9!tC%!v@$!$q?6??!v9-^!s5&!#7:%!s~$a!#7:+!$YK<?!$q?6!sr%?!#S=$?BQ?D!|[3_O3S?b!v'/!#;t-!u}%!u{+c!u{'AQ?c!u{'A!|U+_O2S?d!$t<9!t;%!u{$d!u{7A!u{-b!s5&!|G&!s~$e!|G,!$YK<?e!u{7!sr$?B!#[=3pO3S?f!ur/!#>:'cO1!|</g!uo'CQ?g!uo'C!xl+pO2S?h!%EL9!t8%!uo$!#`^6?C!uo-f!s5&!xl&!s~$!#`^+!$YK=?!#`^6!sr%?D!'Cl8b!#A'$!t=$!y&1`O3S?j!v6/!'0;'c!$:F?94!$XgE!&_E%?k!$?q,!$0h/1!sh&1GQ?k!$Sj8?k!$Xg>?k!$CZ/?l!$Xg1!s7$!$T%C?mO!$Xg/:!&m/0?n!$W\%!s>1!$JO0:=!$Xg$!sJ1O3S?o!s=$!'?i0?p!$XZ+:a!sA1!$M~1:aO2S?r!w>;!$WQ1:j!ve9:jO2S?s!vh7Q3:Q:k!':C2!s8$!vXEtO!$W[':f!u>1u!$L?<!'@sD!'>~+!sH<K!$KC\?v!$AC-!vr/!vj0sO4S?wO!$AG0:sf1f=!$T@B:fO2S?x!$T@0!wK%y!$SQ3:j!&RW%!&E}/Q?sO3S?z!x72sO2S?{!$T@6:yO2S?|!sp$!&9\0?}!yUG!y%1;5!y%3!s8$!'@F5?~O!$SH5;9O2S@0!xs_!&nr@HQ45!&m~5!srXI!'8,hS@1Q:2!yoA!w+2A!w+4AO3O4S@2!z62;@!z64!$VJ'!&/H1@3!#:W%=u!$H'-!$FU70!$G+f2bO1f|!#:O'!#8k?!sX,!#WK/@4!$Qf>@4!$Qf1@4!'D|=!t&$VQ@4!$Qf$@5!'D|3bO1Q@5!$QfF@6O!$I9,94!#;g+bO2S@7!sB,!#A92!$Qf'T!$Qf:!sd/?j!s5&!#A@%`O2S@8!#A@+!$Qf<@!+#G6!tg0!#XC&3`O3!t4'!#>F/5lO3S@!wd$!#>F'b!#>FG1G!$L\+!#<5/?nQ?oQ!#;-'?qQ!#:b'!sZ0!#97&?uQ!#7<0!sL0!#7'K?xQ?yQ?zQ!#5y'?|Q!#5U'!sz0!#4d&@0Q!}m1!sL/!}=M!}',|!}'~!}'=!u+0!zs01G!x<,!zs$:!zs<!$Q-+T!$Q-:!sd/@9!s5&!zs%5lO2S@;!zs+!$Q-=@!%_N5!t%0!zs+5lO3!s@%!w;&!$O`&?!s40A!'Ci$Q4Cw2'!vn$Q!vnLOCi2R4Cw1!s_%R!s_MAOHQ4FfH!#~W$?O6OAO<OA!s:&?O2f@O6OAi2S3LA!&T3$Si2T3LT!sn%Ti2U3LA!$LB$U!s+$!$SI$Li2V3LS!s?%Vi2W3LS!$Lp$Wi2X3LS!#:$$Xi2Y3LS!v7%Yi2Z3LSP!s3$Zi2[3LG!s3%[i2\3LT!s3%\i2]3LA!,x;$]i2^3LA!t%%^i2_3LA!t%%_i2`3LA!t%%`i2a3LT!$TA$ai2b3LT!sg%bi2c3LA!s@%ci2d3LT!sZ%di2e3LS!sM%ei2f3LS!ul%fi2g3LT!uS%gi2h3LS!v;%hi2i1R!s1$i!s+$Oi2j2Hw!s2$ji2k2MT!s2$ki2l3HEr!s3$li2m3HB!s3%mi2n3HW!s3%ni2o2XN!xE$oi2p3XB!}R%p!',%$!'DT'101!'Mc$0!$km$@i2q3XB!'JL$q!sSEr3XA!t$%r!sSEs3XA!t$%s!sS+1!sS;t3XS!t$%t!sS'1!sS<u3XS!t$%u!sS?212@!-5_8]p+01\!-5_$[p+01!'?S$1YO3ei2v2TL!t+$vi2w2C!s2%wi2x3HTr!s3$xi2y3HC!s3%yi2z3NX!t_%zi2{3NX!ty%{i2|5DROPR!s5$|i2}4LOW!s4%}i2~2WK!s2$~O4i305HbasepB0130i314Hext!s4$1i324Hsl!tX$32i334HslD!s4$3i345Hn!sQ'4i355Hwork!s5$5i365Hlens!s5$6i372Wp!s2$7i382Wf!s2$8O4!tV$h!s+$g!s+$!s@$2!t]$2d!s+$c!s+$!,'d$a!sX&`!s+$_!s+$^!s+$]!s+$\!s+$[!s+$Z!sR&Y!s+$X!s+$W!s+$V!s+$!w#%M!s+$U!s+$T!s+$Si392HPpB0139O4i3:5Hret!y=$3:i3;4Hre!um%;i3<5Hprom!s5$<i3=5Hspal!s5$=i3>4Hsp!s`%>i3?5Hz!sR'?i3@3Hs!v3%@i3A6Hpcei!s`%Ai3B3Hp!x=$3Bi3C4H!s{'Ci3D3Hp!v,$3Di3E5Hro!sz&Ei3F3Hnx!s3$Fi3G6Hbits!tN%Gi3H5!s6$!s5$Hi3I4Hty!x=%Ii3J4HtyC!s4$Ji3K7!x,$15!s7$Ki3L7Hcode!ss&Li3M6!s7%!s6$Mi3N5Hof!sE&Ni3O4Hof!sC%Oi3P3Hw!xb%Pi3Q3Hc!s3%Qi3R3Hl!s3%RfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!/<:$f4f3f!'QB$Ii3S4C_lfi3T4C_cfi3U4C_wfi3V5C_ofsi3W6!s/$2i3X7C_!u&$i3Y8!s1&2i3Z8C_!uc%i3[5C_tyCi3\!s/$Di3]6C_bitsi3^7!s0%2i3_4C_nxi3`6C_roomi3a4C_pbi3b5C_pali3c4C_p0i3d7C_!xH$i3e4C_spi3f6C_zromi3g5C_sp2i3h6C_s!s^$i6C_p!sC$j5C_reti3k6!s/$2n>0!s#0!#4&&I113S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13ki3l2C'pB213li3m1K!wc$!,3S$!'<T$O!s+$ji3n4Hsy!z9%ni3o2H!|U$3oi3p2H!|g$3pi3q2HS!s2$qi3r2H!yy%ri3s2H!~W$3si3t1!}2$3ti3u2M!zR%ui3v1!sl%vi3w1!{f%wi3x2R!{e%xi3y2s!}A%yo").
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma entry_write : forall M base n f i op hbits val a0 a1 a2,
  mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M base i f ->
  mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  mem_u8 (run_segments R_segs rc_inp rc_sp rc_mb) M a0 op -> mem_u8 (run_segments R_segs rc_inp rc_sp rc_mb) M a1 hbits -> mem_u16 (run_segments R_segs rc_inp rc_sp rc_mb) M a2 val ->
  a0 = base + 4 * i -> a1 = a0 + 1 -> a2 = a0 + 2 ->
  0 <= i < n -> base + 4 * n <= two64 -> 0 <= base ->
  0 <= op < 256 -> 0 <= hbits < 256 -> 0 <= val < 65536 ->
  mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M base n (zfupd f i (code_pack op hbits val)).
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
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M p 7176 -> mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 1384) 1444 (arr_get t) -> arr_len t = 1444 ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (p + 1384) (p + 7160) 0 0 ->
     mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M' p 7176 ->
     mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M' (p + 1384) 1444 (arr_get (snd (loopZ n (fill_body (tr_here X st) (2 ^ tr_hb st) (tr_hd st) (t_next st)) (f, t)))) ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97060 (zupd R' []) M' MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97020 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#1MRp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g01f0S10g03OWQ10g000]S11g0:FnS12Q11O1Q11g07J9S13g0000S14!s>$g001;S15g001[S16g002;S17Q11O2S18O1S19g002`S1:g004>S1;g0054S1<g006SS1=Q11f8g03U^S1>g01A7S1?g00]]S1@g008PS1Ag0095S1BO1O1S1Cg0:HYS1Df5O!t8$Eg01b;S1Ff9O1O2O3S1Gg03P8S1Hg01_oS1Ig01`NS1JO1f:O2S1Kg00]AS1LQ1Ff;O1f8O2S1MQ1=g006mS1Ng007OS1Og0082S1PQ1A!s%4!t`&QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1W!vI$9Zf4!s/$:QS1XQ1WO1O3S1Yg07KhS1Zf8f7O2S1[g07MVS1\f:f9f8O3S1]Q!vF$g00;3S1^f:f9g00TEO3f>O3S1_!sF%Q1^f;f:g00[aO3g0:JFS1`Q1?Q1CQ1Df<!v;$1S1aO3S1b!s[,<f;g00>4O3g00gES1cg0:JcS1df=O1!sg,=!sg$2S1eO3S1f!sg,=f<g00ZAO3g07YKS1gg07[8p,2tyg07\kp,2lfO1p,8lens_ofsp,2nxg06XS!sB$!s@05codesp,4bitsO4S1hg05[m!sO;O3S1iO6S1jf>O2S1kO3S1l!tl,>f=g00WCS1mO3Q1Df?!wA%n!sI,?f>g00Xb!u7$^XS1oQ1jf@O2S1pO3S1qg01kWS1rQ1Lg00j^S1sQ1DfAO1O2Q1L!s2&Q!zq$^;S1tQ!s%&!y8&uO1S1vO1S1w!va%x!s\$sg07o9S1yfB!{1%z!s=%Q1dfC!s8%{g01l2S1|Q1cg00hBS1}Q1}Q1yfDO1Q1dfDO1O2fGO2!wp,!s9$O2Q1@!zh't!s/1t!s/'!tn&~O1S20O1S21O!s$0S22O2S23Q!ur$!ti$gQ1jfEO2S24O2Q1|Q24!t7-U!s\%5O1S26!ub$27!sc-!vw$FO2S28!sc&8!sc-!s%425!t]39O1S2:O1S2;!t+%<g00^`S2=g00`Ag00a:g00bgp,4RCa!#4V$dG!s4/ef!s4+O4S2>fDp,1p!tU1t!t^7uO1S2?O1S2@!te1!ti%AO4S2Bg00l^S2C!sv$QO1S2DQ2>fEQ1}!t5;!wT+!wM$EO1S2F!t'3GO2S2HQ22g03Y9S2IQ11fJO2O6S2J!#3#&5B>S2KQ11fKO2Q22O3S2LQ!#7V%Q1:Q1Zf1g00gbS2MQ18O1S2NO2S2OQ1\fMf2Q2NO3S2P!|%,3Q2NQ!|H'NO1O3g00i=S2QQ2>fLf3Q2H!uQ;!s%5A!{{-2RO1S2SO1S2TO1S2U!vp5VO2S2W!yO$sO7Q2=Q2>f4!t:$!w4%XQ2CQ!w#%5Q!v=$Q!v8$g09CjS2Y!v4%GJS2Zg0:LPS2[Q16Q11Q2ZO2S2\fRg0:N<S2]g0:OmS2^Q1jfQ!|[/Q!~C%dfQO1Q1y!s6$4g01UKS2_!vD$!#;n$fTfSO4O4O3O2O6g00n@S2`Q2>g00ocS2aQ2>!}H=A!vA1tQ!}E%b!v%'c!s/'d!s/'e!vF'g011CS2ff7Q2NO2f6fNO5fMO3pB1000!s+/S2g!s;5i202M'pB1120i212R!s2%1S2hQ!u7$Q!u26!xG4!tp'!s$1S2iQ2ffJfIO2fHfGO5fFO3S2j!tU5!s+~!s+:i221T!ub$2i232MD!s2$3i241M!s1$4i251l!s1$5i262Rb!s2$6i272st!s2$7i281n!s1$8i291!s<%9i2:1f!s1$:S2ki2;5tripspB012;!yK-!s1$3!}Y,9!}\$;Q1<!}9%f8Q1>Q1EQ1FQ1J!#@m%2lQ1HQ1I!s8$Q1JO2S2mQ1L!sK'f8O2S2nQ1YQ1[Q1]Q1_Q1bQ1fQ1lQ1nQ1qQ1xQ1zQ1{Q23Q27Q2<Q2BQ2JQ2LQ2hg03\SS2oQ2jg03]2S2p!t+/L!#;:%sfLO2S2qg01b[S2r!uB$1!sA$1f0i2<1x!uf$<!s9%!}B$1c@S2sQ1Lf1f0O2S2tO1i2=1y!sP$=!sV%S2u!t;'!sq$!sl'sO1S2vg01eKS2wQ10!t@'1!sU$F!sS0!s1-0g01>4S2x!sP%f0O1O2!t9'yQ1JQ1sQ!sD&sO2S2zO<S2{fLfL!s=%fLO2O<fCO4Q2qQ2pQ!w5&@Q1BO!s['|Q2r!tb'H!t\$Lg03^6S2}!wr,!sX&!t;&!s4%O2S2~!tT'zO<fEO4Q2|Q2p!xr&P!xr$!#4>&M!sX$30!y%,S31O3!sR/30!tb$O3S32Q!w_,=!z1'!v9,!s9+Q11Q2s!sk&1f0O3S33O1!w]034fPfP!v1&PO2Q31!t<&2vO2g01c^S35!w[-!s%+>!wa;!s1->!tT'x!y@%dDS36!s:%g01dgS37Q1>!yN%O4O2i2>1m!sc$>!s+$8S38Q30!t]$!v}$30O2!y^+2vQ2{OBO<fGO4Q32p-0Q2Mg014KS39O1Q15Q39O1g01C[S3:!#LQ%15US3;!s3'63S3<g016WS3=!s;'7BS3>g017aS3?Q3?g018AS3@g018aS3AQ!sQ&Q3>Q!sG$Q!sB$9ES3B!uR%:0S3C!y#13Dg01:SS3EQ!sA&sO2S3FO4g01;]S3GO7Q1XQ3?O1g020YS3H!t77f2O6O8g01<`!sE,@O2S3Ig01=Bf0f2Q2xg01>NS3Jg01>nS3KO2Q1=Q!s6$?Nf0f2O2Q3KO3dg01@:!t^%f1O3O4S3Li2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__p!yq%B!wN$|f1!#7>'12Bf0g03d`S3Mf2O2i2C7__arith!sg$Ci2D3Hf0!s3$Di2E4Htr!s4%Ei2F3Hn!s3%FO2i2G1K!t6$Gi2H2TL!s2$Hi2I4Htbl!s4$Ii2J2Wp!s2$Ji2K4Rva!s@%Ki2L3Ro!sA%Li2M4Hfit!s4$Mi2N3Hhd!s3$Ni2O4Hnx!{0%Oi2P3Hhb!s3$Pi2Q3LS9!s3$Qi2R3LS8!s3$Ri2S4LS1!s[%Si2T3LRA!s3$Ti2U4LS1!v@%Ui2V3LS6!s3$Vi2W2HS!s2$Wi2X2HC!s2$Xi2Y2Hh!s2$Yi2Z2Hn!s2$Zi2[3Htr!s3$[i2\2Hf!s2$\!s+$!#5[$3!s+$4!s+$5!s+$!t;%7!s+$!t}%!u8%:Q10Q2k!xn$!#:^UIf:O1!#:b$!#:_/If;!#M_'!sM$<O1!#:d$!#:a[p,1Cg03e=S3Np,2ty!#Pu<2nx!#Pz%p,2cfp,2wfp,1pp,2pbp,2spp,3ret!#Kn52RO1S3OO1S3P!#@~%3QO1S3Rp,2zcO>Q!tLm!sz&!#Bp/!#B;$LfKO2fJfIO5fHO3f!#9y$!#N1%f0O2S3SQ1|!|d$fjS3T!#P&$!sG&!ti$f!w]$Q1|!s4+Q!#Mv$!#A_&]1i!}R$]!t&&!sx,hLS3U!sx3c!sx0!s4%!#ON>!s%;2:!#E'6!s$'S3VO1S3WO1S3XO1S3Y!u%,!t|:io!ty3w!ty0w!us5!sp'!sV%!x1+!zn&}!#W862Q3T!#A[&!s;-1L!s3'!v&7t!#P=$3ZO1S3[!u^-2!u<1!sw,O2S3\!s|$2lf!tY1f!#[2$3]Q1w!x4,^1s!uD$^Q1=g03kQS3^!#ZD%3mHO!#U<%!ts0tQ!t_%_!tW%r!~5%!zq&!sH$uO1S3`O3Q11Q!t]$Q3]Q3`!v]0^!vm,Q1=Q!tD,o?O3!tA3TO1S3a!sV,!#BG'!#[Y&!vh%!tP&w!w/,2nx!w\,2nxg0416!t8$!u3$3UO2g021=S3!#^<%!|s$!#Qt%g042n!#4I$!sA64SO2O3O2!#Sp&469S3c!#RT'SO1S3dO2Q1sO3Q1|!t]$1p!t\,!sk$6YO2S3e!~z%!tw,zcQ3RO2!~K$!s='g048?!t%$UO1S3fO2S3g!s_,!sR$!|_T3X!|Z=O!|^$hO1S3i!u]'Q3c!t7%!uQ,3b!xO$eg049!s;$LQ3g!ua%!v;-;J!#4c$g00h_S3j!tN$B!{3%!s@%O!#\@+!s7&!}7%!#6g9!s%G3h!uTA!s$%S3kO2O2g04;hS3lg04=MS3mg04?0S3ng07`FS3of}f|O2S3pO1Q3mQ3!#ac,}f|g03WZS3qO3Q1hO3!sJ;T?S3rO3Q1i!sJ<0EOS3sO3g07V6S3t!zl'!sV;5bBS3u!sV$b4!#9Q%1pO2S3v!sZ=caS3w!sZ$cZ!sZ0x!tf=NIS3yO3!#Ei'!sO<OhS3zO3Q3j!sOBQGS3{O3Q1c!#L:&hO2!#Fq-|!sb%!s_4RfS3}O3!|;%spQ!yf&!s%%tQ1RO1S3~!xQ+2S40O3O1O2!s$3!#<&5!xU$f{fzO5fyO3ftQ3p!tN,~f}Q!xT+!s=+p+01@f~Q!xJ+!s@0A!sE$Q3!|<$!x>,!sJ0B!sO$Q3uO3Q3v!sC2C!sH$Q3wO3Q3x!sC2D!sH$Q!wa1!sH0E!sM$Q!wZ1!sH0F!sM$Q!wS$3|!sC2G!sH$Q!w7$40O3Q3l!x=2p+01H!sQ$g00<US41!wb13Q!wK%2O3S4!x|5!se0?SS44O3p,3vgpO!sSBA2S45!sS%t!sSDFnS46!tg$!#b|6!#e6,2Q1>Q1C!#=p/O2S47!t0CIlS48!uq&!#d'2AQ2EO1S49!zT/:!sxCKKS4;O3p,2pb!{r3!sO0LjS4<!tI:!#ay&3OO1S4=!#5T/2S4>!|%3!{{5!t9,O2p!yF+O5p+01DO3f9Q4!yJ1I!sX$Q!x8/!sF0J!sK$Q!x'/!sF0K!sK$Q!wv$47!sC2L!sH$Q!w1$4:!sC2M!sH$Q!vT-!sE0N!sJ$Q!vJ$4>!{3;O!sQ$g07e@S4?O3g07R\S4@p+01PO1O3S4A!x#8!s_'5_DS4B!s_$f_S4C!s_+!s\@3V;S4D!s\$hMS4E!s\I7j<S4F!s\$k[S4G!s\I0D0S4H!s\$mJS4I!s\JBQS4J!|S%2HQ1>Q2DQ1y!sc'2O2!sgCHMS4KO3!#8?$g080hS4L!sf,!{J6!sa+UdS4MO3g082WS4Ng084=S4O!sc'1!#814!{09!sw%!{0%!yE%!{0%KO3p+01EQ4A!tO0P!s[$Q4BO3Q!x9%Q!#6@3Q!sO$Q4DO3Q!x#%R!sJ4R!sO$Q4FO3Q!wm%S!sJ4S!sO$Q4HO3Q!w[%T!sJ4T!sO$Q!wN:U!wN'!sZ0U!s_$Q!wA,Q!w<%V!w<%!sR0V!sW$Q4MO3Q4NQ!w$%W!w$%g0:Q\Q!#9k$XO1p+01FO!#MT'!#d+&!#bw%!sK&O2S4P!#DH$4PQ1@Q29O1S4Q!wh$!sR/Y!#6{$1g012cQ2>!tF$Q2HQ!#rP&Q11Q2MQ!#`+157S4RQ11f!t8$SQ!#`+%Q3<!#^>6Q!#_f8Q3BQ11Q3Fg01k0S4Tg01;:S4U!v6$BO2S4VO4Q3GO7S4W!#_O&!ssCQ3Eg01<=S4XQ11Q4V!#`J%2GO2O3S4Y!sy+ZO8Q3IQ3L!#^r$!#^f$!#^]&_4__x!#[C$_S4[!ta$|!#Ty%!#GY$Q1}f!s}%S4\!#N#/_S4]f0p,1pfTO2!#^n$g01@YS4^!so$!wG$3fO2S4!#tk$LQ2Wf0O2i2`1z!tC$`!s>$!#eN%TkS4`Q39g03_gS4ag03`SS4b!sD$3a<S4c!sR$I!s%'JO1O1S4dO1S4eO2S4fQ!sT$Q!sO%4dO2S4g!s:0!s]'2S4h!s9'JO2S4iO3S4jO3S4kO3g03boS4lO2!y+'O3S4m!y1,3c[S4n!s}$!s+$!#fC%f3Q!s</!yS%3O2S4of3!sK'O4!s2/O4f1!s[1!sa-2O2S4p!sU/S4q!sp=S4r!zb`!zR%3[O2S4sQ!#g6'3iO2!ye+t!z`,!t0WX!t6-~O2S4u!t3'RO2O3Q3EQ4s!t;+v!t;g!|%+A!|%%w!t3$u!t3+x!}&I!st3V!st%y!}@%AT!u;$!#j^$CO2S4zQ1VO3S4{!t7&O8O8!}A=!}9%i2a4__x!#dZ$ai2b4__x!#db$!{&$!s%&Lf2!w[$S4|!#Tq$f2!v^$!z%%}!s:+2AO2S4~!s=$5!#X+$}f3!u1$Q4_!~'-!s+/12_!s+$a!s+$bf0!#aP%2zc!~J$PfRfSO6!~N%Q3kg01B7S51O6!#6@2!zY'!zR,!#5&CQ3F!vM&!vG;!#4D&sO2!#k^%CQ!#3v$!#3k$3!#i$$`!t[g!x&+!t[B4_!t[-3kQ51O6O:g01D9Q1:Q2Q!#9i%Xf0!#9k-O!#il$4!s:05g01E_!sW'!sA06g01GES52!s{0Y!s{3i2c1X!t$$c!#;n$2!v?&1>f!#tS$Ip+01a!#KY&!yg$3f0!#zF%:g0:SGf2!sJ$p-0Q!#;a4Q!#;RCg01jLS53!#;nUD!w@$!#;Y&Q!#sr93O6!#tD+!x:H!#<S'54!}=C!s+$B!ur&!#?h/f0O2f!#mV&sf1O2S55!|I4Bf0!vr$Q4QO2f3f4O3!y3%!#D6$_!#AV$6!~#$!s7$O2g0:U1Q1!wx$`!}g%6!~P-1Q!#9t+Q!#9o62Q4o!#9A,!s='4!#9?%4O2S57O4O4S58!#8re1!#_K%2S59!v|2:!#7Z^g01`mS5;Q!#6o+!#9$,2RO2S5<!tR'uO2S5=O3Q4VO3Q59O3Q4T!#7E&2O2S5>!td+?!#9@_!yY%5=!su+@!sug<!su+A!su+!|AX!su%!vS%V!v#$S5B!t'+C!sdA5B!vT,3Y!#>$'!#:O&!|:Ha!#:A$i2d4__x!#x,$dQ!z}/2tQ1|Q1c!#Xs$!{z$2S5Df1O2f2!$>?$2S5E!|f&5O2S5FQ5F!$Bm,cf4!s>%GO2Q1|Q5GQ!#q;1!#:jC!s+$df0Q1dp+01^O1!#LI%^O1f4p+01af1p!#Vd&Jp+01KO8!}q&!#hA':VeS5HQ56O1Q56O3g0:XR!#73%[!$=p-!~&$O2S5IQ!$G/&!tE+!tO'O2!~S&af4O!uz$!tE$E!v[04`Q39Q4a!#FH24eO1S5KO2S5LQ4kO3Q!#F10!#38757f2!#D~,5Mf1Q4oO4!~tgQO2S5N!~o$!s7%t!#3,'O!zN+P!|J`!~z6!{Y'QQ5OO3Q5N!~g%!~\-R!}eg9!su+S!suC54!~/f!uT%5Q!ui&5O!uP$S5TO3S5U!#;f'!vK@U!v#0!~2W!~&%S5VQ!zP/1Lf3f!zm$W!~60!#Ky$5Xf3O2f4!~6+Y!~6&3O2S5ZQ5Z!~6-!s^$!~9&[Q1cf6f7O2S5\O2S5]!~J&]!so$!~JUS5^f0f5p+01b!}'&_!~T+_O1!#<n$!~H%p+01L!~M+8Q1r!$I$'!~9+5JQ5IO6!s?2!#Xz/}Q5J!#n%,5_!#W4$cQ22Q5_!#BO$!~}+a!~x'!~~-_!~~+_!~~-bf5!~~%`!t'/af0O2O3i2e1j!wp$eO6!#Y+$!tp/\!u1$`!tE-O2!u;2\!u;05a!u'/a!u'2b!u'6`!u'+`!u'-cf6O!$U3&!u$$!t}%!tx'!#_+8_p+01^!#_+$]!tj$!#_+$[O3f0!u'0^!$O7$!tT,a!tT+a!tT-df7!#`B$!u7'c!uu4_!x23!s|/b!s|+b!s|-ef8!uR1S5b!vT/b!vT2e!vT6c!t$+c!t$-ff9!vTA!vE$b!u]%2!$5#'!#I[%^!su$!sH$Q3PO3!s;$=Q11f0!#_[+!$NO$!sy%`f<g01HgS5c!t%&!sd%O2Q3PO2S5dg01JGS5e!t$2O6!#`l%5d!t$,!$OZ$3!t\0!uX%Q2S!t\1!#ae-fO1!uZ+`f>Q!tZ+!v<&2Q2SO2S5fQ!tU%!sy-!tU,f!sy0e!sy%!tX0!sb%Q3Z!tX2!#cs3gO!#cs%!t`&@!t`,!sj%O2Q3ZO2S5g!t`&!t%-!t`,g!t%6f!t%'!th0!t%%Q2E!wx2Ip+01h!ws-B!tX,!sZ%O2Q2EO2S5h!tX&!sq-!tX,h!sq&g!wd4g!sZ$Q1tQ1vO1S5i!tP2Gp+01i!tP-D!tP,!sb%O2Q5iO2S5j!tP&!sy&5i!tP/j!sq&h!tP4h!sZ$Q3~!tH2Ep+01j!tH-F!tH,!sZ%O2!#\5$5k!tH&!sq-!tH,k!sq&i!tH4i!sZ$Q1u!tH2Cp+01k!tH-H!tH,!sZ%O2!#KG%l!tH&!sq-!tH,l!sq&j!tH4j!sZ$Q1T!tH2@p+01l!tH-J!tH,!sZ%O2Q1TO2S5m!tH&!sq-!tH,m!sq&k!tH4k!sZ$Q1!}D24>!tA'S5nfL!tD,!sV%O2Q1!}8$o!tD&!sm-!tD,o!#uR$!t=/l!sS$Q1v!t=0!#vA%!t?'pfN!t?,!sX%O2Q1vO2S5q!t?&!so-!t?,q!#w2&!tA/m!sU$Q2?!uX2:!t?,rfP!t?,!sV%O2Q2?O2S5s!t?&!sm-!t?,s!#xh$!t=/n!sS$Q3O!t=27!t=,tfR!t=,!sV%O2Q3OO2S5u!t=&!sm-!t=,u!#zD$!t=/o!sS$Q1!|<1!#{4&!t@'vfT!t@,!sY%O2Q1!|;$w!t@&!sp-!t@,w!#{~'!tC-20!sV$Q1Q!tC4g!tC-xfV!tC+!sY&O2!#J5%y!tC%!sp/!tC,y!#}c'!tC/1!sV$!#Jd'!v|1!#7B'S5zfX!tE,!s[%O2!#KC-{!tJ&!sw3!tO,{!sw$!tL02!sX$Q2!tG30!tG,|fZ!tG,!sV%O2Q2!tB$}!tB&!sm-!t=,}!$-o$!t=/3!sS$Q2F!t=13|!t=,~f\!t=,!sV%O!sX$2S60!t=&!sm-!t=+6!sm%!t=04!sS$Q49!t=2!$1=&!tB&61f^!tB,!s[%O2Q49O2S62!tB&!sr-!tB,2!$21,!tG/5!sX$Q3_!#<q1@!tG23f`!tG,!s[%O2Q3_O2S64!tG&!sr-!tG,4!$3t,!tG/6!sX$Q1R!uh2x!tB,5fb!tB,!sV%O2Q1RO2S66!tB&!sm-!tB,6!$5U$!t=/7!sS$Q1tQ2?O1S67!tE2v!tE,8fd!tE,!s^%O2Q67O2S69!tE&!su&67!tE/9!$79$!tE/8!sS$Q20!t=2!$8,+!tD':ff!tD,!s]%O2Q20O2S6;!tD&!st-!tD,;!$8{/!tK/9!sZ$Q2!w%21i!tD,<fh!tD,!sV%O2!#`h$6=!tD&!sm-!tD,=!$:^$!t=/:!sS$Q3[!t=2h!t=,>fj!t=,!sV%O2!#u9$6?!t=&!sm-!t=,?!$<7$!t=/;!sS$Q1AQ2SO1S6@!tE2oQ1jp+02=!#Df+p+01k!tO,!sh%O2Q6@O2S6A!tO&!t#&6@!tO/A!sw,<!#D\22<!s]$Q4=!tQ2Dp+02>!xT,!#9I$!tN+!s]%O2Q4=O2S6B!tN&!st-!tN,B!st&=!xT4=!sZ$Q2!#@I11g!t}&?!uv1o!tN,!s`%O2Q2TO2S6C!tN&!sw-!tN,C!sw,>!uv4>!s]$!#hU'!tV1c!#Mj$2@O1fV!tZ021!tZ,!si%O2!#iB,6D!t_&!t,3!td,D!t,,?O1fU!th4?!sf$Q2!y33`fW!w]023!tY,!sZ%O2Q2!y,$E!tT&!sq-!tO,EQ1`fV!wZ4@!sW$Q2b!#=60+02E!tC/5!tC,!sX%O2Q2bO2S6F!tC&!so-!tC,Fp+02DO3g09MH!#T[$fNQ2N!tt,p+02=g01MPS6GQ1P!$Ry$6HQ1@!$vv+1!$|K1!s82!$>V-!$wN$!$|V3!s$;S6Ig01N3S6Jg01NOS6KQ6HQ6IO2dO3g0!xL$LQ!ti&~O1S6MQ1@Q67O1S6NQ6JQ6KQ6MQ6N!sX$S6OQ6GQ!sK%2!t/$P!sK-P!sK&Q!sK-!uf$R!sK-R!tJ&:Z7g0:[fg0:]Up+029!x$%!wc$Q11!$zW0}Q2iQ2DO2S6SQ2ffOQ4`Q18Q2_Q17!xI$A!#Nf$6Tg069mS6UQ6HQ1}f0Q5cfO!yZ$!s$$4Q2NO3O2!x[-5!wr$!y#'!yW'`fXO1!tW3!tL:6TQ!t?'p+02Ff0!t:Ig04WiS6V!$}30!$E[-dO1S6WO1S6XO1S6Y!xI,ZfN!tF3E!u+&O2O2S6[!#Y/$2EfXO2S6\!zX76:TS6]!u9$[Q6\g06;0Q6\!uw$!#vb5!#u|D!#u?D!#s{D!#sND!#ryb!#r5$jQ3!vx$^O2Q3EQ!#r{'!#rxL1@!si&_!#s$_!s+$!#rx35EQ!#rL-6^Q!#rC,!t@$!#rC[2C!#fm&2CO1fY!zs%V!#N-'op+020!#rC+O4g04ZZS6!{q$!z9$!{h6\!{W&S6a!z#2!~o$!#5L1A!s2:t!#5I0!{s/!{^$bO1!s$IS6c!#3~&HQ6cO2dO3Q6LQ!#4N-1BO1!#4K+!#b9'!sP$Qg0:_Dg0:a3g0:bbp!#4S+!#;5+BO1!|m%!x,$!#4b16Z!#4b%e!#3<72b!#4O-b!#39%!vw5!}}%FfYO2S6f!w'+g!#4uEp!#6L6!t]?!uP,!y/$!#e<%4Q!t<C!#4r2tQ!#4Z-hfN!t,&6!t&$EO2!t:$!va'Q6\O2S6iQ!yP5!{x,!$0<2!#wd$p!#wO%S6j!$43H!#uu+!#sG$9Q5OO3S6kO3S6lg03d9S6m!#sn&!#~}'O!$&'%O!$4j@!~;5!u8,!#>u$!xa$1c!#rs%6n!v%&c!$};$f!#fo%!$9#4!}\&!wd,O!$/e%g04PIS6o!xI$h!}Q52bQ6iO4Q6aO3S6pp!}QKA!}Q7!s>;TO1!s$KS6q!}N-q!#>N%4R0!}P$Q!#?u%2RO1S6rQ3a!sS'rQ3a!#>{&dQg0:f@g0:gop!}N$!uv%!#<3/tQ!#;{$s!tH'!v:7g04YQS6tQ6i!t-$S6uO4Q6pO3S6v!vJg!s546!vJPw!vJ-w!uu&8VH!vJ,6rQ1@!s{$S6x!vJ,6x!vJ'i^g0:kMg0:m<!vJ&!}c5!vB+S6y!}c$g08\AQ3cQ6uQ3kO2!sw$S6z!#k{%6iO2S6{Q!vB6!#?5$zQ6{g0:nkQ6iQ!#?5/!$'=05L!$'F&gQ4iO3O!$'5%!$'d2fQ4jO!$'Q2O3!~m8!$J[1!$7I$!$'P_5O!$${06|!$'5q5=!$6n,5OO!$'20!$&8M!#B2D!$&Z\6l!#AXG6l!#AX0VO1S6}!#AXr1Lf2f1O2S6~!$&K/4!$5T&f3!$&H%!$&E%!s0,6O2S70!$&L-f4Q1cf5!s@%1O2S7!sT$|Q72Q!u1$!#BIW!#B?1!#<G,!#BI>Q!#BD%y!#7q8{O4Q6vO3S73p!#BDh!#6/-!#B<L74!#4H+74!#B<8RO1S75!#B?+75!#B:+;0\g0;2Kg0;4!#\Z%!#B:%!#xj22B!#LA%7!%Nw$!#BC1yQ2DO2!#B@?!$$O+!#F|'6fO2S77O2S78!#BV62bQ78!s=86tQ77Q3a!s\;7!#Ae&3O3S79!#OgA;5iS7:!#Og6tQ6WO1S7;O1S7<!w>,=!y-81}Q76Q6{O2S7>O4Q73O!y6J!x|;!tZ1!#:]+@O1!s$KS7?!y;-?!xk'!y8,6@O1S7@!y8-@!sK&GQ1P!$oi$7AQ1s!sH&!s2$!#Ve$7BQ7>g0;7Ig0;98g0;:g!y]/7!%D}$=!#\X%}!yn6C!yn%Q78O2S7C!#FK'!%Dl$7>!#By$7>!tB$g04IXS7DQ7>O1O6g01^BS7E!$/Q$2?!%W:%!sT$!$^L$p!#xX$!#4a-!#;D%g0544S7FQ4i!#;$,i!#;X3fQ4gO3S7G!#;]'!#;C-S7H!#;D1!$?\$!$^$,5O2!$]b17I!$?xf~O2S7JQ3EQ5N!#;Y&7K!$>Mf!$@_'7L!#:qC!$>o,!u&@V!$>6+!s+&Yg04I5S7MQ!#Ud'2DO2S7N!#IZ$3Q!sA%7N!#=5&O!#JM&NQ7JO3S7O!~?'P!#:u&!#:qWi2f4__x!%BT$fQ!yD21Lf4f3O2S7QQ!$=x%Lf!${Y%!$\d%GO2S7R!{=%!$Fk$!#5D'f5Q5\!#^5$S7S!$]/H!#:[$!s+$f!#K:5!|G,p,1p!#:e$!#:`0!%R8&!$m>+!#7e$S7TO!$Ic%fXQ7TO3S7UeQ7Ug01aPS7V!$_/$Q7C!$YC$!$hV&7WO2S7X!${p&2AO2S7Y!#=a%!sU%!$8y'7ZQ!sA$!%W02!v{$<Q1LQ2uQ7XQ7ZQ!%Q\8}!sU0!s19}!sS&!%Pq%!$VN&37!$C0$!%QR%!sT$!%QM&7[Q7CQ7!v:'7CO2Q7W!#V~'!%WpM2y!%VH4~O<S7\OBQ7YQ7Y!t2'YO2S7]O<Q!%ZY+Ip+02H!vt%^p+02D!ve+1F!sB&!vl,!sG&S7_!vnB^!tz1!#<`%!w[,`!sA%S7a!t5,O1S7b!uqV!tt'7b!sa'!sd+I!sd&7ag054`S7c!sS$!uQ-!%[E&!tR'2O<O<!u]$!s'$!sF%!um&!s?%;O4Q7_!va$!%Kt-p+02IO!$]G&!$vD&!vd'I!vd/O2S7d!%[^4Q!%[Y6~!t%,Q!vK+IO1!vF,!uc6Q!u^%I!tK-!u^/I!u^/=O4Q7d!%\E'!v>&>f[!y5,!}'&eO2S7fO3!sO5!u\'J!u\1O3S7g!%\XG34!su$!sz%!w9+HO2Q7f!t2&!s[,!u}+!tf&hO1S7iO2Q!%\T^38f[f[!%]\%[O2Q7eQ7i!zJXJO1Q7h!weEJ!vT-!we/J!we'OB!wi%?O4Q7gg055DS7jp+02KO1!#Km&F!s6&O2!up3!#S40g05:WS7k!s1%;@Q!#:~'lQ4hO3Q4iO3S7m!$X#:!#>ca!#R<5!#_K%7n!$VF$7J!#R?1S7o!#=cI!sv$7PQ3DO3S7pQ3EQ4w!#<q'!#<mR!s+$!#<e3!$S`%!$Jt&4\!#<M%2!#<M03Q5G!#<M&q!#5H-rQ!$}u$AO2S7s!$}u0!#<[=^!xM$!#<[%H!#<['H!#<[$p+023!$s$&i2g4cstr!s4$g!s+$D!s+$E!s+$FO4i2h5heq_I!s7$h!#;u&>Q7WO2Q7YO2eO!#N0'!$#9&BO2S7tQ!#M{47=!#M{?7CO4Q!#LY$g01fOS7up+02@g01h0S7vQ7CO1S7wg01iOS7x!#5R&f0O2S7y!#Kp%!#gz21!~?5!$`D<!s%%5KO1S7zO1S7{O1S7|O2S7}!sR07{O2S7~!s:1zO2S80!s:&!|G$Q7lQ4f!|:'81!#Cu$!|@$S8!#]53!sY,!t^'7|O!$M?%!#IK0!sP,gO3Q7mO3S8!t%/4!t%&8!#I`-85O3O3S86!$bZ<!%$u47O2f7!%$c,7!%%UI6!s^25!%%O;87!#3-B!#J3D!%%1D!%$>D!%#S-!sH:W!sHC!#4/-!sH:!#KXN!#_K9!#_b\!#K-'S88!sVA7P!$n9,kO2S8!#c=&O7S8:!scBpQ3EQ!sX+S8;!#`=+!#`EZ!#6c$i2i4__x!%h$$ii2j4__x!$}B$jS8!#Dh$!s%47QQ1Lf7!%&v$8=!#4t$f7!%&v$8O2S8>!s:&3Q2A!s:'?!%6,%4O2S8@!#aT/6!{}$8O2f9!#aT%S8!%#W%!sb%BQ8BQ1r!$dy1Q1}f8!#N'$8C!#8\%9!#8\0:Q1cf;f<O2S8D!#8e%8E!#a|$8E!wP$O2S8F!#70%8E!#9$,8G!wp&H!#bG?!#b_O!#9M$!s+$!%f8$jS8I!%,N-!#OCCfxfzf{f|!#c22!xc%Cg01lNS8JQ7>Q1Fg01mnS8KQ1OQ1PQ1RO1O1S8LQ!#8<+Q7t!v6$!uh$MeQ8Mg058oS8NQ2>Q!#HT$@Q!$ai<!tr%!#uU'2Q6fO!$a`-8O!w%%P!$ac%8OO2S8QQ1!$af+2F!sz-!s}'D!s}+DO!$af'2GfZO2S8RO2S8S!t4/T!$ao-S8UQ7C!u[/!#<;'C!t\%VfP!%%&&!#:k9!#9E'!#8K-!sA;!#9i+!#:u&!#:j'80!#pP%!#9C'W!#p9-!s$'S8X!#9='!#7h~!#7h~!#7h~!#7h@8:!s@<;!#8Dt!#]F&!#\~2!#G,%nQ7OO3S8Y!#G5$8Z!xN%[!#q]G8[Q4TQ!#8k/\!tyX!t[%8[!ts,!#^j%>Q!t`%!%?$$!#9K,]g0205S8^!t;U!#:?%!uY,!%4889O6S8_O7!s$+!#:bg!#:Z$!#:R$!s+$B!~9<7QQ8=Q8>Q8?Q8@Q8AQ!#9Q'8F!s+$H!#9]2!#9P&!#9i+9f:O2Q8DO2S8!$tP-8a!#3b$b!#9U%b!#9U'c!sx'}Q8b!su'!#5d$!sZ$O2!#9`%d!%l8%8GQ8bO2f?!sD%O2!#9x~!s+$!%7-$!u[&!#89'8T!#<=-!u$%T!u$&1!#l'6!&Ki'!#r:0DO1Q8R!s_%S8e!%pd%!#;7$Zp+02G!sO-!sp+p,1pfWfyf{f|f}!#;2+p+021O@!#;7&5;iS8f!#c&%8KQ8LQ8VO2O1Q8P!u>'QO2O4eO:!$u`'Q!#L{%Q7wQ8VO3Q8PQ8QQ8UO6Q!#;A-AQ2HQ8S!#:J,O2S8gQ8e!#9U7D!uX%hfR!#9U]WQ!#Jy$!#3>$i!#8f~!#8f~!#8f~!#8f~!#8f84Z!#6nAY!#7_3j!#7_]!#9T-8Y!xx%k!#7W1lQ!#7R98_!#9[Ak!#L'/!#77~!#77q8C!#6[%C!#6['m!#6[,!#7R&8`!sB%n!#6V%oQ3bf?Q1LQ8nQ8E!#6T+!#6V~!#6V4!#6-4E!#6-8EO!%F_%2Hf[!tx'S8p!#9d+Q2H!#6D/[!sS$!se/!t-'p,1pfXfzf|f}f~!#6?+p+022!#6D&Q8fQ8e!#6?,hO2O1!#8W,S!#6?9AQ7vQ8eO1Q8hO3!#6'%8gO6g01nNS8q!#|y%BQ8p!#607!wS$S8r!#sO%p+01m!&Uk&!t2&B!t2$pO1Q8rO3!#sx&4!uj%C!vw9F!vw9F!vw+If\!vw,s!ti8F!sC%tfZ!z~6!#Io'81!$:z-!#~~:7~Q!#~p:8u!#fdO!#82E!#6|~!#6|6!#459!#5TWY!#4I/!#EMF4y!#4v'!#EO:7O6S8v!#56-!#50]!#4|67Q!#X+%1O2S8w!#X++5Df5O2f6!#W~'x!$UV%3b!#4f'f5!#Wk%y!{2&8y!#Wt%6!{&0f7Q1cf8!#X2$!zZ%z!#x{'8z!#Ea-{!s}&VO2S8|O2O2f:!#5BE!#50BBf0!#Yz2!}-2G!}-9G!}-+Jf]!u5,}!u5,}!#52,1s!u$$]!sV$!sh/!t1'p,1pfZp!&'^%!$yn$3p+024O;!#5#$O5Q!%[C02D!%\@9!#3j$CQ7vQ8sO1Q8t!#jP$;<VS8~!sc'!to$!~w'GO2S9!~p=!#gz15L!#h?'4fQ!#g~,!~b-91!~`~!~`8!~>P!|Eb!|<68w!#`n%4O2S92Q92!#`h24!{{$!{o&5!{o16Q1cf7f8O2S93!yc&94!$CVT!{A%!#rDCf[p!&2=%!$~>$5O9!#;}%!uO2!xw8!$8I/!s/%gQ7mO!xw95!#IeM!#IC~!#IC+!#8{,8;!#DHl!vZ91Lf6!#h#$96!#5t%6!#h#$7O2S97Q1LQ4~!s3%8!#6e,[!#p0$!#6e&99!#3^%9!%%Y+2S9:Q3k!y<[!s+$!#Ca%!#f0/!yRB}p+01@!#4Z'3!#4P'6g0;>>S9;!#@x+DQ7vQ8}O1!#?v-90O2O3Q8}Q90O!#4^&EQ7v!#7$8H!#7$8H!#7$'Kf^!#7$&!t71!#56'H!sB$3Q1WQ1NQ8LO!&Zf%S9<Q!$FU2tQ!$FE,9=fUQ!$b`8!tv4I!tv9I!tv+Lf_O2S9>O2S9?O2S9@O2S9A!$Hn79@!$IL:9?!$IL<9?!$eq79>!$rC&!s$&!$yT%!wh%!$H>At!$H>G!&VW&!s$GS9B!$H>+9B!$H>43PO1S9C!$H>+9C!$H>'7A!$49'!$H;+!{w'dO3!|2$!s9-S9Dg0;?_g0;ANg0;C=p+02@!$/F%9DO2Q7EQ2>!&$\$Q2AQ9D!#~w'3!~+3!$FK,!#:uf!$Dmr7p!$Cm_!#:{;!$C\07!#ng,!$C6W`p+02M!|-&J!#3g'J!#3g%]p!%6i&7!$C6=!|}$S9EO!$C6&_Q9EO3S9FeQ9FQ!$C1'!#Q`:J!}e9J!}e+Mf`O2S9GO2S9HO2S9IO2S9!%Z~-9KQ7WO2S9LQ!$Cs,9K!sI/M!$CsE9LQ9M!$Cs_7[Q9KQ9K!{='K!$CB0!$BW,!$BL6O!}L%Np+02KO!$BL0OO!$BL1KO2S9O!uGBN!$;e7!t6&P!$B1YOO1Q9P!$:eDO!u1-!$:e-OO!$?L,K!s'$!$=q+K!$B+&BO4Q9O!$B+7PO!$B+:PO!$B+09Q!$B+QP!$B+-PO1!$B+FP!tK-!u^/P!u^/DO4Q9Q!$B+/OQ1>fb!xm,Q!w]%RO2S9S!$B+-!sO'!u\'QO!$B+29T!$B+MO!sz%!w9+OO2Q9S!t2&!yE6!tf&UO1S9V!$B+dbfb!$B+%bO2Q9RQ9V!zEXQO1Q9U!weEQ!vT-!we/QO!$B+1FO4Q9TQ!$B#$RO!$B#0RO!$B#;!#Z95g!#Z-69W!#:SN!$@qPp!#xb$9X!$@q~}Q7r!z7,Q!$@;Me!va$!#8%%O!#9`'O!$@;+:!$@;&!s+$!$@37!s-$!$@&&9D!$@&7!#:1&Q!$?|49!$?|+V!#C:6J!#CQ8I!#D/;H!#D/=H!#D/8G!#D/1O2Q7uf1Q7vQ9KO1S9YQ!$@o&F!$@o$E!$@o@!$={,!$<N~!$<N~!$<N~!$<N{!#Cg&S9Z!#b%C!#qu19[!sXA!}z%!#qE+9\!#pNvS9]!yh9!#pH=!#p<+!%8i%!$:$%O2S9^!}N&8G!#BT-_!#p6$9`!$:H~S9a!#S>/!#FUE!#S>$Bp!&dn&Dp!%Wp&!#Fn%!$:T%Q8JQ9D!#n}+!#R3-!#F|+!$:D%9beQ9b!#}|'f!$tK1!#G%'!t\'!tp,O2Q9!vq$!vX,c!vu%d!$%T%9cO2S9eQ!$:<-M!sz-!s}'K!s}+!$UP%cp+02NfaO2S9fO2S9g!t4/h!$:</9iQ9K!uZ5!&N&$9jf6!#vm;!$8s~!$8s~!$8s~!$8sK9[!s@<!$6a;!$6{<8]Q!$6$V!#3|%!$6$'!$5e~!$5e^9^!s+$`Q1rQ!$4n$!$4K'9_!$4K~!$4KL9hO!$4K2!s9%O2Q!#Rd:!}d$!#Rd4KO1Q9f!sb'!}n,k!#}:/a!~B$!sY-!sz+p,1pf^!#aZ&!#5B+1E!#5B+p+028!#}F-9K!#5G+9jO2O1Q9d!uR'e!#}F5f1Q9YQ9jO3Q9dQ9eQ9i!$4\,f2Q2HQ9g!#4g,O2S9lQ9k!#3r4!u~$S9m!#3r>i!#3r~!#3r~!#3r~!#3r~!$36;!$2Hcp!$2H~!$2Hc!#3r/m!s+$!$1g0G!#3p+!$1g~!$1g7!#3J4L!#3J8LO!#_0&Ofb!t{'S9n!#O0,!s0,!$1t1b!s]$!so/!t8'p,1pf_!#A|'!#3['!#S4$!#3[$p+029!#3`/k!#3`,m!$2$09g!#3`62Q7vQ9kO1Q9m!$1}$9gQ9lO6Q8<Q!$WH1!#Z'&!t{$M!t{+M!t{&`!#5X'!tv+1G!tv,p+02:!#C~/!v@-S9oeQ9og0;DlS9pQ2>f4!wN<M!wN9M!wN+Pfc!wN,!$lz-9r!#5h4!'T-$9sQ9q!#pW+MO2S9tf5g02:5S9uQ9r!vx-s!#7Z$!t$+f3f0g0;FSS9v!s=-!s-42xQ3Jg02=@S9wg02=]S9x!u7$!sO1O2S9yQ1sO2Q9x!sC5!s$$5O7O8Q!#t2&f4!x6$rO1Q9sO3Q9qQ9tO4Q8q!'dz$!vi;N!vi9N!vi+Qfd!vi'!tl/z!vf5!sq$S9{!#mu%f8!$7s,f5!tm$zO1Q9{!$7p-df6!tj<O!tj9O!tj+Rfe!tj7|!tj5!sq$S9}f8!$7w;!#\S4!$+,$!#\S$8uO3S9~!$7T~!$7T~!$7Tzp!$7TG!#^s%!$7T,!$79~!$,{%!$6n48yQ8{O!$3~'{!#7<,!$6$~!{A7P!{A9P!{A+Sff!{A6:!&yh&}Q:!%1K,!$65&f!s`$!sr/!t;'p,1pfcp!&O,%!%|z$!%,Z%!$65;M!$65;f6!~+$|O1Q9}O3O2Q8~Q2>f7!td$D!tL+!s%1!$5@~!$5@d9Z!zLa!zC9!$56-9:!$4U]gp+02T!xI&Q!xI+Q!xI&dp!&TK%!&#M$>!$4U@!$3q~!$3qd9\!#Eql!uv:6Q97Q98Q!$33+:!|\-!$30u!x,A!#A_&!&e%+2<!$33+!#=z+7Q7vQ:0!$1r1!|~'O2O3!}70O!}b$8!$36+!#464Q!#468Q!#46'Tfg!#464!tO7!sp%3Q9<g04mGQ!%f<47;O1S:!$/C+:2f^!$39JR!tv9R!tv+UfhO2S:3O2S:4O2S:5O2S:6!#mR7:5!#n0::4!#n0<:4!#n07:3!$397Np+02M!%TQE!%Tf:!$39,!'C{1!s$@S:7!$39+:7!$3944=O1S:8!$39+:8!$39/C!$34,C!$3/':6!''7$:9g0;H8g0;Igg0;KVp+02I!#xD%:9!$3&4:9Q4d!$2}~!$2}w!%:5'4zO3S::!$33~!$33-CO!$3-Xip+02V!{{&S!#3e'S!#8l%!&6>+@!$3-=!|r$S:;O!$3-&hQ:;O3S:<eQ:<!$3-DS!}Z9S!}Z+VfiO2S:=O2S:>O2S:?O2S:@!yp&AQ1FQ4dO1S:BO2S:C!$31-:!zL%S:D!$3+E:CQ:D!$3+b:AQ:A!{?'AO2Q:BQ1C!$%~Q4d!sZ$!w1%CO2O<!$3e?X!}x%Ep+02!'h>&!$,i&XO!$3e1TO2S:F!v$BE!$,F7!t6&G!$3eYXO1Q:G!$+FDX!u1-!$+F-!&4A$!$1,%T!s'$!$/R+T!$3e&KO4Q:F!$3e7!'E@%!$3e5YO!$3e0:H!$3eQY!$3e-YO1!$3eFY!tK-!u^/Y!u^/MO4Q:H!$3e/XQ1>fk!xm,Z!w]%IO2S:J!$3e-!sO'!u\'ZO!$3e2:K!$3eMX!sz%!w9+XO2Q:J!t2&!yE6!tf&LO1S:M!$3edkfk!$3e%kO2Q:IQ:M!zEXZO1Q:L!weEZ!vT-!we/Z!we'!$3e&OO4Q:K!$3e%[O!$3e0[O!$3e5!$37}::!#9s%NQ!%M&~Q1}Q7qQ1CO2!s'%!$3:Mn!v6$!#85%X!#9l'X!$3:+C!$3:Q:9Q:B!$3:4!&OI&RO2S:OQ!$3@4:2!$3@'_!#CA6!$P28:?!#D6;>!#D6=>!#D68=!$3@<:AO1S:PQ7xQ4d!#~O%!z-$5p+02N!$3G~!$3G~!$3G~!$3G~!$3GG!#C{'S:Q!sVA::!$3G2:R!sXBN!$3G0:S!#qMv!ye9!$3DF!%FN%CO2S:TO2Q1|Q:T!$3O&:U!}c'T!sI&V!$3J$:W!#qY~!#SU/!#FnE!#SR$!'--$p!'aa%!%x&&+02@!#nG-:9Q!$3G-4dQ:OO2!$3;%:XeQ:X!$3;I!tZ$!td'O2Q:=!#`N0Y!va%Z!$$D%:YO2S:[Q!$3;-V!sz-!s}'T!s}+TO!$3;+WfjO2S:\O2S:]!t4/^!$3;/:_Q:A!uN&!#6I'S!tW%`!#j/7!#4#%!$39~!$39~!$39~!$39J:R!s@<S!$39~!$39/!#3n%!$39~!$39g:U!s+$W!$395:V!$39~!$39L:^!#R:-!}s%!$jk%Q!#Ro:T!#Ro8TO1Q:!%,Y%!#6@%a!#~R/!}W$W!sT-!su+p,1pfg!#a[&!#5/+1!&Zi+@p+02A!#~R-!#S`$!#54$:`O2O1Q:Z!uM'[!$348:PQ:`O3Q:ZQ:[Q:_!$343:]!#4`,O2S:bQ:a!#3k2T!#3k$c!#3k>i!#3k~!#3k~!#3k~!#3k~!$32{!#^e+!#3k~!#3kh!$325:T!#3i+!$32~!$32IU!#3C8U!#_4'Xfk!t{'S:d!#O$,!$3$1k!sS$!se/!t-'p,1pfh!#A]'!#3O'1O!#3O+p+02B!#3T/a!#3T,c!$3$0:]!$3$;:aO1Q:c!$3$$:]Q:bO6Q9]Q!$P$1lp!#YF$!t{$V!t{+V!t{&i!#5L'!tv+1P!tv,p+02C!#C_-1}Q:d!#{n-!#AZ+eeQ:eQ!$30BV!wL9V!wL+Yfl!wL,f!#7u%g!#5_2V!sF%h!t_$f!tU/i!#eS%VO1f5Q9uQ:g!v~-!%B&$:i!sX'!$3-$2;]!sl$C!s%$!#^A&!#]`&xQ3JQ9wQ!$2w%C!tb&j!u}-9xQ9y!#h<%O2O6!$2h5:gO1Q:hO3Q!tq/O4!vP&!$2o<W!vP9W!vP+Zfm!vP,k!tl&l!vP3W!sF%mQ:k!$6S+WO2S:nf9!vF$l!vF-!$:H$:k!vF+4f:Q9v!s8$!vD0!v</:j!$5x4!v1'!$5s15!v1$lO1Q:mO3Q:kQ:n!$5s'!$4/<X!v&9X!v&+[fn!v&'!v#&o!v#3X!v#%p!$5l&9!$5l-6!tf$oO1Q:p!$5l-nf7!tc<Y!tc9Y!tc+\fo!tc2q!tc3!#L5%rf9!#705!$5<~!$5<~!$5<{!#;_'!#H|F!$5<~!$5<J!%DC%!xj$!+W~'Q:s!#9V$!$5B~!$5B6Z!zo9Z!zo+]fp!zo2t!u',t!#;`%!$58$p!sV$!sh/!t1'p,1pfmp!+6_%!%1i$Fp+02G!$58<W!$58<!$'1$qO1Q:r!%DD$5=IQ2>f8!ta$!|W'ZO2S:u!|P4!$5@~!$5@c:Q!zPa!zG9!%CP194!x9&v!$5K]qp+02^!x\&[!x\+[!x\&np!+;a%2Gp+02H!$5K~!$5K~!w[$S!#H2l!uv:!$5K3:v!|j%!$5Fu!x$Ap!+BQ&S!}f+F!%AS-5?2!#;g%8!}=$t!$3w$4dQ:u!$5<$tQ:u!$55$9!$55>[!#4%8[!#4%'^fq!#4%/!t7+!~@+!%_k$!$5-$;ME!#38%!'dV+2^O2S:w!tQ'!tE$\!#`}'\!#`},_frO2S:xO2S:y!#AK+\O2S:z!#C&%!s`$o!s@/{!uP9\!uP9\O1Q:x!uG%S:|!xT$|!#Gg-!s6%CO2f7f8f4f5f!y?4!&}02!#4q-!$w/?PQ6mQ8k!#;s'!#3cf1=!s+$!xN&f0!%X~$:}!uo%f!u{1f2Q1c!'{}%:~!u|&;0!ul$}!vI,5XQ!sD'!&}26!#431sp+02`!v~&]!{1+]!{1%O5S;1!#3}8!vf\pQ6m!$Mq-!vfp;!&T{-;2Q;!uzDQ!uWs::Q6m!#B4-!uWtCO2S;3Q;3!uRM5VQ5^!x]@!#?c$Hp+02!&P;%!$6J&!#{,$!+HN'!}d/2!zA$4!'0G$!u0$!#xu,!+3u-r!#:1~!#:16!$$QD!%t8-5>O!&+f%!+BJO!x+/!un-|Q4}Q!+Ac&Q7RQ;4!+Ad]!#9@'Up!+8B$!w]&!+>c%Q4[Q!+M[&p+01WO!+M^%p!&97$!+<hU!#zM;4!$?DF!&|9%w!&|1,!w]+!t#]!+7<+6!&}2/!wgAS;!$2'$!+z+$Lf0!tf%2Q1rQ55Q1|f!sw&!$,'/S;6f!$K/&]O!%DE&!vt,EOI!,HW+!#;x%g057OQ:wQ:yg0;O8S;7Q!#;>/:{O3O3O6g05@T!sb&1!sb%p+02_!#<Q/]!#<Q']!#<Q,`!+fk%;8Q;7!#<Q+]O2!t{,!#<N+]O2O3S;9f0!}x&2!+}0&!#L?/!t>$!+3V'2!+3V,2aft!t>%:O2Q1|Q;:!'Ia$!~G&!#3Z&t!sR$!sf,!sz,!#A_$!#3U$p!vd$!$B~'K!#?F%_!$>,$CO6!#_~,!v7'!,LL&5E\S;;!sX'Q;8Q;9O4O2O6!uQ&3c!ux&^O!x?%S;!&Hr$=Q11!vK0_O2S;=!sT&_!vN/!s@$>O3S;?Q;7Q;=f0Q;!~v$!uf%S;@!%=|/^O1Q;!%V?&!t1/^!wV+^!t-/^!wV%AO2Q;<g0;Pn!u&0Q;5Q!z6-_O!${1&!vP%!yQ%9@Q!s[,O1g0:5\!s7/!'T]';AQ2^!tG1BeQ;Bg05XDS;!|X$;?!y+$!w:'4!w:/Q!w5+b!y?0!+'j'2!+'j,2cfvO2S;DO2S;Ef0!wa%!vT%f1!tW,!w$$Ff0!+&W,!,SW$!tD5a!tD0!+/5'2!+/5,2bfu!~&$;F!xz&!#;z1!%h}0g03aeS;G!s1%bN!yM$j!#>i'H!&bJ,;I!&bJzOQ6mQ7!&y,&!#:LOVQ7nO3Q!'C3+QQ7O!'C$'!#RLj!$M1$2Q:~!$C$&!&aT$1}f2f3!#69$}Q5X!&b'$3!#RHIwp+02dQ5H!x$&dfwO2S;JO1S;!%h/&a!#3?'aO1fs!#;,'!#GI+!z?,}!zB,Q5HQ;!&<L&;EO!'^Q'!yU-!+21'2!+21$;JO!+0f$!zC'6!zC9df0!z{,b!&v%$!{>-!t-1}!u>-;K!#66$L!{R15!t59cQ;L!t6,a!t6'g01Kl!$\W0tQ!$\O+fn!$\LJb!#Mc8bO!#P5&efxO2S;MO2S;NO2S;O!$>[9;O!$?9:;N!$?9<;N!$?97;M!$\I26p+02^p+02]!'ESQ!s;'67O1!s$AS;!'`S'HQ;P!'7p/OQ7Bg0;QQg0;S@g0;Top+02Y!yi&;M!uG$!,[i7AQ!,]7+S;QQ2ffo!v%5f0!v?8!w|8c!w|9c!w|+ffyO2S;RO2S;SO2S;T!wF;T!w|<S!w|>S!w|9R!$D723O2f7p+02_!$Cw$^!'8=+5Je!vT$sO2g05KES;U!#:>&!s<$3S;Vg05KeS;WQ;V!}S%!sI+R!sI&XQ;WQ;XO!wB1!w'%p!vm7!v=$gfzO2S;Y!w8Md!w89dO1Q;YO2S;ZO2S;[!vN;[!w+<Z!w+>Z!w+9Y!w+78p+02`!w+%_!,Fx$!vH%Y!vH&\g05L>S;]g05MdS;^!vG%fq!vD<hf{O2S;_!vDMe!vD9eO1Q;_O2S;`O2S;!uf<a!vD<`!vD>`!vD9_!vD4S;bf9p+02a!vJ$!$hp?!'Qt1!#3n4t!s\4!se-5iO1S;cO1!s$WS;d!#44,d!'=z$;eg05NDS;fQ!'n9+s!$iA+!'>J&;g!'>o%2SO1S;h!#8o/!uL/!tl5S;i!sv&;hQ;i!sv&jg0;V^S;kg0;XMS;lg0;Z<S;mp+02\Q;bQ1!'aA+p+02if|O2S;n!s8$!,Y/$5TCS;og05TaS;pf!,_x%1S;qQ;!~p+Q3JQ1r!sY%Q;of0O1!sD$!s8%f1Q3KO3S;r!#?=$!s<&0!s<$!s[,1!s[&!sK%S;sQ;!sy-2!sD0g05U>f0O1f0n20010!s#$12!s-%0i2k1!#AE$k!se$!,JM$kf0Q;p!ua&jf}O2S;t!uF$S;!#os'!tA+p!,fY%;v!tv+11f2f1O3S;w!u@&3!u6+p!'O-%;x!sU$!u;'yQ;w!sI,!+Rv$;z!sI-g05U`!t9%!uB9!u=$!'7&%!ts&;y!uF$>!s+$8f0!uI&kf~O2S;{Q1s!sO&!'bL=!+[++;|!#Fz`BQ6m!+qR+S;}!#r3C!'pl+;}!#Z'JQ!#FF,!'bF$!%+p%3S;~Q6~!s@,!+uA$<!zh$3S<1!#Z4:f0p!%ZO%2lf4f|O4S<!#NS'i2l1H!s3$l!#Nh%lQ3cQ;!&Mw%<3g05V@S<4Q!|<&!w35!vvE!vIP!#YY:!+fAG!$U=-<5!w:R!v~&!#V^&<0!#V4$<0!$Sb%!w#=f}!|y%2fz!$^q%CO2O6i2m2z!tJ%m!#44$p!%wS$ffr!#8t6n!#:dL!+MW%S<6!#:g2fO1Q;nO2S<7O2S<!'S5:<!'S5;<!'S5=<7!#:g8n!#:g4<9O2S<:f:g05WiS<;Q3oQ<:Q2NO2S<<!#40%11Q1^!s=%!,I1+S<=!sE7!,I6&S<>!sE7!,I81S<?!sL7!,I:&S<@!sE7!,I<&S<A!sE7!,I>/S<B!sJ7!,I@/S<C!sJ7!,IB&S<D!sB4!,IA&S<EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2Q<;!sj341O3Q42O3S<M!tM6!,D$-S<N!sH7!,D&,S<O!sH7!,D+&S<P!sE7!,D-&S<Q!sE7!,D0+S<R!sD4!,D/&S<SO2S<TO2S<UO2S<VO2S<W!+}d+^frQ<9Q1!+FK&S<XQ5z!#l`&2Q5z!#]v%42O2Q5cfr!sR+2S<Yfc!#\_'1N!s+$1g03L=S<Z!s}/2f0Q<Yi2n1en10112<00021012n0!+HT$e!sl&<X!s5&5cQ<:!t:/[Q5e!t{2!tJ4Q<ZQ2N!tE1[!t@41!t1&<MeQ<;Q<NQ<W!v-3QO3S<\Q5x!'yO%!x[$Q5x!$s\%!xj%!v/'QO2S<]fd!t^8!st%!tY$]!us5!y\'!uv+\!s8,!uy&!t+$^!ut,Q!uo>!t7&^!uj5!s},<N!um%OQ<V!um3~O3S<_Q5v!um,tpQ5v!um,t!um,~O2S<`fe!um<~!t\%`!um9t!um/_!s8,!um&!t+$a!um,~!um>!t7&a!um9!s}%<O!um%PQ<U!um23OO3S<bQ5t!{_'7Q5t!{_'7!ug'3OO2S<cff!ug;3O!tV%c!{K77!ud-b!s5&!ua%!s~%d!ua+!+Tk/!ua2!t1'd!{<7!sz$<P!u^%QQ<T!u^22?O3S<eQ5r!u^':Q5r!u^':!u^'2?O2S<ffg!u^;2?!tS%f!u^7:!u^-e!s5&!u^%!s~%g!u^+!+Xb/!u^2!t1'g!u^7!sz$<Q!u^%RQ<S!{,3vO3S<hQ5p!{,'2pbQ5p!{+'2pb!{'+vO2S<ifh!{'<v!tW%i!{'72pb!ud-h!s7+!{%&!t&$j!{%,v!{%>!t5&j!{%7!s|&<Re!u_3SO3S<kQ5n!x?'>Q5n!x?'>!u[+SO2S<lfi!u[<S!tL%l!x?7>!uY-k!s5&!uW&!s~$m!uW,S!uW>!t1&m!x?7!sz$<SeO4!s$,Q<<!xO%=Q<L!}g3[O3S<nQ6>!s?'hQ6>!%%4&h!}g+[O2S<ofZ!}g<[!tc%o!un61h!un-n!s5&!}g&!s~$p!}g,[!}g>!t1&p!un6!sz%<=!s&&;Q<>Q<K!}k3RO3S<qQ6<!s?'iQ6<!ub'i!}k+RO2S<rf[!}k<R!tW%r!ub7i!ub-q!s5&!}k&!s~$s!}k,R!}k>!t1&s!ub7!sz$<>!s&&;Q<?Q<J!ub30O3S<tQ6:!s?&!#Ee'Q6:!ui&!#Ex+!up'0O2S<uf\!up<0!te%u!up6!#Fn,!uw+t!s<1!u~&!t4$v!u~,0!u~>!t?&v!u~6!t%0<?!s&&;Q<@Q<I!v,267O3S<wQ68!v,'vQ68!u~'v!uw'67O2S<xf]!uw;67!t^%x!uw7v!up-w!s5&!ui%!s~%y!ui+!+[}/!ui2!t1'y!ui7!sz$<@!s&&;Q<AQ<H!#4y2!{M$zQ65!ub'xQ65!ub'x!#4y'!zM${f^!#4y;!zB&{!ub7x!ub-z!s5&!#4y%!s~$|!#4y+!{M>!t1'|!ub7!sz$<A!s&&;Q<BQ<G!#4m2_O3S<}Q6!#tZ'!$Z>%63Q2~!#4j%_O2S<~f_!#4j;_!tT%~!~-7!#Mx&!ud+}!s:/!#4t%_O2S=0!#4t+_!#4t=!t;%=0!~87!t#,<B!s&&;Q<CQ<F!un249O3S=1Q6!,#N&!#OL%Q6!'mv'!#|~&!u{%49O2S=2f`!u{;49!tf%2!x\7j!u{2=1!s:/!u{%!t0%3!u{+!+hM/!u{2!t;'3!xf7!t#,<C!s&&;Q<DQ<E!#5:2FO3S=4Q5~!u{'|Q5~!uv'|!#5+'FO2S=5fa!#5+;F!t\%5!uq7|!ul-4!s5&!#4v%!s~$6!#4v+F!#4v=!t1&6!ug7!sz$<D!s&%!uY21O3S=7Q5|!s?&40Q5|!#?}&0!uY+1O2S=8fb!uY<!#O%$=8!uY640!uY-7!s5&!uY&!s~$9!uY,!#P9=!t1'9!uY6!sz%<E!s&$!#@%-!#@/%1Z!t<$NO2eS=:!#VD6?O3!+|0$2fO!v2$;!#Ty6!,k@'!sL'!#Zz6!,kB+!sL'!#[%6!,kD+!sL'!#[06!,kF+!sL'!#[064JO3Q<6O3S=!#[06!,k32!#_8$S=AO3S=B!sT4!,k5-!sQ$1S=CO3S=DO2S=EO2S=!zX$GO2S=HO2S=I!#WL4TO3S=J!s9$=Q11!,$y&2gO!+nQ+=!#Aw&!w?+Q=!&]e&!wR,!#9E&TO2S=Lfj!#9E;T!y6%L!zA7!xH,!zH+J!s<1!#9S%!t4$M!#9S+T!#9S=!t?&M!zO7!t%/=;eQ<;Q=<Q=!#>v21uO3S=N!vF0C!vF4O!vF'!z9'Q=!&YJ%!zL-!vF'uO2S=Pfk!vF<u!u,%P!vF7C!vF5N!s<1!vF&!t4$Q!vF,u!vF>!t?&Q!vF7!t%/=!#Je$==Q=!#?Z23~O3S=R!vF0E!vF4!#Pl&!}3+Q=S!vF'E!vF23~O2S=Tfl!#=L;!#WQ$=T!vF7E!vF5R!s<1!#=P%!t4$U!#=P+!#Xj=!t?'U!vF7!t%/=!#KI$=>Q=!#@>25iO3S=V!vF0G!vF4!#_&&!#4,'Q=W!vF'G!vF25iO2S=Xfm!vF;5i!u,%X!vF7G!vF5V!s<1!vF%!t4%Y!vF+!,8Y/!vF2!t?'Y!vF7!t%/=!#L,$=?Q=!#@n22EO3S=Z!vF0I!vF4[!vF'!#7#&Q=!'}4%!#7:,!#;i&EO2S=\fn!#;i;E!u,%\!vF7I!vF5Z!s<1!#;w%!t4$]!#;w+E!#;w=!t?&]!vF7!t%/=!#LF$=@Q=!#A923ZO3S=^!vF/!#qW4!,A31S=_!sl&<6Q=_!vO&<6!}0+ZO2S=`fo!}0<Z!u/%!#bl5Q<6!vA-^!s5&!|z&!s~$!#bf+!,B9/!|z3!t1&!#bf5!sz&=!#Lo$=BQ=D!yS3SO3S=b!v30!#<L,!v,%!v'+c!sd&=AQ=c!v'&=A!yM+SO2S=dfp!yM<!#Z+$=!#a}40Q=A!v'-b!s5&!y?&!s~$e!y?,!#[7=!t1'!#l`41!sz&=B!#Dg23PO3S=f!uz/!#>r'gO1!|T/g!uw'CQ=g!uw'C!x|+PO2S=hfq!x|<P!tl%h!uw7C!uw-f!s5&!x|&!s~$i!x|,P!x|>!t1&i!uw7!sz$=D!#E,1Q1\!|P$!#Ak$O3eS=j!vA24=O3S=k!vA/!$N}$!#3j/l!s\'D!#3j'l!#[y&D!#3j14=O2S=mfX!vJ;4=!u?%!#`I40!st-!vQ,k!s<1!#N#%!t4$n!#N#+=!#N#=!t?&n!vX6!t?6!#E;+=O3!sG0S=of<f=Q4^Q2\Q2!-yt-Q1s!$Gg+hQ!$HY'f!$HY-!s3$sO2O2!$H,+fO2S=pO4O4S=q!s}$!$Hl&;!$Hl/2Y!s+$Zf0O3O2S=rO6i2o1!-dL$oQ!$SH$5HQ;nO1S=!-1s$!sp9!tu+i!tu,g!tu/g!+,1$!tt/gO2S=t!$K6/4Q;nfx!$Jm-:!t59!v+2<7O2Q!uh$2O6!u-&;t!t~0<!so9j!so,h!t~/h!t~5h!$M310!+\q$6!v2_!x%'!u~'f!,{d$!+2A$I!u};!w~'Q=q!/$$$eQ2[Q2!}O$gQ2]Q=pf|!y6/!$+}'4!yx&2Z!tg$!uM%4O4g0;[k!s]<!s~$!sW,!}\'!%yo,!}b$S=uO!%yo&|Q=uO3S=veQ=v!%u{2l!#Mr$w!vt&!%A}&F!sB&!$oD+!sG&S=x!%u{@=wQ!%o\6!t6&y!%u{YlO1Q=y!%n\Dl!u1-!v9&!tM+!%sC'h!vY-!uM&!s?%_O4Q=x!%u{7mO1O!%u{8mO!%u{0=z!%u{Qm!%u{-mO1!%u{Fm!tK-!u^/m!u^/aO4Q=z!%u{/lQ1>p+01@!xp,n!w`%{O2S=|!%u~-!sR-!ub'nO!%v%2=}!%v%Ml!s}%!w?+lO2S=~Q=|!t8,!yQ6!to%>0O1S>1!%v/c!$<K&1@!tV+1@O2Q={Q>!zZYnO1Q>0!wzEn!vc-!wz/n!wz'!%v8&cO4Q=}!%v8%oO!%v80o!zG%!t2$!$bP+k!'L-2>2!$B<2!+qn/2!s6:4p!,vh/>3O!+:m$!s9+!$Br_!'}M%!-%O$1O2S>4!$B}&>5!$?ZB!$c;E>4Q3D!$vV%!-'d'>6!t$+4W!$?IQ55!#5g$f!,iP-!wF$|!+o[%!$?K<!wv%31!#7Z$mf1f4!$?S&!s+$!%wf5!s+$h!yW'!'Qw3;G!s+$H!+c?$>7Q;I!'Qo&>2!$g\,!,'3-!vjV6k!$G`0>8!waaVQ6mQ6!%-G&S>9!$hVIV!tU2:!${gZ!#C~$6n!$HH$>!#eO%f1Q<0O3S>!-|:&!$I,$!${sB!$Dj%Q5HQ;tO1f2fyO5!$Dr%9O6!$sx%mOCi2p2H!-Ii$p!$Q0$WQ;\O1Q;]Q3K!$Xx'!$V?1;eQ!$T>$;gQ;jQ;kQ;lQ!$Rx6!$Rl,Q;q!$Nx%!$RS:!$R0+f!$Qe$S>=!$RS1!$Rv+!$RS&!$P>,>>Q>=Q!$RS/!$P9/X`!$RS<!td$kQ3JQ>>!$RN+!$R74v!tQ%;WQ;wO1S>?!to&;WQ33O!ua+x!$T;->@Q>?!s@'z!$T70YA!$QuC=!#7|'Q11Q>@!tm$=!s+$<f0Q!$Qi>!$M\Cg05YbS>!{H9;}O6S>B!$M}M>B!$M4T3M!vE'CQ6~Q<1!s8-D!{N;Q!$P{+!s-$!$Pv+<3Q!$Pf-!#4Q%!,EVN!uhP!sH;!,Exp!$Q+$!%CrX!v#0!w&%!'^G-!,%\/70Q!,%K-7!#9;%71!$Qc8!s+5!$uH7f0!#L--!#LE&!$R=,p+02Rp+02Sp+02T!%Hb&!#MQ$!$RF0jQ;n!#RBH=!%+E$>EQ=pO4S>F!$iy&!#JL0!#W>%f:p+02bp+02a!#Vf&>f|!#EW+kO1!#@b'=!s+$cf0f}!$fr$!#LH-gO1O2S>G!#IJ/!#5L$:g0;]\Q=u!sw%!tN$ip+02`O6!#Br&!/5iDGQ1KQ1M!/5,,!t^%^f:f9Q2b!/`a$!s<,;f:!,Y+%a!s=/<f;Q1!,[,+e!sB/=f!,\t&k!s=/>f=!#W6&!/^?$!sA,?f>Q!,`F$pO3!/6U>!/VG,2OQ!/U|34=O3S>H!/V#'Q!/P{6!ym$!s+%1Q!/Om~!/Om:S>I!sA8122!s+$!%?$$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:S>!/Yp%!y&$Q1>f~!z3%f!$hl$2O3S>K!/;11!&,|$>L!#S''f3O!#CI%kO2S>M!sV-f!'oP$12Z!s+$[!s+$\i2q2IH!s2$q!tH&!z;G2lQ2mQ2nQ!uwoN!uw,jQ1>f}Q7W!un%O!un1!s-$O2S>PQ1LQ7W!sX$O2S>QQ2o!tg$!#Vf3j!sW%R!#Vf&p+01AQ>RO3S>SeQ>S!#Vi%!ss%l!#SD/!s8&S>T!+uUAW!s:0!#3d%1S>UQ7\p!#P`+=~O<f1O4Q>TQ2pQ!u<%!#TX'!%H/'>V!#TIM!s93O<f3O4Q>V!#SW-30!#Qq%!'Mu$S>W!#SH,!sC-!#S;+3S>X!#S9L30!sn%!#Qa&30O2S>YQ>W!t%+>U!#RrgD!st%!#Rr'D!'_q$!w0$OBO<f5O4Q>X!%d%+!$l39!s+%S!#PU-f2Q>3!#PIa5NQ6m!%G#&JQ3D!,OS+!#>'A!#Ba9!%O[@O!#KB/O6!t3C!%am-!+-y84O6!#?LQ!%h5-=!wz$Q1>f!#Yw-3Q>;!#CZ,ZQ5Wf5!#3D9!#>|-Bf0Q3Mp!'+D%32f1f:p+01!&J?0!#QQ5S>[!%B,%Z!s+$[!s+$!/Kt$q!#<VL!uD$!/KA09!#79&!#761:O!#_^&F!/KP&!/KA$!#5}n\!#5}+!#^_1!#8|+!}r&]!#662!#9%$1O2S>^!tv+!#9-'!#5A,_!#6B5l!s_%`!#6B-CQ>`O3S>aeS>bQ>aQ7V!v225O!#bj6f5!#5B0c!&`#%!#5DH!sd$>c!#]\@f5!t6'!#]V&!tZ%O<S>d!&_#0!tv'1S>eO1S>fp+02n!#h/'>c!#DZ0nO2S>g!#8[@>fQ!#aU07a!tP'1S>hO1S>i!#h,S>eQ>i!ulA!v<+hQ>d!#e2&n!s'$!#cQ+nO2!#9y$S>jQ>g!#gj3Q1If6!tx%k!x'5!x-$6!x-/!~D-2S>l!x8L>k!v8,!t>&m!#gwB!tj&Q>m!xmB6!tu'!xm+6O!#cB&<f3O4S>nQ>l!#;g/2!|_&F!y-,7!tf%oO1S>pO2S>q!#;{-!sW-!v8'7!v8;O3S>r!#<<M2!t/%!#<<'2O2Q>q!t?,!yu6!t{&sO1S>tO1S>u!#<]gF!t@%!#<]'FO2Q>pQ>u!z~SoQ>t!xME7O1Q>s!xMB7!w2'!xM+7!xM,!#>B&S>vQ>rQ7jf8O!#hh+f8!#3{$w!u/,!#>^>!,[E+!-l1&q!#>^D!,Y>D!#>%V!+d|$7JQ5<!%Ku$!#>4,S>x!#d%_5<Q3EQ7J!#cI'y!#d%H!-ro%!%M_&3DO3S>zO!%`wb3SQ>DQ7Q!#4+0f3!#9+-{!%a'K!&U'%35Q1Ff:O1f1f=!{0%!&bDI!tm$!#?-5!s+$;f0O1n01128010201111!'EP$jp+0!-+H$_p+02^O4Q10Q>JQ>KQ>LQ>M!#9z$f4O!%8M&l!#39-!u6$!#No/!s+$!#Ni%>NQ>OQ>PQ!#Lg$1!/vU'!%4:&!sq/Q!#ADB>\Q>]Q>^Q>_Q!#=b+!#@Z&!#:W%|!t%&!'Ge->!+Gw%>cQ!s1$!#;^@|!#=O,!#3=I!#>/+>dO<Q>}Q>}!~U&>}O2O<Q!#:e$!#7v$!~Q0!~B/!~E6!-vjb!#r#$z!#r#'!,fU'!~[}5<Q5=!~[4!~Xa=Q!-uE-!~UI>zQ!-u''59!#LR-!#b~e!#BV$7!+oO,!#tw$=Q11Q:~Q!/\-$!#Jj'~Q1Lf5f4O2S?0!zI${Q1cf4!|Y2!#3/C!s+$d!#35-p+033!#3:&4!#3:&7!#3:~!#3:5p+02]Q=:Q!$;932bO3S?!vR%=!#N5$;t!#pk'!|2%;n!vY+!$@y2bO2!,~t$r!s2$!$:c5;n!$9C+?1!s5&!$A$%bO2S?2!$A$+b!$A$=!t8%?!t151!t10!$:N'2bO3!s@&!uh2@O3S?!-=R1Q>G!$=y,?4!sZ'`f|O1Q?4!#>c&`Q=uO1S?5!$D<'@O2S?6fU!$D<;@!u/%!$`v40Q?5!v:-3!s5&!v:&!s~$7!v:,@!v:>!t1&7!v:6!t1/!v:,@O!t<'!v:1!#fF'S?8!v?0c!#k@,>G!$GS,?!-,]3fO1f|O2Q?9!vS'!s@-Q=uO2S?!%%E'!t?'2S?;fV!vb;!sL+f0Q?;!vg7!%%O,?8!s5&!$XF%!t0,<!$XK+!-C~3!vq2!t@0<!vv7:!vv6!#i}+!sE%!z72TO3S?=!vv0g!$?9+!vq,!$|g'g!$AM,??Q?!$|t&??!z=+TO2S?@fW!z=<!$^1$?@!vT7?!vT-=!s5&!z=&!s~$A!z=,!$_<=!t1'A!vE7?!z=7TO3!s@&=o!vC26!}T$B!vC0o!vC7!&%0&!sD+!vC$DQ?!'4b&?D!vC'6!|Z$EfY!vC;6!|O&E!vC7D!vC-B!s5&!vC%!s~%F!vC+6!}Z>!t1'F!vC7D!vC66!}Z$DO3ep!'3p&Sp!+5>$!#D-1!,?9+!#tq%kO!%jp&k!#PQ$!#BP$p+01BO2O!/RX/!sI%!#w^%!#D\P!tF4j!tF+j!tF-mp+01A!#Dp$R!#xo&!#DzT!#C$=!+oN>!,:,+!//d=!%s?b!#f+$J!#CA~T!#C6Q!/0SD!'$,WDQ!,pw-Q8v!-+?ER!#D>H!#D8%U!,Z04O!&Q=z!#3h$3f4O3Q>~Q?!$$A'!#C|$f6!,Hn$Q99!,I//5f6O2Q93!,I0,!#DK7!#DWC!s+$!&QD,Lp!/hj$Q!}Z132O!#ao$!#Q9'd!s<&!}/%32O1f5!#E2%p!'T4&]!&El&!#E<:!#E:uPp+02Of=f!#Aw&!&+x'hO!$%%+f0Q2!-ZS/L!sN%Q>FO2g0;_G!$&u'!$&T%O6!#~-1!$Zj$i!0U;%!#6:%>H!#wS,3!&S1$f?!&$S%!0T$,!0So:!$QU+2[Q2\Q>}Q2]!$SM+mO2S?G!#6;/!$LV%d!s2&!#5^%m!$Qf,!#m6'c!#u6&1DO2S?H!$,S+o!#6@+!sj$}!sw-5HQ?!+dI&?G!$]a%3O2O6p+02Sf7f6f5f4f3g05ZF!&Uq%kfB!%{{%!uk&fDf2O:f1!$ZJ&!uT$!#7D$o!#T6,?I!uf0nO2S?!/?S&!t`$n!uY+nO1O4S?K!u\2!&#&&31!s]$O2O1S?L!ua+30!ua,n!ua/nO1Q?L!u\%J!$`=%!$[D-7!wm&=r!$Wk%!#>u'!t<%!w[0n!uC%MO2S?NQ!$YA-7!x\?!wh&!v-/O!v-0oO2S?P!t90o!sN%Q!u=&o!v>+o!v>%R!v>1f0!v%,!&$0,o!v%/o!$Z^'?PO4S?!0Y},!|?%!$]t+?NO1S?T!uYM?OQ!ta3!um&2Q?QO2S?UQ!t?5f0Q?N!#=[$6!&&t:!t73!y`$?JQ?M!yQ9!tS2?N!y:JN!y:0!tt%!v/-UO1!v+0D!$]n732!t1+30!t1-30!$^z330!$^z1=Q?U!#B#$!v&-C!t59!xQ>Q?U!xR+O2O6f!&IA$Ii2r2H!#UT$rQ?T!w<+!$^c&oQ!}&+2Z!|w'30!$^H%a9Q!}g>!sf$!sZ,!#GM&M!#w5-EQ?MO3S?VeQ?V!$^<134O1O1S?W!v6&!#Y[%!#|D$4O!$^<030O2S?X!#`Z@?!$-o/!$Wi&!t6'Y!$^<X!tY$?Y!$V`C34!u1-!#lr&!tM'!$[\&!$,h&>Y!#u_$gO4Q?X!$^263!#zF8!s@&!#u7/?Z!$^2P!sg$!v<+5O1!$^2E35!tK-!uT/5!uT-2iO4Q?Z!#tp/4!#r~%H!xf,!#vX$?[O2S?\!#tk-!sR-!ub'!#w}/O2O3S?]!#taM!s'%!#ta+4O2Q?\!t5,!yD6!tl&^O1S?_!#t\gH!t;%!#t\'HO2Q?[Q?_!zMX6O1Q?^!wwE6!v`-!ww/!#yk+!$^/%kO4Q?]!$^/$37O!$^//37O!$^/+!s%%!,'^>!-Q[,!#M+4!#tq64!#u%4!s6$57f4!,qF-!,r4-p!sA1!$LeC!$]rC>!#LlC!#txD!#tK,!$]~$!#hAc5Z!#5g$!#g\-f1O2!#Jx%8@!#J<R!$^S'9!-B_$K!xN$p+035f1f4f?!zZ%8!#I\F!x}<!,1T'>7!x}B!$^fD!#R79>8!#QeD!$]}-!sH9!-WM,!t6;:!$9'S!#x},>ZQ><Q7Q!#O{&!#m90!w|G!#le$!wx$2!#G0+2!s;$O2O!$9+%!+[]$!#y+&!$^C&!$Y[%!s+A12!s+%1OO!sd$mOCi2s3Hn!$^v$sf0O1n200112^01021112n!#Np$B212^Q1}!&=G&Q7DQ;MO1O6OA!sC$!$w_$l!s2%i2t2E!&%o$t!sD-Ii2u2M!$x7$ui2v2H!#@D$vi2w3HAG!s3$w!s+$J!su%i2x2H!sW%xi2y4ZRg!s4%yi2z3HT!sf%zi2{3HT!$Y0${i2|3ZRs!s3$|Q5cf^!#^{$EO6OCi2}2M!s\%}!s}%!tC7~3ZR!{q%~!t/%!t$%!sy,U!%%=$;O6O!|G%u!sa%!ss4!s`4!#cu%3O6OC!s6%3ZO2fKO6OAO<OAOAO<!sN&bO2S?`f0O6!s7%!#gz+2!sT%!sN&@O2f1O6Q!sR%!wV&V!s+$U!s+$T!s+$S!s+$R!s+$Qi303LA7pB2130i313LT!vw$31i323LA!vj$32i333LT3!s3$3i343LT4!s3$4i353LS!sM%5i363LS!sM%6i373LS!sM%7i383LS5!s3$8i393LSP!s3$9i3:3LG!s3%:i3;3LT!s3%;i3<3LA!wk$3<i3=3LA!t%%=i3>3LA!t%%>i3?3LA!t%%?i3@3LT!{{$3@i3A3L!y2%3Ai3B3LA!s@%Bi3C3LT!sZ%Ci3D3LS!sM%Di3E3LS!uz%Ei3F3L!yf%3Fi3G3LS!vI%Gi3H1!va$3H!|B${!s+$z!$d&$n211100001012!s/$00i3I1a!sW$Ii3J2W!t=%Ji3K3H!#I'$3Kp!yL$i3L3HS!wr$3Li3M1!|C$3Mi3N2P!s2%N!/]f8Wp+01V!#[$$!0;4$!/]f$SO3epB013G!s+$F!s+$E!s+$D!s+$C!s+$B!s+$A!s+$@O4!s-$?!s+$>!s+$=!s+$<!s+$;!s+$:!s+$9!sR&8!s+$7!s+$6!s+$5!s+$!sD%3!s+$2!s+$1!s+$0i3O2HP!s2$OO4i3P5Hret!sI%Pi3Q4Hret!s4$Qi3R5Hprom!s5$Ri3S5Hsp!0nR$3Si3T4Hsp!s`%Ti3U5Hz!sR'Ui3V3Hsp!s3$Vi3W6Hpcei!s`%Wi3X3Hp0!s3$Xi3Y4H!s{'Yi3Z3Hpb!s3$Zi3[5Hro!sz&[i3\3Hnx!s3$\i3]6Hbits!tN%]i3^5!s6$!s5$^i3_4Hty!w0%_i3`4Hty!w8%`i3a7Hlens1!vI%ai3b7Hcode!ss&bi3c6!s7%!s6$ci3d5Hof!sE&di3e4Hof!sC%ei3f3Hwf!s3$fi3g3Hc!s3%gi3h3Hl!s3%hfHfGfFfEfDfCfBfAf@f?f>f=f<f;!1AX$!#[V+f2!{:$Ii3i4C_lfi3j4C_cfi3k4C_wfi3l5C_ofsi3m6!s/$2i3n7C_!u&$i3o8!s1&2i3p8C_!uc%i3q5C_tyCi3r!s/$Di3s6C_bitsi3t7!s0%2i3u4C_nxi3v6C_roomi3w4C_pbi3x5C_pali3y4C_p0i3z7C_!xH$i3{4C_spi3|6C_zromi3}5C_sp2i3~6C_spali406C_promi415C_reti426!s/$2n>0!s#0!~''I113i13j13k13l13m13n13o13p13q13r13s13t13u13v13w13x13y13z13{13|13}13~140141142i432C'pB214!#cI$!}T$2!#3V$I!s+$J!s+$!0wS$!0wM$M!s+$N!s+$O!s+$!|N$2Q!s+$R!s+$!03^$T!s+$U!s+$V!s+$W!s+$!01#$Y!s+$!#f,4!0uSS!s+$!#fc+!sZ%;o").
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
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M p 7176 -> mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 1384) 1444 (arr_get (t_tbl st)) ->
  (forall R' M', cregsN R' [] -> sregs st R' [] -> zget_l R' [] kS8 = tr_hb st ->
     mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (p + 1384) (p + 7160) 0 0 -> mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M' p 7176 ->
     mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M' (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97060 (zupd R' []) M' MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97000 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#-i>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g07J9S10g0000S11g000]S12O1g001;S13g001[S14g002;S15Q12O2S16!sH$2`S17g004>g0054g006SS18g006mS19g007Og0082S1:g008PS1;Q!s%1g0095S1<O1O1S1=O1S1>O1S1?O1S1@O1S1A!sA%B!t@$9Zf1!s/$:QS1CQ1BO1O3g07KhS1Df5f4O2g07MVS1Ef7f6f5O3Q18Q12g00;3S1Ff7f6g00ZAS1G!s`$YKS1Hg07[8p,2tyg07\kp,2lfO1p,8lens_ofsp,2nxg06XS!sB$!s@05codesp,4bitsO4S1Ig05[m!sO;O3S1JO6S1Kf8O2!tn'Q1Ff8f7g00XbS1L!ti$^XS1MQ1Kf9O2!s7$Pof:O1Q18g01>NS1Ng0;bjQ1Kg00]]S1O!v{5^;S1PQ!vw%QO1S1RO1!s$'S1SQ!sZ4!s%$P!s+$!w[&TO1S1UO1S1V!s^'W!s,%X!se-P!s/1PQ!s^%YO1S1Z!tB,!s_%[f;O5g01>nS1\O3g00^`S1]g00`Ag00a:g00bgp,4RCa!x^%dG!s4/ef!s4+O4S1^f9p,1p!uC1P!uO:P!uO+_O1S1`O1S1a!to1!sE%bO4g00l^S1c!t$$!vb$dQ1^f:g00hBS1e!tD;!t5%!vR$f!t#22S1gQ1[g03Y9S1h!zY$8FMS1if=O1O2O6Q11Q12O1Q17Q1Df1g00gbS1jQ16O1S1kO2S1lQ1EfAf2Q1k!yX/3Q1kg00WCS1mO3S1ng0:HYS1of!|7&0i=S1pQ1^f@f3Q1gQ!u::!s%5;!vX/qO1S1rO1S1s!vX5O2S1tg00j^S1uQ1uO7Q1]Q1^f4!t9%bO4S1vQ1cQ!vl%5!tV$[Q!v'&;d`S1wQ1KfEO2O2O6g00n@S1xQ1^g00ocS1yQ1^!z9=;!u%1PQ!zC%zO1S1{!u6%|!u+61g011CS1}f7Q1kO2f6fBO5fAO3pB1000!s+Ai202M'pB1120i212R!s2%1p,1Cg03e=S1~p,2ty!#3F<2nx!#3K%p,2cfp,2wfp,1pp,2pbp,2spp,3ret!}j7qO1S20O1S21O1S22O1S23O1S24O1S25p,2zcO>Q!tRm!sz&Q!w]$Q!wX3!{o2!s2%!w;+S26!s,%7!s8,8Q1}f@f?O2f>f=O5f<O3f0!y#$1kWS29g00]AS2:Q1uf0O2S2;g01l2S2<f0g03fjS2=O2O2Q29Q!sL$!u[$f!zN$Q2<!s4+!#5H9!s%/!#9h$2>!y51S2?O1S2@O1S2AO2O2!xg'21i!xZ$2Q1!tL%;Q!tc&hLS2B!tc3c!tc0c!tcK!s%42@!tn1!s$3S2CO1S2DO1S2E!t~,!ty:io!tv3w!tv0!s4%Q!up/!sp&!sV&!yc+O!s9%e!#;A62Q2=O!sY+!s;,:!s3'Q1SO!tk2!sN,O2S2F!sS$2lf!t01f1O!{Z$G!vh$PQ1_O1S2HO1S2I!wp,31s!u'$3Q18g03kQS2J!#>4%3mHO3!uu%!tZ,!sq%QO1S2KO1S2L!v@%18Q12!|5&!sK$!t;$MO3!u/$FQ2:Q2GQ2M!vG03!vW,Q18Q!tG,o?O3!tD3!y{$N!sV+2:!s<$<O1!#?L&!vR%!tP%2I!vq,2nx!wF,2nxg0416!t8$!x9%BO2g021=S2O!u='2pb!#8T%g042n!#?y+!sA24SO2O3O2!#B-&469S2P!#94'!|'$QO2S2RQ1uO3Q2<!t`$1p!t_,!sn$6YO2S2S!#4A$!tz,zcQ25O2p,2s!sX+g048?!t+$AO1S2TO2S2U!s_,!sR$!|IT2D!|FCV!vJ$!#<C$2P!t4%!uQ%W!uQ&O!xR$Sg049d!t{%2U!ua%!v>-;J!#6&$g00h_S2X!tN$<!t3$2S2Y!sC%!z3'!vJ$!s7$!}#%!#87:!uWGV!uWA!s$%S2ZO2O!tv$hS2[g04=MS2\g04?0S2]g07`FS2^fqfpO2S2_O1Q2\Q2]!#?S+qfpg03WZS2`O3Q1IO3!sJ;T?S2aO3Q1J!sJ<0EOS2bO3g07V6S2c!zr'!sV;5bBS2d!sV$b4!#:s%1!tx$e!sZ=caS2f!sZ$cZ!sZ0g!tf=NIS2hO3!}7'!sO=OhS2iO3Q2X!sOBQGS2jO3g00gES2kg01A7S2l!x\'!#BA$2mQ1IO2S2n!tH+2S2o!s|%!sy4RfS2pO3!|X%spQ!z'&!s%%PQ1>O1S2q!xk+2S2rO3O1O2!s$3!#=f/!#='$!xo$fofnO5fmO3fkQ2_!tN,rfqQ!xn+!s=,sfrQ!xa+!s=,tfsQ2bO3Q!xO-!sD,uftQ2dO3Q2e!s=/vfuQ2fO3Q2g!s=/wfvQ!w`1!sB,xfwQ!wS1!sB,yfxQ2jO3Q2o!s=/zfyQ!vb$2rO3Q2[!x&3{fzg00<US2s!w/124!vp%tO3S2u!xc5!s_%?SS2vO3p,3vgp!y27!sM%A2S2w!sM%t!sM>FnS2x!tU$!#I77!#K:+2g03U^S2yQ2m!#=:/O2S2z!t/=IlS2{!u^&!t+&W!u]%|!s[=KKS2}O3p,2pb!zg4!sI%LjS2~!s~1!zf/!s+$20O1S30!#4]/2S31!zp3!zj6{fzO2fyfxO5fwO3f9Q2u!tQ,|f{Q!wK/!s@,}f|Q!w>/!s@,~f}Q!w1$2z!s=-p+01@f~Q!vB$2|!s@2A!sE$Q!v&-!sE0B!sJ$Q!u~$31!z'7p+01C!sQ$g07e@S3!#UU$R\S33p+01DO1O3S34!wO4!s_/5_DS35!s_$f_S36!s_+!s\@3V;S37!s\$hMS38!s\I7j<S39!s\$k[S3:!s\I0D0S3;!s\$mJS3<!s\JBQS3=!{c&gQ2yQ1dg07o9S3>!sh'2O2!slCHMS3?O3Q2lQ2mg080hS3@!sf,!z}2!sa0UdS3AO3g082WS3Bg084=S3C!sc'!zg4!zi7!sw,O2p!yJ+O5f~O3f{Q34!tI0D!sU$Q35O3Q!x8%E!#5'/!s8$!sO$Q37O3Q!w~%F!sJ4!sO%Q39O3Q!wl%G!sJ4G!sO$Q3;O3Q!wZ%H!sJ4H!sO$Q!wM3Q!wH%I!wH'!sZ0I!s_$Q!w;,Q!w6%J!w6%!sR0J!sW$Q3AO3Q3BQ!vz%K!vz%!|=/g05GJS3Dg08ANS3!uy$LO1g085k!#RC=wfO4O3S3F!y9'g08C=S3GQ!#G=&!tA&L!#NY%P!s%u2HO1S3H!#5</!s$LS3IO1S3J!#Dl,!u$,O2Q2<!u712?O1S3K!zM&1!|$+!uh08!sW+u!wU+!s;-IO3!sb0!tD&>!tD+!s@-p,2nx!sB8!#OA/Q2QO2O2S3L!u=,!#^Q&D]S3Mp+01NO1f1O3S3N!uO&N!#Q</i241jpB1124!t3:1[!t3%O!t32Q1i!t-0P!t-&PQ!#S63!#6h1g05B>S3Q!v@$M!w=-Q!#3>0!sH%!t5%!sH%1[!#BV6!~}9K!{p$!~}%!|K%O5p!}i$3p+01AQ3FQ!zq5MO1Q!y/7M!y/1!sM$!y#+!xw6N!xw7N!xw-!xo0O!t+%!xg0P!uh%2Q!xM4!vS&S!w@'R!th&R!#V^44!sU$!x%:T!sg'S!sg&S!x%6!wR0!tG+!wt&!wo6T!wo+g0;fOQ1KQ1SQ1XQ1[p+01U!wU$O6!t`$!w%+!wX$U!w%+!s5'Q1SO!#YM&!sR%!#F&$!#7k%!sW&:!s5,Q2I!sW2u!wA&!sR,!s5'!sk/!sY/2k!sv-!sc-S3T!#6q%!sr,@!tF?<!uK1!s5'!wk&!sO->!sO-!sg/:!sg1:!sg6!sR&g0;hDS3U!sW1U!sW?7TJS3V!sW1V!tq82cg09B=Q1KO1S3WO1S3XQ!sa22k!s8&VO1Q3XO2g0;j2S3YQ3W!x4$S3Z!#Z-+9!sY&1eQ1e!uv,g08\AS3[!vJ-!wF-O2g04YQS3\!xu,!wU,O2Q!s?/T!~v%[O!#\`+g0;khS3]!t%'1uO3g05KeS3^!{-'6!u9&g0;mT!ug&_!#4C$!u&$1e!z[&W!#:x%!#Pg$3`!#__$2!}]2E!sQ'3`O3S3a!xO21eg0;oB!t6&bQ3aO2S3c!wS&cQ1X!y?/!uQ&!#8/%<15!s^&dQ3cO3S3eO!zR%e!zK&!s$%!#k'-Q10Q18g0<2dS3fg0<4US3gQ!#6$$VO2g0<6ES3hf0!#>g$OQ!v8,Cf1O1!#5S%W!#E;%!sD,>!sD%>!sD-!ub6<86!u&$Q3Cf2!vW%i!uc&i!#9]'j!s]-!xU+!sU%!}%%f2!|~+S3k!s:$!tF$X!tP$!sP%!up3i253st!#mj$5O2!s$9!t~0!xU%VO!#4A/V!#4ACVO!#4A/V!#4A>!sR,!s5'!sk/O!#4A6V!{y+!sJ$S3l!{j&!sr,@!tF?<!uK1!s5'!#4A9VO!#4A8!sg,:!sg6!sR+U!sR1U!sR?V!sR1V!tg8!#3}'!sO+!#3}'W!#3}%Q!#3mB!v`$[!uq-!vm-!#3J1@!s?;lO!#3c3Q!#3^$V!#>4&!#3Y1!tm$!#3O7X!#3O0m!#3O=!{G$mO3S3n!v]21eQ3bQ3nO2S3o!va&o!#3E=Q3dQ3oO3S3!#gR%3p!#3;AQ3fQ!#31'WO2Q!#3+DX!#3+?X!#3+-!~S%!~'/Y!~'>!}|?!#D98!#:J%2p+01Tp+01S!#D9$RO3f0!zD-!wX'O!~R-X!~RDYO!~R0Y!~R?!sR,!s5'!sk/O!~R7Y!zc+!sJ$S3q!zY&!sr,@!tF?<!sR-<!s5,!~R:!sO&!~R4!sg,:!sg6!~R1!sR,U!sR?V!sR1V!tg8!~R+!sO+!~R+Z!~RKY!~R/!vm2!~R7!s?7qO!~R;Y!~R:Z!~R<[!~R1r!~R>[O1Q3rO3S3sO!~R8sO2S3!#o\$Q3t!~RCtO3S3uO!yL%u!~ROZ!~RH[!~R@[!~RA\!~R[2!}N9Z!}N1Z!}N?Z!}N1Z!sk1O!}N7Z!y_+!sJ$S3v!yU&Z!}N1Z!}N?Z!}N1Z!}N<Z!}N:Z!}N1Z!}N?Z!}N1Z!}N?Z!}N1Z!}N<Z!}N4[!}NKZ!}N/!vm2!}N7!s?7vO!}N;Z!}N:[!}N<\!}N1w!}N>!zj$wO3S3xO!}N8xO2S3y!va&y!}NCyO3S3zO!yL%z!}NO[!}NH\!}N@\!}NA]!}NX!#<x8Zp+01Y!#<x$Xp+01W!#<x$V!#<x-!}|0\!}|1\!}|?]!}|1]!sk+]!}|<]!z5+!sJ$S3{!z'&]!}|1]!}|?]!}|1]!}|<]!}|:]!}|1]!}|?]!}|1]!}|?]!}|1]!}|<]!}|4^!}|K]!}|/!vm2!}|7!s?7{O!}|;]!}|:^!}|<_!}|1|!}|>_O1Q3|O3S3}O!}|8}O2S3~!va&~!}|C~O3S40O!yL$40!}|O^!}|H_!}|@_!}|A`!}|Y2!|s4^!|s1^!|s+^!|s<^!y++!sJ$S4!xz'^!|s1^!|s?^!|s1^!|s<^!|s:^!|s1^!|s?^!|s1^!|s?^!|s1^!|s<^!|s4_!|sK^!|s/!vm2!|s7!s?64!s8%!|s7^!|s:_!|s<`!|s042!|s>`O1Q42O3S43O!|s743O2S44!v8%44!|sB44O3S45O!|s%5!|sO_!|sH`!|s@`!|sAa!|sV!#;o8^p+01]!#;o$\p+01[!#;o$Z!#Qi18!td'!}I-`!}I+`!}I<a!yZ+a!x1%6!yP&a!}I1a!}I?a!}I1a!}I<a!}I:a!}I1a!}I?a!}I1a!}I?a!}I1a!}I<a!}I4b!}IKa!}I/!vm2!}I7!s?646O!}I;a!}I:b!}I<c!}I17!}I>cO1Q47O3S48O!}I88O2S49!v8%49!}IC9O3S4:O!}I%:!}IOb!}IHc!}I@c!}IAd!}IW2!|>4b!xO+b!v~%;!xE&b!|>1b!|>?b!|>1b!|><b!|>:b!|>1b!|>?b!|>1b!|>?b!|>1b!|><b!|>4c!|>Kb!|>/!vm2!|>7!s?64;O!|>;b!|>:c!|><d!|>1<!|>>dO1Q4<O3S4=O!|>8=O2S4>!v8%4>!|>C>O3S4?O!|>%?!|>Oc!|>Hd!|>@d!|>Ae!|>T!#:_8bp+01a!#:_$`p+01_!#:_$^!#:_,!|l+d!x}+d!th$!xp%d!|i1d!|i?e!|i1e!|i<e!|i:e!|i1e!|i?e!|i1e!|i?e!|i1e!|i<e!|i4f!|iKe!|i/e!vj+e!|i;!s?6!wQ+!se4!}#:e!}#:f!}#<g!}#1@!}#>gO1Q4@O3S4AO!}#8AO2S4B!vN%4B!}#CBO3S4CO!}#%C!}#Of!}#Hg!}#@g!}#Ah!}#U!{e5f!{e1f!{e<f!{e:f!{e1f!{e?f!{e1f!{e?f!{e1f!{e<f!{e4g!{eKf!{e/f!z~+f!{e;f!{e>!se4!{e:f!{e:g!{e<h!{e1D!{e>hO1Q4DO3S4EO!{e8EO2S4F!vN%4F!{eCFO3S4GO!{e%G!{eOg!{eHh!{e@h!{eAi!{eR!#9d8fp+01e!#9d$dp+01c!#9d$b!#ME1<!t`'!|;-h!|;<i!|;:i!|;1i!|;?i!|;1i!|;?i!|;1i!|;<i!|;4j!|;Ki!|;/i!{T+i!|;;i!|;>!se4!|;:i!|;:j!|;<k!|;1H!|;>kO1Q4HO3S4IO!|;8IO2S4J!vN%4J!|;CJO3S4KO!|;%K!|;Oj!|;Hk!|;@k!|;Al!|;S!{72j!{7:j!{71j!{7?j!{71j!{7?j!{71j!{7<j!{74k!{7Kj!{7/j!zP+j!{7;j!{7>!se4!{7:j!{7:k!{7<l!{71L!{7>lO1Q4LO3S4M!{79MO2S4!$NM%4N!{7CNO3S4O!{7&O!{7Ok!{7Hl!{7@l!{7Am!{7P!#8J8jp+01i!#8J$hp+01g!#8J$f!#8J$!{e-l!{e:m!{e1m!{e?m!{e1m!{e?m!{e1m!{e<m!{e4n!{eKm!{e/m!z~+m!{e;m!{e>!se4!{e:m!{e:n!{e<o!{e1P!{e>oO1Q4PO3S4Q!{e9QO2S4!$Qj%4R!{eCRO3S4S!{e&S!{eOn!{eHo!{e@o!{e@20!{eQ!zx5n!zx1n!zx?n!zx1n!zx?n!zx1n!zx<n!zx4o!zxKn!zx/n!z9+n!zx;n!zx>!se4!zx:n!zx:o!zx;!wi$!zx-T!zx=!sQ$4TO3S4U!zx9UO2S4V!zx&V!zxCVO3S4W!zx&W!zxOo!zxG20!zx?!sD'!zx;1!zxN!#7]8np+01m!#7]$lp+01k!#7]$j!#I%1:!t\'!{N,!w0$!{N;21!{N0!tx$!{N;!sR-V!sR6!{N,!sO,!{N'22!{NJ!vI%!{N&!s3%8!sx+!{N6!s?7!{N'!se5!{N9!sN$!{N6!u'%!{N83!{N1X!{N>3O1Q4XO3S4Y!{N9YO2S4Z!{N&Z!{NCZO3S4[!{N&[!{NN22!{NH3!{N@3!{NA4!{NO!zJ52!zJ12!zJ?2!zJ12!zJ<2!zJ43!zJK2!zJ/2!yc+2!zJ;2!zJ>!se4!zJ:2!zJ:3!zJ<4!zJ1\!zJ>4O1Q4\O3S4]!zJ9]O2S4^!zJ&^!zJC^O3S4_!zJ&_!zJO3!zJH4!zJ@4!zJA5!zJL!#6p722p!~x$!s,$0!#8v$5!#;[$!#6p0U!tZ'!zx-4!zx?5!zx15!zx<5!zx46!zxK5!zx/5!z9+5!zx;5!zx>!se4!zx:5!zx:6!zx<7!zx1!$fV=!sQ$4`O3S4a!zx9aO2S4b!zx&b!zxCbO3S4!%Bp%4c!zxO6!zxH7!zx@7!zxA8!zxM!yt56!yt16!yt<6!yt47!ytK6!yt/6!y5+6!yt;6!yt>!se4!yt:6!yt:7!yt<8!yt1d!yt>8O1Q4dO3S4e!yt9eO2S4f!yt&f!ytCfO3S4g!yt&g!ytO7!ytH8!yt@8!ytA9!ytJ!#5l8!~p&2p+024p+023O5p+022!#5l1V!tX'!zJ-8!zJ<9!zJ4:!zJK9!zJ/9!yc+9!zJ;9!zJ>!se4!zJ:9!zJ::!zJ<;!zJ1h!zJ>;O1Q4hO3S4i!zJ9iO2S4j!zJ&j!zJCjO3S4k!zJ&k!zJO:!zJH;!zJ@;!zJA<!zJK!yF2:!yF4;!yFK:!yF/:!x_+:!yF;:!yF>!se4!yF::!yF:;!yF<<!yF1l!yF><O1Q4lO3S4m!yF9mO2S4n!yF&n!yFCnO3S4o!yF&o!yFO;!yFH<!yF@<!yFA=!yFH!#4h8:p!}p$2p+02!wz$7!#4h$6!#d#&!yt+<!yt4=!ytK=!yt/=!y5+=!yt;=!yt>!se4!yt:=!yt:>!yt<?!yt1p!yt>?O1Q4pO3S4q!yt9qO2S4r!yt&r!ytCrO3S4!%dd%4s!ytO>!ytH?!yt@?!ytA@!ytI!xg8>!xg/>!x$+>!xg;>!xg>!se4!xg:>!xg:?!xg<@!xg1t!xg>@O1Q4tO3S4u!xg9uO2S4v!xg&v!xgCvO3S4w!xg&w!xgO?!xgH@!xg@@!xgAA!xgF!#3[8!~S&2p+02!xi$;!#3[$:!#3[$!y=4@!y=/@!xV+@!y=;@!y=>!se4!y=:A!y=:B!y=<C!y=1x!y=>CO1Q4xO3S4y!y=9yO2S4z!y=&z!y=CzO3S4{!y=&{!y=OB!y=HC!y=@C!y=AD!y=G!wC2B!wC:C!wC<D!wC1!$e$=!sQ$4|O3S4!$e$84}O2S4!$e$%4!$e$B4~O3S5!$e$%5!$e$N2C!wCHD!wC@D!wCAE!wCD!}X9Bp!{i$!}X$!|a$?!}X%>!%|a$!wq-D!wq:E!wq<F!wq051!wq>FO1Q51O3S52!wq852O2S53!wq%53!wqB53O3S54!wq&4!wqOF!wqHG!wq@G!wqAH!wqDg01@YS55!t$$Yp,2ty!vZ%1!uH$!%jO'!#B]%GO!#Bo2HO1!%ju,2f1!t4'i261zpB0126f9g07WgS5!%xb&g0<9f!sZ'6!t77F!t74G!t71Q!ss+!t?'g05XDS57!uA$!#7e2!u/%12!#8X5!vC$!#8X&!s3$8!s0&O!xy$8f0!#8F9!sS2S59O2S5:!#8L%!ur&6!%\e-!tV%S5;g0<;RS5<!s=-!v$$!tl4G!tl/G!t?+!sn$O2Q5;!tj:!sQ4!#:2&!v?%5:!v'9I!t=/I!sj+!%_B%!uA0!s:&!v<$!uf-0!sK&!v'%=Q5<Q59!uS158!so0!w0&Q5=!sp&g0<<!u;$Iflf@f2O4!}^1H!|P&IO2S5!$V}%5>Q1OQ2>O1S5?!}h/uQ1M!sV/@!sV&@!#XP%!~c3!t''JO2S5A!sS&AQ!s{<!sN$!$NQ%5B!#YM&!#5X7J!tS&!uk$!wa%5p!{S$!#ZQ/!tQ+LO2S5C!t%&C!tQ=MO2S5D!sN&D!tQ&g01>4S5E!xV$!y+'N!x@+N!zG%FO!&#Y&1o!sG'5FO3p-0!s;$!s%&g01TkS5Gg014KS5Hg03_gS5Ig03`SS5J!sI$3a<S5K!sT%_oS5LQ!s%'g01`NS5MO1O1S5NO1S5OO1S5PO2S5QQ!sf$Q!sa$Q5OO2S5R!s:1NO2S5S!s4'!ue$TO3O3S5UO3g03boS5VO2S5WQ5GQ5HQ5IQ!tc+eS5X!s1%bNS5Y!v-$X!#8y'ZQ5QO3S5[!t@1LQ!t|$2S5\Q5TO3S5]O3Q5VO2Q1jQ5HO1O3O3Q13!s2$g03c[S5^!sa$!s+3g0157S5_Q12f2O2S5`f4g01C[S5aQ12O1O4f4Q!s2+S5bf4!sl1!sa$4O2S5c!sP/!s\1dO4f1!tL5!sd&3O2S5e!sd=f!s51gO4g015US5h!s:$g0163S5ig016WS5j!s;'7BS5kg017aS5lQ5lg018AS5mg018aS5nQ!sQ&Q5kQ!sG$Q!sB$9ES5o!v9%;:S5pQ12Q1<O2S5qg03d9S5rg01`mS5s!u9$!sG%?O2S5t!s4&2qO2S5uO3S5v!t{$;]S5wO7Q1CQ5lO1Q5i!tK:jLS5x!sB7Q!t~9Q!ty$Q5vg01:SS5y!t^'RO2S5zO4Q!tF$!scAzQ5yg01:0S5{!u5$IO2S5|!sc&!u,DQ!u$9g020YS5}!sB7f6O6S5~!tfBuQ5yQ5t!tV6!vAW!uQ$1uO2S60!t#$q!t#&S61!saBq!sV$!v/'S62O7S63O8O8O8g01<`!sc,mO2S64g01=Bf0f2Q5EQ1NQ1\!#4y%Ng01?Nf0f2O2Q1\O3dg01@:!ti%f1O3O4S65i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#;9$;i2<4__x3!s4$<i2=4__x4!s4$=i2>4__p!s^%>!#6T1!#6x$f0Q2kf1!~z$66O!%ja&2kf!}m%67f!#E6$f!#E5$S6!$tl$f6!s:$f3!#8d/!sY%9Q2:f3!#Ed%S6:!#D#1!#D,&:!s+$;!s+$<!s+$=!s+$>!$Do+8p+02!%jr$!#=D$P!#99'!s0$6!s0'!#96$PO1f1f[f_O8i2?7__arith!vb$?!#:X,!sR$!%l+&!s5,!u#&Q55!%`;$=jS6;!#?s%PO1!#>t&!tb,S6<O!&BW-:f0!sU&Q!#?;$!#?{$g0<>GS6=!sd0!#7o&!#7k&!#5V&Q!#5J%!zoA60g01k0S6>!{]&2mO2!z|+?Q64Q65!ys%!yg%!y^%Q2<Q1u!sS$S6@f0!v8%S6A!y1'!tb3_Q12f!u`$B!tg,!#3&NQ61Q!#3$93O6S6C!~S-61O8!u0;!{`%!{-%S6D!t~&!w>$f!x6'u!tx%E!yy4>S6F!#fZ%8!wd&!yQ&!wn$!s<,f`O3!v2'GO4!vM&6<O2g05WiS6H!yY&!y-+Q!y-2!sw$S6!|7$J!tf%6J!y'/g0<>o!sc-6IQ6DQ!tn%!$^Z%2RO!#uw$!s5,fY!tg'!wm7!wcF!ycAQ6>!#6+-K!wY,K!wYC!wM$<!&Po%!s0&1!#OR,1!{|$!vA/RO!#Nh'!w0%LO4g0<?P!v41!s3-LQ!|K/!wz%6@!#3&/!s{$!{E'!t;-S!}?'!#Rk,!s^%!{k%Mg0<@<S6Ng0<@XS6O!sa,!%vg%pB0000i2@2Ha!ui$@Q6MQ6N!sm'l!sX0!t;012@g0<A<S6!&G7,!s^%!&I%-u!&GO$6Q!s4'W!u#2!ut%!#Gm'T!#5Z'!t?&!v',!sJ+!%q='2!%v%'!v:-!sM+!%dz'!&I6$!vI4!u`%!v4%!s[+W!s[+!&:}$6R!vF,!v@<6R!v93Q6!&Lw$!v3/1pO2Q!v#,R!v#8!#8X$W!xu2!s;$X!xu5!s>$Y!xu6!uR/!sL%Z!x`/!xZ=!sR'!uG5!tm$1I!tf/!s4$!t_&n!tP>1I!tIAn!t:1p-0!s%%!#=h0!s%=!#K`25:WS6S!s@$!#K@1LQ5PO1S6TO1S6UO2Q5[O3S6V!sO&!s[&!sU/!s%76U!&12/6W!s1&2S6X!sd&6WO2S6YO3Q6YO3S6ZO3!t2/g05;@S6[Q!#:}%S6\!tK&6VQ!#N@$!ta1!u>-6TO2!#Mq$6]Q!t#3Q!so,]!so7!tA%1!&4qx!s%/3I!vB/!s$Z2S6^!vO'<Am!s-%BV!v&$Y!u?'!#zi$1<!s9'uO2O4O2Q6X!ut5!st&Q5T!vX$O3!s?6!vT%!s$/!#QT1!#?%+!#QM8!s+'!#A'$f=!#?Q%:O2O4f=!#P6,!s2/!sn>!sd$=O2!sV07!sn:=!tL24!sl08!sl1!s$%f1!u:D6!sf&;!u:7!sP03!ut:<!w\$4!sX6!s635!u$09!u$7O4!#>SC!s=96?!#OuC!#?4A!#Q[+PQ2!~\$_O2S6`!#?G'a!t0,!#@#E!sq%!&U<%2S6b!sn+cO8O8!t|C6c!#R=X!u]N!&NG$?!}F'd!#TD'!#Fx8?O6!#SzE!tL@dQ5rQ!#WF/{O2S6eQ6`O3S6f!tP'!upY!#I'<@!u1H!vnWf!yM01;!&Cs$6gO1!#LH'!tc;A!tc^6a!tfB`Q5yQ6e!#XzL!#Vg?!#\+$2O2Q5rQ!{x+!szf1;Q1zO1!t#&e!xna!{`G!#\iK!#QZ+Z!x8+!uicu!{e$z!v]fg01<=S6h!s}$!#\0$O!~/'!s%+!&Ye-!s%%@O1S6i!#=%8S6jO!ss'2TO2O3!{A-`O2S6k!xfg!u&%6k!t8'5!t812H!|F,!#7va!#7'+r!sz6!wo@qQ5yg04I5!sq$bQ5qO3!xr'8!s$=!#U]E;!#^/$!#^#&A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__x8!s4$Di2E4__x!s~%Ei2F5__x1!#HO$Fi2G!s5$!#^}$Gi2H!s5$!#Zt$Hi2I!s5$!#__$I!s+$>i2J4__p!sI%Ji2K4__p!sH%K!#I%S!#Jb&f;!#S`'3!#R%2!s<$2O2S6l!#_k+>O2f?!#pi&f?Q2kf;f=!y5$!sJ+4O2S6mfB!#`K'2kf=f?O2f@O2fD!#`b-@O2Q2:f@f>!#sc$!s|$@fA!&J$&f?f@O3S6n!sY,?!u$$f?!~R%2Q6n!s?$eQ6j!{y$f>!#OZ%ef?!zx$!t3%<!sb+:f>Q2yf?!tB%!uj/!s+n!#ba<A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$>!s+$J!s+$K!#\_%@p+02!%uV&!#[%+\!#[%&2!#b_&!sJ+!s5,!sc,!#Su$\O1!&[2$2[p+02ZQ2qO!&]r%!sB51_O3S6o!',Q&Y!',_%2zc!#S|$!#W^,!%wT$!tg+f:f;f<f=fcfgfkp!&^A&Gp!%xY&[p+01_p!%P2&bON!#Zi$i2L7__sat16!s7$Li2M!s7&!}|%Mi2N!s7&!~/%Ni2O!s7&9!s7$Oi2P!s7%2!#b|$Pi2Q!s7&1!s7$Qi2R!s7&!#\0$Ri2S!s7&!#^b$Si2T!s7&4!s7$Ti2U!s7&!#3Z$UO5O4i2V1H!s5$V!$#[+!#h-/O2g0<C7!sA7Q6GO3!&R/%:Q1ug0:JcS6p!s`+Q2:Q!s5+!sh,!#j0$qeQ6qg0:Q\S6r!x_&QO1!#cP$!sx%!$&0&!wm$!sH+O2S6!$Fu%6s!&W2%Q6r!y@&RO1!#3e2!#UM%W!#NXBb!#wC/!sC+f!#x[2!#MH+c!#wk0!#K7G!#H6bsO2S6!#s5&S6uQ5~!#:|btQ5rQ5v!#Af}5v!#t;/Q62!#ij-3!#;7X!#9e$S6v!x_329Q69f4!#7N'4Q67!#r4-3!#8H$wf2!#6e$!#x[%6xO2Q!#q`TS6y!#qc%!z`$S!#4r0S!|@+S!#k8'S!#5-'SO1f3f4f^O!ub%?!{c:!{B+O2S6!&0=%6z!{c-2k!sx,!tH,O2S6{!{u:!#^D%Q5QQ!$&8+!sB,U!$&I;!{s82Q!$%5&gO4S6|!{m}!#RY,}!{bfb!#PS,uQ5zO3S6~!t0'70!#J[w~!#}0071!{v1!#3%]!u>%qQ6bO3S7!#ud'73!sdA72!#~:/!#En&!}GY!}D7E!}D-2Q6w!}D/4f5O2!}A$6x!#BQ,Q6!$RA%6!$RA&!}OS!}L/T!}L'!#mK'!#m_,!sI,!|R%TO1f4f5f_!}LB6{O2S7!$Di%74!}E'!$=6$!#:T%e!tO/k!t/,!s=,O2S75O2S76!#|7$!$7s$!~V/UO1O2f0O!#Gk$6g0<C`!v{'lQ2mO1S77Q77!t+-76Q!$9/$1!vU&Q77O!w[+!#{%2!~%%`f!#|p'O4S78!#|uH5qQ5r!#NG&bQ72!#LK'!yUG!t`'!$&e%1ef1Q2kf0f!v5$9O2O3!xS/f0!vV&U!ws+!v;$!wm&8Q2y!#>m/!&kZ$!s8%75O2O2S7:g0<D=!sJ0Q75!#yx+:!t1-!#7o,UO1f5!#yx&!#6RBSQ!$9d5!#zJ+!#5uC!#4#[71!#5j073!~#m!wk%1!#<;-6wf1O2f!&-T%1uQ67!}^4!}XD!x6+!}X/!&nf'!s0$!xc6f6f`O!uD%?O5O6!|F6!xl%7:O3!$CE%Tp+02SO2!'X8'!$MM$!#JR$U!sH$Q2!wp$!zQ,!'#,&2!#qt$!}:&fzg01HgS7;!t%&!sd%O2Q2!zx$<g01JGS7=!t$2!tv+7<!t$,!'An$3!t\0V!s_$Q1r!t\1!uU/XO1!|-%!t_$|Q!tZ+!sb%O!#WR$S7>Q!tU%!sy-!tU,>!sy0W!sy%!tX0W!sb$Q1Q!tX11!''E2!#yW&!t`+~!t`,!sj%O2Q1QO2S7?!t`&!t%-!t`,?!t%6X!t%'!th0X!sj$Q1U!wx2<p!#z;%!tX&p+01A!t[,!s]%O2Q1UO2S7@!t[&!st-!t[,@!st&Y!wg4Y!sZ$Q3H!tK2:p+02[!tK1C!tK,!s]%O2Q3HO2S7A!tK&!st-!tK,A!st&Z!tK4Z!sZ$!#RZ$!tK/!#R%'!tK-E!tK,!s]%O!$BZ%7B!tK&!st-!tK,B!st&[!tK-6o!t<0!}U$]!t<1G!t<,!#T3$O2Q1_O2S7C!t<&!#TJ,!t<,C!#Tq+!ua2\!sZ$Q1@!ua23p+02^!tK1I!tK,!s]%O2Q1@O2S7D!tK&!st-!tK,D!st&]!tK4]!sZ$Q1?!tK2!tD+S7Ep+01K!tG,!sY%O!$Fl%7F!tG&!sp-!tG,F!'<v$!t@/^!sS$Q2!ym1!'=e%!tB'Gp+01M!tB,!s[%O!#cw$S7H!tB&!sr-!tB,H!'>Y&!tD/_!sU$Q1`!#3t1|!tB,Ip+01O!tB,!sY%O!#fM%7J!tB&!sp-!tB,J!'@:$!t@/`!sS$Q20!t@2z!t@,Kp+01Q!t@,!sY%O2Q20O2S7L!t@&!sp-!t@,L!'An$!t@/a!sS$Q1T!vx2!'BX$!tC'!''n$!tC,!s\%O2Q1TO2S7N!tC&!ss-!tC,N!'CM'!tF/b!sV$Q1=!tF4g!tF-Op+01U!tF,!s\%O2Q1=O2S7P!tF&!ss-!tF,P!'E/'!tF/c!sV$Q1!'j\%!w,1t!tH,Qp+01W!tH,!s^%O2!s`+2S7R!tM&!sz3!tR,R!sz$!tO0d!sX$Q1Z!tJ2r!tJ,Sp+01Y!tJ,!sY%O2Q1ZO2S7T!tE&!sp-!t@,T!'MH$!t@/e!sS$Q1f!t@2o!t@,Up+01[!t@,!sY%O2Q1fO2S7V!t@&!sp-!t@,V!'Ny$!t@/f!sS$Q1V!t@2!'Oe&!tE'Wp+01]!tE,!s^%O2Q1VO2S7X!tE&!su-!tE,X!'P\,!tJ/g!sX$Q2K!#=/1O!tJ2Yp+01_!tJ,!s^%O2Q2KO2S7Z!tJ&!su-!tJ,Z!su,!tJ0h!sX$Q1>!un2g!tE,[p+01a!tE,!sY%O2Q1>O2S7\!tE&!sp-!tE,\!'Sz$!t@/i!sS$!z9$`O1S7]!tH2e!tH,^p+01c!tH,!sa%O2Q7]O2S7_!tH&!sx&7]!tH/_!'U[$!tH/j!sS$Q1Y!t@2!'VI+!tG'`p+01e!tG,!s`%O2Q1YO2S7a!tG&!sw-!tG,a!'WB/!tN/k!sZ$Q1!#>'11J!tG,bp+01g!tG,!sY%O2Q1qO2S7c!tG&!sp-!tG,c!'Xz$!t@/l!sS$Q1R!t@2I!t@,dp+01i!t@,!sY%O!$YK%7e!t@&!sp-!t@,e!'ZS$!t@/m!sS$Q1;Q1rO1S7!}x2!$dW'o!#E6+p!}X$!tO+!sh%O2Q7!~#$g!tO&!t#&7!~#0g!sw,n!#E+3n!s]$Q1s!tQ2!$fR%30O2S7h!tT/f!tT,!sc%O!#e~%7i!tT&!sz-!tT,i!$gN+!uM$g09MHS7j!$h@$fJQ1k!u8,p+02kg01MPS7kQ1:!#|m$7l!$<R,;!#}D6;!s8I!s%$!#}c$S7m!#}j8!s$;S7ng01N3S7og01NOS7pQ7lQ7nO!'dW$9NkQ!u&&TO1S7qQ1O!$5&$7rQ7oQ7pQ7qQ7r!sU$S7sQ7kQ!sK%1qO1S7t!sK-t!sK$!sH&2Q!s@,2Q!se&ug0<D`g0<FOg0<H>p!{Y$!xO%36!x/%1!xG$!$lO,1eQ28Q1dO2S7vQ1}fKQ5GQ16g01UKS7wQ1!sf%0g069mS7xQ7lQ2kf0Q7;fK!#Gu%yO2O2O4Q1kO3!$m9$!x|&5!x0$!yH'!tZ'8!tZ:!tO0Q!tJ-Q!tE'!u>&1O1f0!tBIg04WiS7z!t4$!+$N,!'{P,7{fJ!t360!#i6&30!#>I$|O2S7}!#T@$!u5%!zd3!uW&7|!|M/!u25!s}&1!#PD0g06:TS7~!sh$}Q7|g06;0Q7|!#~v2!#Yi2!$n/'X!s+$ZQ5SO3!$Eq'!$B7?`!#rK+!$?D2!s<3eO4S80f3!#rS-S81!#rV\!$7485O6S82!#qmD!#f3/!#rce72!#rca~!#k5D!#iq,!#ika!$1k%XQ2CO1S83O2Q5y!u:-!#ijB!$6T'1O!si&4O2S85!#i}`>!s+$J!zn329f3!#iX$!{y%3Q!$gQ%!$g+$3f!$zh+:Q83!#iu%<Q6wQ84!#iuO!$&a%f!$g$/!|v%!s8&!}s%!s8%!s2+!sN,!#3f,QfRp+01A!#j$+O4!~Z,fQO6Q!#:O$7{fJ!#4a5!sQ+!#4R%S86!#3427kQ!#:e>!#:z:!s2-6_!#:=>!s$/S87!#9%&lQ87!#:?%4R0!#9j,sO1S88!#9P+88!#9P$89!#9m&L!#9m,L!#:/%sg0<Img0<K\g0<MK!#9m-!#I5%Q!#9k47{Q1dO2!#8?71a!#63%3\f0Q2P!wp-2NO!%3h$4!w9<1!w9-:!#:-@!#8e2!#8k'6O1S8;O1S8<!v_,=fJ!ti/!uS+!to+0!to-S8>g0:JFS8?!#k^-!#9B%8@O1S8AQ!y&6~Q12Q8>Q8Ag0<O:!#9e-!$f:V63!$#T/!~0AS8B!}g%!$nO'!$o;%29Q6EQ2:f1!#t@2!s\$Cf!wC-fQ!#nT'2O4!|3&!v[$!xU58AO4Q86O3S8D!|+U!#C_1!sG'!#CLFS8E!{u-E!{u&8VH!{u-<O1!{U,!$XV'!{w$F!sM-QO1S8G!|D-G!|#&ug0<Pcg0<RRg0<TA!|#/3<p!#Bn;8=!#Bn$8H!|+9!$R&$!zF'[Q2Pf0Q2EO2Q2PQ7y!|2>1aQ!zM21!zM%IO1S8JO4Q8:O3S8K!#CM_!u-M!u}&!~7$!u6%f0!u5/!tWC!#C]4!}f/LfJ!tC>0!tC,!uA-!}u,M!$7#$!s<$!z[6!}]%M!$8J'!#D]2g0<V0!sA7!}}Y!$Sq=!#zAA!$MW+A!$MW7!t#_!#>o/!$rHE!'nE,A!#3^-<f1!#>%21!${V+31O1fx!#3[&!$G/5!$1N5!#G@']!$b=W`!#Ff-!s2<1Q!#F~]6uQ82!$9vh!$-z$t!$M5-!#FDY61!$2wH!#IIO7O6S8N!yfB!#II<!{`fN!{`-!$P3Y!#FZ&B!$NK9!$L''2O2S8Of3!#Fm,2kf2f1!$MX&8Of6!{a$f8Q!%/5%Q6mQ2<f4!#4,%!#Fn7!#FtC!s+$!$JW%!#:]&!#FM'!#G#$!#Ff5O!$Jc+!#7-$IO2S8!#BQ-!#Qm5!#GC'p+01EO:!#>,%4O!'rY&!#69,MO3eg04ZZQ1^Q8L!#>E5!#7I%!sZ+O4Q8DO3S8Q!#>QE;!#>Q<!#>Z1!s%+s!#>W>!s$1S8R!#>e,R!#>e%1O2S8SQ8F!s%$9g0<W\g0<YKg0<[:!#=}$!#E15PQ!#E%$T!t+,U!#:A,1e!vU/AO2Q2k!s8/@O2S8VQ!v451!$4I7!$44J72!$44+5qg0<\i!x0$bO!$4>\Q79Q1ef0Q8?f1!$'2&!$4:/8I!uQ&!sE$!yV%g01Kl!y<$U!y<=8VO4Q8QO3S8W!y5L!xx/!yA'23!xe?X!xe-X!#CV$8S!#C{,ZO1S8Y!#C{,Y!#`,-1O!+;Y$8Z!sH-Z!sH+1:!sE&[Q1u!sH&!s2$!yv&<]Lg0<_;g0<`jp!#Me-!$-/+!#Jg&\Q!#Do5U!#Mr=z!w`%!$wk$!w+;!z8+1O1Q8!~q$]!sT=!x8,!#C9%3S8^!#DqF!u46!#CR-!|7+!u@:f0O4Q!t8Bg0<bYg03PRS8_!v_&!$?4&!#Bm$!#NU-`O2S8aO1S8b!tk$i!}4+\!s0$Q1}!zY6zQ8\O4Q8WO3S8cO2S8d!#aR;8a!|4,!x=/!{n$S8eQ2yQ8If0!$2l,Kg01b;S8fQ8bO1S8gg0<dLQ8a!%;~9!#D|[!#\aE!#Lu'S8h!$HZ08iQ!%<>W!%<;,!#:V'f0!%7J$Q!%<=6!#;$$!x821!x8+!vg$O2S8jQ3KO2Q8jfMO!$?c%O2S8kO6g01aPg03P8S8l!%RN&Q8b!#;R%!tR%g03]YS8mQ1uQ8aO2S8nO2g01b[g01f0S8!v4$8lQ8fQ2:g03^6!sq+!#<m&!$Dw%!vR,pQ8bQ8ng01eK!se$!$2u$2Q8_Q12f0i2W1x!v6$WQ8f!s?$m!%:|%!s<%g03^XQ8aQ8a!t+&8aO2O<O<g03_E!t{'Q2!+16$<!s7+!z0%8nQ8aO3!#_T+a!~g$!sD,1uO!%Gz$!uo&jO2Q12!#HBCg0<dj!s=$!#hX1R!#hX%!%0:0T!#hq0!sA/SQ5\!s:+!s4&!#I9K!#i:2!s6=`!%&w2!sQ<80!$]5Gg0205!|{l!$pE-3HO2S8q!#fYG!$Jq$8!#h4,!tLW8qQ5yQ60!tA'82!%TU\!t8BhQ5y!t~,!#KC_!t6E!vn%6g!$t5+8N!t>-8i!#J8x!}A$6l!#ro&f2!}7,f!%5d$!%Q~0!#5Z%3O2S8r!$J@$9Q8rf7O2Q8r!#J5^!#[@-3!#4@$!$g-$!#6P53!#6P'3!#6P&t!sR%!u>%!%tU%8tQ8sf1f2fOfQO!$kM$?i2X2z!#6r$Xi2Y2H!s2%YO4!#;L/2:f0Q8eO!%Q`+eSQ2mQ8`!#=6,!%P,+!#Fb@!#RFP}!#Qc:4!%+<0!#G`B!#r1-!yOM!$P/,!$[&$!$d}$Q66!%L+2!xD->f0Q!#NW0!#;@&fQO!$ni$?O5Q8gQ8kO6!#De$6HQ2^Q8dQ1kO2S8uQ!%~W'1F!s=%!+aA+S8v!sE7!+aI&S8w!sE7!+aQ1S8x!sL7!+aY&S8y!sE7!+aa&S8z!sE7!+ai/S8{!sJ7!+aq/S8|!sJ7!+ay&S8}!sB4!+a~&S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2Q6H!sj4sO3Q2tO3S97!tM7!+]^,S98!sH7!+]f,S99!sH7!+]n&S9:!sE7!+]s&S9;!sE7!+]u+S9<!sD4!+]t&S9=O2S9>O2S9?O2S9@O2S9A!%]2&Q1FfJQ8cQ1!$@Z&S9BQ7Q!#Kj&t!s2$!%q2$tO2Q7;fJ!sR+2S9Cf;!$2$'19!s+$2g03L=S9D!s}/2f0Q9Ci2Z1en10112W00021012Z0!$Bf$e!sl&9B!s5&7;!uB$!t:,EQ7=!t{2!tJ4Q9DQ1k!tE1E!t@41!t1&97eQ6HQ98Q9A!v-3=O3S9FQ7O!s?%!x[%!s5$E!s5+!v/+!w&$Gf<!t^8!st%!tY$G!us5!y\'!uv+F!s8,!uy&!t+$H!ut,=!uo>!t7&H!uj5!s},98!um%9Q9@!um3TO3S9IQ7M!um,tp!s5$!um't!um,TO2S9Jf=!um<T!t\%J!um9t!um/I!s8,!um&!t+$K!um,T!um>!t7&K!um9!s}%99!um%:Q9?!um220O3S9LQ7K!{_'z!s2$!{_%z!ug'20O2S9Mf>!ug;20!tV%M!{K7z!ud-!$NW$!ua'!s~%N!ua+!$O'/!ua2!t1'N!{<7!sz$9:!u^%;Q9>!xM3`O3S9OQ7I!u^'|!s2$!u^%|!xG+`O2S9Pf?!xG<`!tS%P!u^7|!u^-O!s5&!xA&!s~$Q!xA,`!xA>!t1&Q!u^7!sz$9;!u^%<Q9=!x>3HO3S9RQ7G!{,'2pb!s4$E!s4'!xB+HO2S9Sf@!xB<H!tW%S!{'72pb!ud-R!s7+!xF&!t&$T!xF,H!xF>!t5&T!{%7!s|&9<e!x?3?O3S9UQ7E!s?&31!s2$!x?$31!x?+?O2S9VfA!x?<?!tL%V!x?631!uY-U!s5&!x?&!s~$W!x?,?!x?>!t1&W!x?6!sz%9=e!%Q%+O4Q8u!xO$8vQ96!un3RO3S9XQ7d!s?'I!s2$!#TR$I!un+RO2S9Yf2!un<R!tc%Y!un61I!un-X!s5&!un&!s~$Z!un,R!un>!t1&Z!un6!sz%8v!s&%6HQ8wQ95!ub3qO3S9[Q7b!s?'J!s2$!ub%J!ub+qO2S9\f3!ub<q!tW%\!ub7J!ub-[!s5&!ub&!s~$]!ub,q!ub>!t1&]!ub7!sz$8w!s&%6HQ8xQ94!ub3YO3S9^Q7`!#4O&!&;V'7`!#4V&!&;C,!up%YO2S9_f4!up<Y!te%_!#4]6!#Fn+!uw+^!s<1!u~&!t4$`!u~,Y!u~>!t?&`!#4k6!t%/8x!s&%6HQ8yQ93!v,27]O3S9aQ7^!v,'e!s2$!u~%e!uw'7]O2S9bf5!uw;7]!t^%b!uw7e!up-a!s5&!ui%!s~%c!ui+!$Uz/!ui2!t1'c!ui7!sz$8y!s&%6HQ8zQ9!#EX3>O3S9dQ7[!ub'g!s2$!ub%g!x[+>O2S9ef6!x[<>!tW%!#E?7g!ub-d!s5&!xM&!s~$f!xM,>!xM>!t1&f!ub7!sz$8z!s&%6HQ8{Q91!#:>2KO3S9gQ7Y!s?'!$3i&YQ8p!#:7%KO2S9hf7!#:7;K!tT%h!~-7!#Mx&!ud+g!s:/!#:=%!t0$i!#:=+K!#:==!t;&i!~87!t#,8{!s&%6HQ8|Q90!xR3VO3S9jQ7W!xR'!$;}%7W!xW'!&:0&!x\&VO2S9kf8!x\<V!tf%k!x\7X!u{3j!s:/!xf&!t0$l!xf,V!xf>!t;&l!xf7!t#,8|!s&%6HQ8}Q8~!u{3fO3S9mQ7U!u{'o!s2$!uv%o!uq+fO2S9nf9!uq<f!t\%n!uq7o!ul-m!s5&!ug&!s~$o!ug,f!ug>!t1&o!ug7!sz$8}!s&%!uY2ZO3S9pQ7S!uY'r!s2$!uY%r!uY+ZO2S9qf:!uY<Z!tN%q!uY7r!uY-p!s5&!uY&!s~$r!uY,Z!uY>!t1&r!uY7!sz$8~!s&$!#@%-!#@/%1D!t<$kO2e!#VA532O3!$vQ$30!#S`$s!#Tv5!,,'+!sL't!sL7!,,,'!sL'!#[E6!,,/+!sL'!#[L6!,,1+!sL'!#[S6!,,38!#vZ$O2S9xO3S9!#[G63?O3Q8\O3S9z!sB4!,,$-!sr$1S9{O3S9|O2S9}O2S9~O2S:0O2S:1O2S:2!#WQ4@O3S:!$bt/!w+%1O!$hS+:!#?@&!wG+Q:4!#G>&!wZ+!zF'@O2S:5fB!zF<@!y;$:5!zF6!xP-!zM':!xf0!zT+!t4$6!zT,@!zT>!t?&6!zT6!t%09s!#Ls$tQ:!vF4_O3S:7!vF06!vF48!vF'!$]~':8!vF'6!vF3_O2S:9fC!vF<_!u,%9!vF76!vF57!s<1!vF&!t4$:!vF,_!vF>!t?&:!vF7!t%/9t!vF%uQ:!#<{3qO3S:;!vF08!vF4<!vF'!$CB':<!vF'8!vF22qO2S:=fD!#=Q;!#GN$:=!vF78!vF5;!s<1!#=U%!t4$>!#=U+!#Hg=!t?'>!vF7!t%/9!#N2$9vQ:!#=S23HO3S:?!vF0:!vF4!#\@&!#45'Q:@!vF':!vF23HO2S:AfE!vF;3!#Rs$:A!vF7:!vF5?!s<1!vF%!t4%B!vF+3!#T4=!t?'B!vF7!t%/9!#Nn$9wQ9!#=v3UO3S:C!vF0<!vF4D!vF'!$J4':D!vF'<!vF21UO2S:EfF!}-<U!u,%E!vF7<!vF5C!s<1!}-&!t4$F!}-,U!}->!t?&F!vF7!t%/9!#OR$9yQ9}!vF3QO3S:G!vF/!#9f4!$+0%!vV,H!sl&9xQ:H!vO&9x!vH+QO2S:IfG!vH<Q!u/%I!vH69x!vA-G!s5&!v:&!s~$J!v:,Q!v:>!t1&!#c|41!sz&9!#Lt$9zQ9|!v33rO3S:K!v3/8!$}j+:L!sU&8\Q:L!ut&8\O2S:M!uw&rO2S:NfH!uw<r!tl%!#av40Q8\!uw-K!s5&!uw&!s~$O!uw,r!uw>!t1&O!uw6!sz%9z!#D`221O3S:P!un/!#>f'!$8G$!uz+!#n[&9{Q:!#n[&9{!#6z'1O2S:RfI!#6z;!#m,$:R!xp7{!uw-P!s5&!#6l%!s~$S!#6l+!#n==!t1'S!xp7!sz$9|!#D~1Q1E!|D$!#A_$O3!#Gx3zO3S:TQ:LQ:M!xH:z!tD$!xu%zO2!xOCT!xO1zO2S:U!xO,z!xO>!t8%:U!xO<!s]&!#C~%g00TE!#DD%!uO4aO3S:VQ!xg-8!%'Y'!{H'A!$4E'!uj3a!uj-a!uj9A!uj-V!s5&!uj&aO2S:!#cE,a!uj>!t8%:!#cE6!t1/!uj-[aO3!sB&!uj2!&3H%3S:X!uo0]!uo3V!uo<;!#u8+!ut%!s7'!uy7V!uy-X!s5&!uy&!&4{':Y!u~,;!#v^B!tL-:Y!v07V!v08>4O3!sB&!v02sO3S:Z!v'/!%,@'!%N],S:!#[c&7hQ:!#[c&7h!#8M'sO2S:\f0!#5T;s!u&%!#d267h!vD-Z!s5&!vD&!s~$!#d2,s!v:>!t1&!#d26!t1/!#M''1GO3!s@&!#BO10O3S:^!v30o!#?/1!uy&!$F7,!uo930!yA,30!y<8!sj,!u},^!s<1!#B/%0O2S:_!#B/+!#t]=!tF&:!#eQ41!t?7!v3,mO3!sG1!v:17fO3S:`!v:0M!yG7a!s_'M!%4#,:bQ:!$Aj&:!#ri'7fO2S:cf1!yT;7!#X]$:!#cj40Q:!#rg,:`!s5&!vN%!s~%d!vN+7!#Yh=!t1'd!vN6!t1/!vG,LO3!s@%fPfs!%_f-!$Ns+!#EU+2!s<,fP!$G0&fWfSfRp!%Eo'p+01L!-45/l!#:=%3!-3y1n!wi&4O1O3Q1pQ1^p+032!-3c%tQ1!-2`&!-2O<9CjS:eQ12Q3Dg0:LPS:fQ1!,PG$DO2S:g!$M2/7!#4[$hg0:N<S:ig0:OmS:j!xL&7O2!$:x/7!uk-7O!'+]%!s<$4Q7w!tO$:Fn!u`%:h!$OK%7!%y}%3O2!$6;$i!-?4$f4f3f2f1Q55Q3DQ!u+'Q:fQ:gg0<f:S:kp+038O1Q:iQ!td+8O2S:lg0<giS:m!sH'!$mE'8!$_6'!'V^$!ts%8!ts,!t3$!t$+!ts%8!ts'S:nQ3D!v~,7!v~/f0O2O6i2[1!&[y$!#j{'!vq-!tC%12!si:!u^2f0!uQ09O2S:og0<iXS:p!#i?'!wD%!'XT$!u^+!'W4'!s?%S:q!ua&9!ua0f0!uY&9!wN0!#5F%!u5-!t3%!u5Q!up0!tU&r!uH$of0Q!t`:Q:r!ta=f0Q!uo4!tb$g0<kDS:s!s:,Q8BQ!${g,9O1fY!${g,6!so/!wb/:s!s5,Q6vQ!%{r/!vu$!%k%+!w+1!#XT%9!sw+!tB$fZ!$f'$!%-M+6!v\,6!v\1nO2O6eg0<m3Q:lQ!z}-!zz5!zx,!zm87g0<nc!sld!t{=1w!}#,!u,$O8!&]^'!s+A12!s+%1OPQ1eQ8\Q1uO2g04IXQ8\O1O6Q!#Ml$OAO<OAO<Q!#Z~%!#TE$!s8$!#nf$!sC09fCO6OAi2\4LS1!&3N$\i2]3LS!$GE$]i2^3LA!$DQ$^i2_3LT!sM%_i2`3LA!y4%`i2a3LT!#7W$ai2b3LT!$Cm$bi2c3LS!sM%ci2d3LS!sM%di2e3LS!sM%ei2f3LS!$Eg$fi2g3LSP!s3$gi2h3LG!s3%hi2i3LT!s3%ii2j3LA!&5C$ji2k3LA!t%%ki2l3LA!t%%li2m3LA!t%%mi2n3LT!&6t$ni2o3LT!sg%oi2p3LA!s@%pi2q3LT!sZ%qi2r3LS!sM%ri2s3LS!uz%si2t3LT!uS%ti2u3LS!vI%ui2v1R!s1$vi2w2EQ!s2$wi2x2P!s2%xi2y2PF!s2$yi2z2PI!s2$zi2{3Hhd!s3${i2|3Hhb!s3$|i2}3E!s3&}i2~4Rval!y-$~i303RoppB0130f1f0O2n211100001012!s/$0!u,%Vi314Ff!&{z$3!uN$31i323Fwm!s3$2i335Fcont!sv$3i345Flook!s5$4!t,?012V!sL$1!sL'0!sL?2!srCi352Fw!sR$5!sxCi364Fmin!sT$6!sTE75Fused!sU$7!sUE85Fnex!v1%8!sUE95Fhuff!sU$9!sUE:5Fcurr!sU$:!sUE;5Fdr!x^&;!sUE<4Fle!v7%<!sTE=4Fsym!sT$=!sT?212V!+5T8!,PU%2p+01Rp+01Q!'}b$PO3ei3>2TL!t+$>i3?2C!s2%?i3@3HT!ux%@i3A3HC!s3%Ai3B3NX1!s3$Bi3C3NX!tz$3Ci3D5DROPR!s5$Di3E4LOW!s4%Ei3F2WK!s2$FO!''o$u!s+$!x2$2s!s+$!t1$2q!s+$!vm$2o!s+$n!sX&!u}$2!|t%!{f$2j!s+$i!s+$h!s+$g!sR&!x[$2e!s+$!ym$2c!s+$b!s+$!#@p$`!s+$_!s+$^i3G2HPpB013GO4i3H5Hret2!s7$Hi3I4Hre!z/%Ii3J5Hpro!w]%Ji3K5Hsp!~]%3Ki3L4Hs!&Me$3Li3M5Hz!sR'Mi3N3Hs!yB%Ni3O6Hpcei!s`%Oi3P3Hp!vm%Pi3Q4H!s{'Qi3R3Hp!u3$3Ri3S5Hro!sz&Si3T3Hnx!s3$Ti3U6Hbits!tN%Ui3V5!s6$!s5$Vi3W4HtyD!s4$Wi3X4HtyC!s4$Xi3Y7Hlens15!s7$Yi3Z7Hcode!ss&Zi3[6!s7%!s6$[i3\5Hof!sE&\i3]4Hof!sC%]i3^3Hw!}'%^i3_3Hc!s3%_i3`3Hl!s3%`fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!#Gx0f0OIi3a4C_lfi3b4C_cfi3c4C_wfi3d5C_ofsi3e6!s/$2i3f7C_!u&$i3g8!s1&2i3h8C_!uc%i3i5C_tyCi3j!s/$Di3k6C_bitsi3l7!s0%2i3m4C_nxi3n6C_roomi3o4C_pbi3p5C_pali3q4C_p0i3r7C_!xH$i3s4C_spi3t6C_zromi3u5C_sp2i3v6C_s!s^$w6C_p!sC$x5C_reti3y6!s/$2n>0!s#0!~Z'I113a13b13c13d13e13f13g13h13i13j13k13l13m13n13o13p13q13r13s13t13u13v13w13x13yi3z2C'pB213zi3{1!}a%{i3|4Htb!zC%|i3}2W!zz%}i3~3TO!sM%~i402HUpB014!#4g$]!s+$\i412HS!s>$1i422H!z$$42i432H!}f$43i441T!s1$4i452M!zY$45i461M!s1$6i471!tP$47i482R!{l$48i492s!}H$49o").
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
     realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97088 (zupd R' []) M MD) T) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97068 (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  induction m as [|m IH]; intros c n st Rb l M MD T Hc Hn Hc2 Hh HC HS LS8 LS6 Hhuff K.
  - (* [comment removed for export] *)
    cbn [Z.of_nat Z.pow Z.pow_pos Pos.iter Z.mul] in Hc. assert (E : c = 0) by lia. rewrite E in *. clear E Hc Hc2.
    pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf.
    zrebase. zstep Rfd. zstep Rfd. zsetreg 0 ltac:(rewrite Z.land_0_l; reflexivity).
    zstep Rfd. zsetreg 0 ltac:(reflexivity). zstep Rfd. zsetreg 0 ltac:(reflexivity).
    zbr Rfd false.
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
    all: try kauto. zregv. symmetry. apply incr_last; [lia | apply Z.land_0_r].
  - pose proof C as C'. open_itc C'. open_cregs HC. open_sregs HS. zkeys. clear Hprom HtyC HtyD Hlf Hcf Hwf.
    assert (HA : 0 <= Z.land c (t_huff st) <= c) by (split; [apply Z.land_nonneg; lia | apply land_le_l; lia]).
    pose proof (shiftr1_half c m Hc) as HH.
    assert (HH2 : Z.shiftr c 1 <= c) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 1) with 2; apply Z.div_le_upper_bound; lia).
    zrebase.
    zstep Rfd.                                                        (* [comment removed for export] *)
    zstep Rfd.                                                        (* [comment removed for export] *)
    zstep Rfd. zsetreg (Z.land c (t_huff st)) ltac:(symmetry; apply swrap32_small; lia).   (* [comment removed for export] *)
    zstep Rfd. zsetreg (Z.shiftr c 1) ltac:(transitivity (c / 2 ^ 1); [rewrite Z.shiftr_div_pow2 by lia; reflexivity | symmetry; apply srliw_small; lia]).   (* [comment removed for export] *)
    destruct (Z.eq_dec (Z.land c (t_huff st)) 0) as [Z0|NZ].
    + zbr Rfd false.
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
      all: try kauto. zregv. symmetry. apply incr_last; [lia | rewrite Z.land_comm; exact Z0].
    + zbr Rfd true.
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (IH (Z.shiftr c 1) (n - 1) st Rx [] M MD T) end.
      all: try kauto. all: try lia.
      intros R' HC' HS' L8 L9. eapply K; try eassumption. rewrite incr_more; [exact L9 | lia | rewrite Z.land_comm; exact NZ].
Qed.

Ltac close_cmem := unfold cmem; split_conj; assumption.
Ltac close_smem := unfold smem; split_conj; assumption.
(* [comment removed for export] *)
Ltac close_sregs1 EL := unfold sregs; cbn [t_sym t_len t_drop t_used t_huff t_next t_curr t_low tr_st1]; rewrite ?EL; split_conj; zreg.

(* [comment removed for export] *)
Definition Kst1 (pc : Z) (brk : bool) (st : ItSt) (M : mem) (MD : Model) (T : TSet) : Prop :=
  forall R' M', cregsN R' [] -> sregs (tr_st1 X st) R' [] -> zget_l R' [] kS8 = tr_hb st ->
    mpost (run_segments R_segs rc_inp rc_sp rc_mb) M M' (sp + -136) (sp + -104) 0 0 -> cmem M' -> smem (tr_st1 X st) M' ->
    tr_brk X st = brk ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) pc (zupd R' []) M' MD) T.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_s : forall st Rb l M MD T,
  m_halted MD = None -> cregsN Rb l -> sregs st Rb l -> zget_l Rb l kS8 = tr_hb st ->
  cmem M -> spure st -> it_trip_ok X 288 320 1444 st = true ->
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (sp + -136) 16 (arr_get (t_count st)) ->
  mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 1384) 1444 (arr_get (tr_tbl1 X st)) ->
  Kst1 97188 false st M MD T -> Kst1 97380 true st M MD T ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 97060 (zupd Rb l) M MD) T.
Proof using C zc ret cf.
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "#;q#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4g07J9S10g0000S11g000]S12O1g001;S13g001[g002;S14Q12O2S15O1S16g002`S17g004>g0054g006SS18g006mS19g007OS1:g0082S1;g008PS1<Q!s%1g0095S1=O1O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1D!th$9Zf1!s/$:QS1EQ1DO1O3g07KhS1Ff5f4O2g07MVS1Gf7f6f5O3Q18Q12g00;3S1Hf7f6g00WCS1IO3g0:HYS1Jf8!sn&OCS1Kf6O1g07Pof:O1Q18g01>NS1Lg0;bjg07[8p,2tyg07\kS1Mp,2lfO1p,8lens_ofsp,2nxg06XS!sB$!s@05codesp,4bitsO4S1Ng05[m!sO;O3S1OO6S1Pg00]]S1Q!vb5^;S1RQ!v^%SO1S1TO1S1UO1!s$%S1VQ!s]4!s%$R!s+$!wE&WO1S1XO1S1Y!s^'Z!s,%[!se-R!s/1RQ!s^%\O1S1]!sU%^!tG'O1S1_f;O5g01>nS1`O3g00l^S1a!sx'!tJ&bg00`Ag00a:g00bgp,4RCa!xX%dG!s4/ef!s4+O4S1cf9g00hBS1dp,2spg00h_S1e!u[1!yk$fO1S1g!tf'hO2S1i!tU$!z+$jg03Y9S1k!yB$8D]S1lf<O1O2O6Q!t~&!w#$mQ1cf:Q1dp,1p!vv1!v1+RQ!vg%n!v$,!tD%oO2S1pQ1_Q!t7&;d`S1qQ1Pf=O2O2O6g0=0US1r!w9@R!s21!wC$sO1S1t!t7'u!s,%v!s6'w!tR'g05MdS1xf>f;f:f9O6Q!t;<R!uR1t!uD1!s$,Q1`f?f<f;f:O6p,1Cg03e=S1y!|5$!{i=2nx!{n&p,2cfp,2wfp,1pp,2pb!x=$p,3ret!z|=!yU&zO1S1{O1S1|O1S1}!s<%~O1S20p,2zcO>Q!t\m!sz&g00n@S21Q1cg00ocS22Q1c!w~=<Q1uO1S23!vS%S24!v`,S25g011CS26fAf@O2f?f>O5f=O3f0!y?$1kWS27g00]AS28g00j^S29f0O2S2:g01l2S2;f0g03fjS2<O2O2Q27Q28Q29!uj$f1O1O2Q2;!s4+!vu:!s%/BO1S2=!x\1S2>O1S2?O1S2@O1S2AO2O2pB1000i201ipB1120Q1!tO%:Q!tf&hLS2B!tf3c!tf0c!tfK!s%42@!ts1!s$3S2CO1S2DO1S2E!t~,!ty:io!tv3w!tv0!s4%Q!up/!sp&!sV&!yu+O2Q28Q1d!#8$62Q2<!sF%29!s;/8!s3'Q1VO2!tk1!sN,O2S2F!sS$2lf!t01f1O2O1S2G!vh$!#36'!|;%2HO1S2IO1S2J!w},11s!u8$!#;5$3kQS2K!#;'%3mHO3!v&%!tg,!s~%SO1S2LO1S2M!vM%18Q12!|T&Q1QQ!t;%NO3!u<$F!ub$GQ2N!vT01!vd,Q18Q!tG,o?O3!tD3AO1S2O!sV+28!s<$=O1!#<@&!v_%!tP%2J!v~,2nx!wS,2nxg0416!t8$!xF%BO2g021=S2P!u='2pb!#86%g042nO2!#?3&!sA24SO2O3O2!#?P&469S2Q!#8n$jO2Q29O3Q2;!tU$1p!tT,!sc$6YO2S2R!#4U$!to,zcQ20O2p,2s!sX+g048?!uf$!}N$SO2S2T!s_,!sR$!|KT2D!|HCUO1S2V!uU'Q2Q!t7&!uQ,P!w'$Rg049d!w8&T!ua%!v3-;JS2W!#7w&!#=7$!#3`$2!s;%!y{'!vE$!s7$!||%!#8P=!uRD!u1$X!uWAO!u[$YO2O!tt$hS2Zg04=MS2[g04?0S2\g07`FS2]frfqO2S2^O1Q2[Q2\!v1&1Hfrfqg03WZS2_O3Q1NO3!sJ;T?S2`O3Q1O!sJ<0EOS2aO3g07V6S2b!ze'!sV;5bBS2c!sV$b4!#;,%1pO2S2d!sZ=caS2e!sZ$cZ!sZ0f!tf=NIS2gO3!}&'!sO=OhS2hO3!xW$!sO@QGS2iO3g00gES2jg01A7S2kQ1bQ1NO2!t8+2S2l!sl%!si4RfS2mO3Q1iO3O1O2!s$3Q21Q1cQ!#=5$25Q26!x6%fpfoO5fnO3flQ2^!s},sfrQ!x5+!s=,tfsQ!x$+!s=,uftQ2aO3Q!wn-!sD,vfuQ2cO3Q2d!s=/wfvQ2eO3Q2f!s=/xfwQ!w#1!sB,yfxQ!vr1!sB,zfyQ2iO3Q2l!s=/{fzQ!v9+Q2Z!wI3|f{g00<US2nO3!#3~$sp!t-$~!w9%oO3S2p!x&5!s_%?SS2qO3p,3vgp!xQ7!sM%A2S2r!sM%t!sM>FnS2s!tU$!#H'7!#Gr'S2tO2S2ug03U^S2vQ1b!#<_/O2S2w!t5=IlS2x!ud&!t2&ZO1S2yO2S2z!s^=KKS2{O3p,2pb!zG4!sI%LjS2|!t%1!u5+!#H~'{O1S2!#Ex$2~!s,$30!s,%1O2S32!{&3!z|6|f{O2fzfyO5fxO3f9Q2p!tZ,}f|Q!w]/!s@,~f}Q!wP/!s@+p+01@f~Q!wF$2w!s@2A!sE$Q!vT$2z!sC2B!sH$Q!v9-!sE0C!sJ$Q!v5$32!zC7p+01D!sQ$g07e@S33O3g07R\S34p+01EO1O3S35!w^4!s_/5_DS36!s_$f_S37!s_+!s\@3V;S38!s\$hMS39!s\I7j<S3:!s\$k[S3;!s\I0D0S3<!s\$mJS3=!s\JBQS3>!{{&pQ2vQ1mg07o9S3?!sh'2O2!slCHMS3@O3Q2kQ1bg080hS3A!sf,!{42!sa0UdS3BO3g082WS3Cg084=S3D!sc'1!#6q4!zo5!sw,O2p!yJ+O5p+01@O3f|Q35!tL0E!sX$Q36O3Q!x;%F!#5F/!s8$!sO$Q38O3Q!x%%G!sJ4G!sO$Q3:O3Q!wo%H!sJ4!sO%Q3<O3Q!w]%I!sJ4I!sO$Q!wP3Q!wK%J!wK'!sZ0J!s_$Q!w>,Q!w9%K!w9%!sR0K!sW$Q3BO3Q3CQ!v}%L!v}%!|@+g00^`S3EQ1c!sU%2j!#7V$20O2S3FQ20O4S3G!xy+!sQ,!#4=:!#Ad1HO1S3!s'$I!#6i%3J!#A\/3KO4!z$,aQ1b!t[,uQ1[!#^H$6!sI:32Q1V!#XG&85k!#T9=wfO4S3LO2S3M!sv,g00k<S3N!tC,z!wU/!#IZ%O2S3O!tv-!sV-!#;$-!uo+s!uU,PO2S3Qg087YS3R!#=d&!sqM!#^?$3S!s,%TO2S3Ug089>S3V!st5!v<0g08:c!#Be-3Wg07WgS3X!s`&g08<H!s2$Q!v8%Y!v8%!so5>9!so0ZQ!sj/?^!sj/[O6!#Ai4!}x9L!z|%!}x$!{C%!}x%HO3p+01CQ3G!z1,K!z1$3KO4!tl0L!y>0!sA0M!y6&3MO6!w/,NQ2zQ3OO4!s9,OQ3QQ!wd-!s@,PQ3UQ!w0-!t-0QQ3W!v#,Q3Y!tN2RQ!vG/Q3[O6!#:K-g05GJS3\g08ANS3]p+01VO1Q3LO3S3!#J/'g08C=S3_Q!#PT&!~'&V!#W}%R!s%u2IO1S3`O1S3aO1S3b!}g/c!s,%dO1S3eO1S3f!~//!s$9S3g!#NJ,!u7,O2Q2;!uF12?O1S3h!yO&1!|7,!uw/9!sW'29!#5N'!s;,1NO3!sb0!tD&?!tD+!s@-!~A$!sB8!#Xt/Q1j!~f%i!u=,1kQ12Q1lp+01XO1f1O3S3j!uJ&j!#Zj/i221jpB112!t-<_!t-%k!t-2g08FMS3!t31m!t3&mQ!#\i3!t--8!se$5B>S3n!tx,!w=%1j!#=:0!sH%3!sH/_!#Lj6!~#9Up+01T!~#%S!{a$!~#%Q!~#%KQ3^Q!{$5WO1Q!y/7W!y/1!sM$!y#+!xw6X!xw7X!xw-!xo0Y!t+%!xg0Z!uh%2Q!xM;]!w@'o!th&o!#`94!sg%!x-3!vr&^!sg'p!sg&p!x%6!wR0!tG+!wt&!wo6^!wo+g08H;Q27!v<&!#[T'!#=93!s%5zO1S3qO1S3r!}q62S3sQ3W!#Yy$1dQ3WQ2vQ1b!#5-+O2S3tO2S3uQ!#Z=$O1S3v!tZ03sQ3Z!si,ZQ!sW%w!sW-x!xs-WO2S3y!s7&3u!#\}%S3z!sJ-ZO2S3{!sJ'w!sJ+|!s9$;!sJ$!tp,!sK$!#7/'1VO2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O!}T$3vQ44!{Z9`p+01_!{Z%^!wq%!{Z$\O3f0!s_'7Q3xQ43!sh9dp+01c!sh%bp+01a!sh%`!sh%!s_%7Q3yQ4!}-:hp+01g!sh%fp+01e!sh%d!sh%!s_%7Q3zQ41!sh9!y^$k!sh%jp+01i!sh%h!sh%!s_%7Q3{Q40!sh820p+01o!sh%np+01m!sh%l!sh%!s_%7Q3|Q3~!sh94p+023!sh$2!s'$1!sh$20!sh%|Q3~g0;fOQ1PQ1VQ1[Q1_p+028!t5%6!xa$!y0+!st$8!#3I'!s5'!xd$!xC%!sR%!#X^%!#J+$!sW'8!s5,Q2J!sW129!#3a$!sR-!s5'!sk/!sY0j!sv-!sc-S45!#I2$!sr-A!tF?=!uK1!s5'!#43%!sO-?!sO-!sg/;!sg1;!sg6!sR&g0;hDS46!sW0!s5+!sW87TJS47!sW17!tq9bg09B=Q1PO1S48O1S49Q!sa22j!s8&9O1Q49O2g0;j2S4:Q48!}r%4;!#kt+!~L%j!#[&$!uv,g08\AS4<!vJ-!wF-O2g04YQS4=!xu,!wU,O2Q!s?-45!s8$1_O!#nN+g0;khS4>!uZ+9O3g05KeS4?!#7N&!u9'g0;mT!ug&@!#<c$!u&$1d!z[&:!#CO%!#br$4A!#qZ$2!#9<1]!sQ'4AO3S4B!xO21dg0;oB!t6&CQ4BO2S4D!wS&DQ1[!wL-!uQ'!#?G%<15!s^&EQ4DO3S4FO!zR$4F!zK&!s$%!#:I'000Q10Q18g0<2dS4Gg0<4US4HQ1P!ul%2g0<6ES4If0!#Q$$PQ!v8,Df1O1!#=s$2:!#WW%!sD,?!sD%?!sD-!ub6<86!u&$Q3Df2!vW%J!uc&J!#B&&4K!s],!xU,!sU%!}%%f2!|~+S4L!s:$!tF$;!tP$!sP%!up3i233st'pB1123O2!s$9!t~0!xU%9O!#4A/9!#4AC9O!#4A/9!#4A>!sR,!s5'!sk/O!#4A69!{y+!sJ$S4M!{j&!sr,A!tF?=!uK1!s5'!#4A99O!#4A8!sg,;!sg6!sR'!#4,$!sR+!s5+!sR87!sR17!tg84!sO4!#3}':!#3}%Q!#3mB9O1Q!#3h'!vm2!#3J0!vw-!#3c1MO!#3c3Q!#3^$9!#3^%Q!#3Y1!tm$!#3O7;!#3O0N!#3O=;O1Q4NO3S4O!v]21dQ4CQ4OO2S4P!va&P!#3E=Q4EQ4PO3S4QO!#3;$Q!#3;AQ4GQ!#31':O2Q!#3+D;!#3+?;!#3+-!~S%!~'/<!~'>!}|?!#@;8!#9;%2p+02!wV$6!#@;$5O3f0!{D-!wX'O!~R-;!~RD<O!~R0<!~R?!sR,!s5'!sk/O!~R7<!zc+!sJ$S4R!zY&!sr,A!tF?=!sR-;!s5,!~R:!sO&!~R4!sg,;!sg6!~R1!sR+!s5+!~R=!sR,7!tg84!sO4!~R+=!~RK<!~R/!vm2!~R7!s?64RO!~R;<!~R:=!~R<>!~R1S!~R>>O1Q4SO3S4TO!~R8TO2S4U!va&U!~RCUO3S4!t;$8Q4V!~RO=!~RH>!~R@>!~RA?!~R\!}N9=!}N1=!}N?=!}N1!sk2O!}N7=!y_+!x6&W!yU&=!}N1=!}N?=!}N1=!}N<=!}N:=!}N1=!}N?=!}N1=!}N?=!}N1=!}N<=!}N4>!}NK=!}N/!vm2!}N7!s?64WO!}N;=!}N:>!}N<?!}N1X!}N>?O1Q4XO3S4YO!}N8YO2S4Z!va&Z!}NCZO3S4[O!}N%[!}NO>!}NH?!}N@?!}NA@!}NX!#<x8!#7%%2p+02!zo$:!#<x$9!#<x,!}|1?!}|1?!}|?@!}|1@!sk+@!}|<@!z5+!sJ$S4\!z'&@!}|1@!}|?@!}|1@!}|<@!}|:@!}|1@!}|?@!}|1@!}|?@!}|1@!}|<@!}|4A!}|K@!}|/!vm2!}|7!s?64\O!}|;@!}|:A!}|<B!}|1]!}|>BO1Q4]O3S4^O!}|8^O2S4_!va&_!}|C_O3S4`O!}|%`!}|OA!}|HB!}|@B!}|AC!}|Z!|s4A!|s1A!|s+A!|s<A!y++!sJ$S4a!xz&A!|s1A!|s?A!|s1A!|s<A!|s:A!|s1A!|s?A!|s1A!|s?A!|s1A!|s<A!|s4B!|sKA!|s/!vm2!|s7!s?64aO!|s;A!|s:B!|s<C!|s1b!|s>CO1Q4bO3S4cO!|s8cO2S4d!va&d!|sCdO3S4eO!|s%e!|sOB!|sHC!|s@C!|sAD!|sV!#;o8!#6%%2p+02!#Gc%5p+02=!#Qi19!td'!}I-C!}I+C!}I<D!yZ+D!x1%f!yP&D!}I1D!}I?D!}I1D!}I<D!}I:D!}I1D!}I?D!}I1D!}I?D!}I1D!}I<D!}I4E!}IKD!}I/!vm2!}I7!s?64fO!}I;D!}I:E!}I<F!}I1g!}I>FO1Q4gO3S4hO!}I8hO2S4i!va&i!}ICiO3S4jO!}I%j!}IOE!}IHF!}I@F!}IAG!}IX!|>4E!xO+E!v~%k!xE&E!|>1E!|>?E!|>1E!|><E!|>:E!|>1E!|>?E!|>1E!|>?E!|>1E!|><E!|>4F!|>KE!|>/!vm2!|>7!s?64kO!|>;E!|>:F!|><G!|>1l!|>>GO1Q4lO3S4mO!|>8mO2S4n!va&n!|>CnO3S4oO!|>%o!|>OF!|>HG!|>@G!|>AH!|>T!#:_8Ep+02D!#:_$Cp+02B!#:_$A!#:_-!|l'G!x}+G!th$!xp%G!|i1G!|i?H!|i1H!|i<H!|i:H!|i1H!|i?H!|i1H!|i?H!|i1H!|i<H!|i4I!|iKH!|i/H!vj+H!|i;!s?6!wQ+!se4!}#:H!}#:I!}#<J!}#1p!}#>JO1Q4pO3S4qO!}#8qO2S4r!vw&r!}#CrO3S4!$pS%4s!}#OI!}#HJ!}#@J!}#AK!}#V!{e4I!{e1I!{e<I!{e:I!{e1I!{e?I!{e1I!{e?I!{e1I!{e<I!{e4J!{eKI!{e/I!z~+I!{e;I!{e>!se4!{e:I!{e:J!{e<K!{e1t!{e>KO1Q4tO3S4uO!{e8uO2S4v!vw&v!{eCvO3S4wO!{e%w!{eOJ!{eHK!{e@K!{eAL!{eR!#9d8Ip+02H!#9d$Gp+02F!#9d$E!#ME1=!t`'!|;-K!|;<L!|;:L!|;1L!|;?L!|;1L!|;?L!|;1L!|;<L!|;4M!|;KL!|;/L!{T+L!|;;L!|;>!se4!|;:L!|;:M!|;<N!|;1x!|;>NO1Q4xO3S4yO!|;8yO2S4z!vw&z!|;CzO3S4{O!|;%{!|;OM!|;HN!|;@N!|;AO!|;T!{71M!{7:M!{71M!{7?M!{71M!{7?M!{71M!{7<M!{74N!{7KM!{7/M!zP+M!{7;M!{7>!se4!{7:M!{7:N!{7<O!{71|!{7>OO1Q4|O3S4}!{79}O2S4~!vw&~!{7C~O3S50!{7%50!{7ON!{7HO!{7@O!{7AP!{7P!#8J8Mp+02L!#8J$Kp+02J!#8J$I!#8J$!{e-O!{e:P!{e1P!{e?P!{e1P!{e?P!{e1P!{e<P!{e4Q!{eKP!{e/P!z~+P!{e;P!{e>!se4!{e:P!{e:Q!{e<R!{e051!{e>RO1Q51O3S52!{e852O2S53!vN%53!{eB53O3S54!{e&4!{eOQ!{eHR!{e@R!{eAS!{eR!zx4Q!zx1Q!zx?Q!zx1Q!zx?Q!zx1Q!zx<Q!zx4R!zxKQ!zx/Q!z9+Q!zx;Q!zx>!se4!zx:Q!zx:R!zx<S!zx15!zx>SO1Q55O3S56!zx96O2S57!zx&7!zxC7O3S58!zx&8!zxOR!zxHS!zx@S!zxAT!zxN!#7]8Qp+02P!#7]$Op+02N!#7]$M!#I%1;!t\'!{N-S!{N?T!{N1T!{N?T!{N1T!{N<T!{N4U!{NKT!{N/T!zg+T!{N;T!{N>!se4!{N:T!{N:U!{N<V!{N19!{N>VO1Q59O3S5:!{N9:O2S5;!{N&;!{NC;O3S5!%KI%5<!{NOU!{NHV!{N@V!{NAW!{NP!zJ4U!zJ1U!zJ?U!zJ1U!zJ<U!zJ4V!zJKU!zJ/U!yc+U!zJ;U!zJ>!se4!zJ:U!zJ:V!zJ<W!zJ1=!zJ>WO1Q5=O3S5>!zJ9>O2S5?!zJ&?!zJC?O3S5@!zJ&@!zJOV!zJHW!zJ@W!zJAX!zJL!#6p8Up!~x$2p+02Sp+02!$wX$2Q!#6p0!zi%W!zx1W!zx?X!zx1X!zx<X!zx4Y!zxKX!zx/X!z9+X!zx;X!zx>!se4!zx:X!zx:Y!zx<Z!zx1!$fV>ZO1Q5AO3S5B!zx9BO2S5C!zx&C!zxCCO3S5D!zx&D!zxOY!zxHZ!zx@Z!zxA[!zxN!yt4Y!yt1Y!yt<Y!yt4Z!ytKY!yt/Y!y5+Y!yt;Y!yt>!se4!yt:Y!yt:Z!yt<[!yt1E!yt>[O1Q5EO3S5F!yt9FO2S5G!yt&G!ytCGO3S5H!yt&H!ytOZ!ytH[!yt@[!ytA\!ytJ!#5l8Yp!~H$2p+02Wp+02V!#5l$U!#5l17!tX'!zJ-[!zJ<\!zJ4]!zJK\!zJ/\!yc+\!zJ;\!zJ>!se4!zJ:\!zJ:]!zJ<^!zJ1I!zJ>^O1Q5IO3S5J!zJ9JO2S5K!zJ&K!zJCKO3S5L!zJ&L!zJO]!zJH^!zJ@^!zJA_!zJL!yF1]!yF4^!yFK]!yF/]!x_+]!yF;]!yF>!se4!yF:]!yF:^!yF<_!yF1M!yF>_O1Q5MO3S5N!yF9NO2S5O!yF&O!yFCOO3S5P!yF&P!yFO^!yFH_!yF@_!yFA`!yFH!#4h8!vK$\!#4h$[p+02Z!#4h$Y!#d#&!yt+_!yt4`!ytK`!yt/`!y5+`!yt;`!yt>!se4!yt:`!yt:a!yt<b!yt1Q!yt>bO1Q5QO3S5R!yt9RO2S5S!yt&S!ytCSO3S5T!yt&T!ytOa!ytHb!yt@b!ytAc!ytJ!xg7a!xg/a!x$+a!xg;a!xg>!se4!xg:a!xg:b!xg<c!xg1U!xg>cO1Q5UO3S5V!xg9VO2S5W!xg&W!xgCWO3S5X!xg&X!xgOb!xgHc!xg@c!xgAd!xgF!#3[8ap!}7$2p+02_p+02^!#3[$]!#3[$!y=4c!y=/c!xV+c!y=;c!y=>!se4!y=:d!y=:e!y=<f!y=1Y!y=>fO1Q5YO3S5Z!y=9ZO2S5[!y=&[!y=C[O3S5\!y=&\!y=Oe!y=Hf!y=@f!y=Ag!y=H!wC1e!wC:f!wC<g!wC1!$e$>gO1Q5]O3S5!$e$85^O2S5_!wC&!$e$B5_O3S5!$e$%5!$e$Of!wCHg!wC@g!wCAh!wCD!}X9ep!{i$!}X$cp+02b!}X%a!}X$!wq/g!wq:h!wq<i!wq1a!wq>iO1Q5aO3S5b!wq9bO2S5c!wq&c!wqCcO3S5!&'=%5d!wqOi!wqHj!wq@j!wqAk!wqDg01@YS5e!uE$:!%cb$!vZ$1!uH$!%}''!#B]%jO!#Bo2kO1!%}Q,2f1!t4'i241zpB0124f!%QW,g0<9f!sU'6!t27i!t24j!t21!%RL-!t:%g05XDS5f!u<$!#7`2!u&%12!#8S5k!#8S-k!#7l'k!vN%S5gf0!#8A9!sS2S5hO2S5i!#8G%!um&6!%ny-!tV%S5jg0<;RS5k!s=-!v$$!tl4j!tl/j!t?+!sn$O2Q5j!tj:!sQ4!#:,&!v?%5i!v'9l!t=/l!sj+l!t=&!uA/!s:&!v<$!uf-0!sK&!v'%lQ5kQ5h!uS15g!so0!w0&Q5l!sp&g08InQ!%ae1VO2S5mO2S5n!~24Lf1O3S5!%]B%5!%]B6g012cS5p!%hy$2jQ1i!%n?73qO1S5q!%fE%5rO2S5sQ29!t<$2!&D6$TkS5tg014KS5ug03_gS5vg03`SS5w!sI$3a<S5x!sT%_oS5yQ5yg01`NS5z!t#%{O2S5|Q!sV$Q!sQ$Q5yQ!sD$2S5}!s9'zO2S5~O3S60O3S61g03boS62O2g00gbS63Q5uO1O3S64Q1!s3%g03c[S65Q12Q!s+-g0157S66Q12f2O2S67f2g01C[S68Q12O1O4f2Q!s2+S69f1!s5/:g015US6;!s8$g0163S6<g016WS6=!s;'7BS6>g017aS6?Q6?g018AS6@g018aS6AQ!sQ&Q6>Q!sG$Q!sB$9ES6B!ts%<=S6C!s1%:0S6D!w=$Q!%`^3!%`s4A!w{&6EO1S6F!%`i2S6GO2Q!sv%2SO2O3S6Hg01:SS6Ig01;:S6J!t;$?O2S6KO4g01;]S6LO7S6MQ1EQ6?O1Q6<!u:7Q!uQ9Q!uL$Q!uG$Q6K!tM'0O2S6NO3Q6IQ!tC&=O2S6OO4Q!t>%P!t>,!t#@!sv%9O2S6Q!st$!t8%O!s@&1h!u_%R!t#&O8O8g01<`!sz,@O2S6Sg01=Bf0!y%$>4S6TQ1LQ1`O!%ez$Lg01?Nf0f2O2Q1`O3dg01@:!tJ%f1O3O4S6Ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#3M$9S6V!u5$2Q28Q1dQ6G!wz$S6Wf1!#<V$1df!vg'X!s:'29!s=%1hO2S6Y!#;258!s+$9S6Zf!&PQ$!&Pd$!%`e%21O4i2:7__arith!tu$:Q!#;_$!#4`$!tS%[!tg&5sf0!#5O&S6\!w@$!}:%!}B'Q!|~%1O2S6]Q!|J&!yYYO!xM$!x^%VO2S6^!yC+_!yCJ!y215r!y2%`Q!{f$ATS6a!yj,1bO2S6bQ1CO3S6c!yV+Q6SQ6U!xQ%!xE%!x<%!x4%S6d!v:%f0!tt&e!ws&1!t>$Q6[!#7>/8S6f!wP$!wK$1oO2!w;&2Yg01B7S6gO6!vs5!#4D$!vn,!ul@!{~%Q!u8&!u6;!yV&29O2f0!tS%S6h!xk&!x`&:!xY%!t^hc!t^I6[!t^,Q2YQ6gO6S6iO:g01D9S6jQ17g00i=S6k!#:z%kf0Q1iQ!#:U&O7i2;1M!u1$;!s?05g01E_S6l!s_'!sD06g01GES6mQ17Q!t'+l!t'5<1X!t'$<!#=c$2g0:Q\!#?p+o!#He/6n!|48!|&Cg01jLS6o!|FV!#97'!tO&p!wE$!#6h+q!}-NJO2S6r!sa+sO7S6t!}3,!tmWQ!}4%`mS6u!t>'pO3S6v!t5+w!siBv!tp$!te'!}[GxQ1!#L<1f0O2S6y!}p&!u^$zO2S6{!#BK+2jf!x80|!#6s$6|!#L_%!~51}f0!xo%30O1f`!~7'!#M\3!#6V$6nO2S6~!sx&~!%{F%!#PC%op+02nO2Q11!uz%!}K%1H!t+$!sH$Q1|O3!s;$8Q12f0!&7j'32O1O1O3!}p%p+01Ug01HgS70!t+%!sg&O2Q1|O2S71g01JGS72!t'2O6!#N:%71!t',!#?A$3!t_01!s_$Q3q!t_1!#Fp,33O1O2!tb/WQ!t]+!se%O2Q3qO2S73Q!tX%!s|-!tX,!&:u/!u`$2!t[2!sb%Q1S!t[11!&<0234!#JD%!tc-Y!tc,!sm%O2Q1SO2S74!tc&!t+-!tc,4!t+63!t+'!tk03!sj$Q1X!x%2=p+035!w|1[!t[,!s]%O!s_$2S75!t[&!st-!t[,5!st&4!wm44!sZ$Q3`!tK2;p+036!tK1]!tK,!s]%O2Q3`O2S76!tK&!st-!tK,6!st&5!tK45!sZ$Q1f!tK29p+037!tK1_!tK,!s]%O2Q1fO2S77!tK&!st-!tK,7!st&6!tK4!sq%Q2H!tK2!}c$8!tK1a!tK,!s]%O2Q2HO2S78!tK&!st-!tK,!%K8%!uA%!tK0!s=$6Q1A!tK2!v_$9!tK1c!tK,!s]%O2Q1AO2S79!tK&!st-!tK,!%bk%!uA%!tK08!sZ$Q1@!tK2!{]+S7:p+01e!tG,!sY%O2Q1@O2S7;!tG&!sp-!tG,;!&Mv$!t@/!wI$8Q2I!t@0!&Ne%!tB'<p+01g!tB,!s[%O2Q2IO2S7=!tB&!sr-!tB,=!&OY&!tD/:!sU$Q3!xP22z!tB,>p+01i!tB,!sY%O2Q3!xL$?!tB&!sp-!tB,?!&Q:$!t@/!{N$:Q1{!t@2w!t@,@p+01k!t@,!sY%O2Q1{O2S7A!t@&!sp-!t@,A!&Rq$!t@/<!sS$Q1W!vx2!&S^$!tC'Bp+01m!tC,!s\%O2Q1WO2S7C!tC&!ss-!tC,C!&TS'!tF/=!sV$Q1>!tF4g!tF-Dp+01o!tF,!s\%O2Q1>O2S7E!tF&!ss-!tF,E!&V5'!tF/>!sV$Q1!&m\%!w,1o!tH,Fp+021!tH,!s^%O2!s`+2S7G!tM&!sz3!tR,G!sz$!tO0?!sX$Q1]!#9A1i!tJ,Hp+023!tJ,!sY%O2Q1]O2S7I!tE&!sp-!t@,I!&^`$!t@/@!sS$Q1n!ud2l!t@,Jp+025!t@,!sY%O2Q1nO2S7K!t@&!sp-!t@,K!&`9$!t@/A!sS$Q1Y!uZ2!&`}&!tE'Lp+027!tE,!s^%O2Q1YO2S7M!tE&!su-!tE,M!&at,!tJ/B!sX$Q2L!tJ2!#BO%3S7N!tM'Op+029!tM,!sa%O2Q2LO2S7P!tM&!sx-!tM,P!sx,!tM0C!sX$Q1?!w32f!ul,Qp+02;!tE,!sY%O!#Y$%7R!tE&!sp-!tE,R!&e=$!t@/D!sS$Q1RQ3HO1S7!#@212d!tH,Tp+02=!tH,!sa%O2Q7SO2S7U!tH&!sx&7!#?v/U!&fv$!tH/E!sS$Q1\!t@2!&gd+!tG'Vp+02?!tG,!s`%O2Q1\O2S7W!tG&!sw-!tG,W!&h]/!tN/F!sZ$Q1z!xY2O!tG,Xp+02A!tG,!sY%O2Q1zO2S7Y!tG&!sp-!tG,Y!&j=$!t@/G!sS$Q1T!t@2N!t@,Zp+02C!t@,!sY%O2Q1TO2S7[!t@&!sp-!t@,[!&kn$!t@/!tE%Q2}!t@2Jp+03J!#>#/3@!tD,!s]%O2Q2}O2S7\!tD&!st-!tD,\!st&IO1O3g01KlS7]!#su$fIQ63Q15O1S7^!u,,p+03Eg01MPS7_Q1;!&zk$7`!{z$!#b6-!'1g=!#bW1!#g\$c!#bL2!s$=S7ag01N3S7bg01NOS7cQ7`Q7aO2d!u=$O2S7dQ!tn&WO1S7eQ1QQ7SO1S7fQ7bQ7cQ7eQ7f!sX$S7gQ7_Q!sK%1zO1S7h!sK-h!sK&i!sx'{O1S7jQ1Q!u+$S7k!sS'jQ7k!sS&lg0=2Ag0=40g0=5_p!{E$!xM%!#BS$JO1Q1!$&e01dQ25Q1mO2Q26fJQ5tQ15g01UKS7mQ14!xu$<!&S3$7nQ1d!#6X,2S7oO4Q7^O!&@f$!xv'5!w}$!yB'g09MHS7pQ!'1[/!wQ$24O1S7q!w',rfI!tP%Q!tK+!tC$!u6/!tK,s!tK&S7t!yD2!vz$!y72R!yC4R!y$31!y[17SO1!s$KS7u!wY'`Q7u!y,&4R0S7v!xX-]O1S7w!xX-w!x'&x!sK-TO1S7y!sK-y!sK$Q7gg0=7Ng0=9=g0=:l!xP/!#TI&!xN57r!xN3!v|,1sg069mS7zQ7`Q4=f0Q2Q!w7,K!w71{Q2O!#tE$O4!wn67{!x|'!x~A4WiS7|!x~1RQ!xv,fIQ1sQ!ta'!#Vs+QQ7s!tP+S7}!#f]&j!y5/!#X9'7~O2S80Q!y34g06:TS8!vI$7}Q80g0=<[Q7~Q6xQ!#XQ,KO1f{!#XQ+O4g0=>Cg03PRS8!|a-O1S83Q80Q2O!s8$Q26!{,51sQ80O4Q7tO3S84O2S85Q!#5<3!}d8!#Zi'!ud1!%<M/O2S86!#vH$8!#z[%f0!vG%!w<'5WiS8!sr'80!sS&!#X2'!uD+2O2p-0Q!#a#V!#_3;qg020YS88!sE7f3O6S89O7!#j/IQ!#aB08:!#^yBi2=4__p!#nr$=S8;!uV&27Q6y!#nE+f1O2S8<!#n73=S8!{~$8Q86Q3hO2Q86fKO3!y/%g0=@6Q1bQ7~!w~-!#h;`pg01k0S8>Q6b!#h@C;!~Y,b!#hE,8;Q!u,'!yF,2JO2!{D0!u;&S8?!x_C!#cSA8>!wY,!wTA!w@$;Q2j!#GN,2S8@!#qL$1128!}8/O1!}6&6O4g01b;S8AQ83O1S8Bg0<dL!w;-8?!'I@$1aPS8C!{E$BQ2!$N5$g03]YS8DQ29!{R/S8E!sH$g01b[S8F!}a$!tn$12f0i2>1x!u+$>!s9%!#{$$c@S8GQ2;f1!|r$1i2?1y!sM$?!sS&8BQ8Eg01eKS8Hg01f0S8I!t&&12Q8AQ8A!#Q9$!sV%!s1-8IQ6T!sK%f0O1!}v&>S8JQ83Q8EQ8H!sD$!su'82!sd0A!s:$DQ!'Ez$!s<%g03^X!vF-!ze-!t8$!v-0KO<O<Q2OQ2O!sE&2OO2O<g03_E!v\2Q2P!$76%!s>2!#Cr$8E!s;-3!#gk'!tM,29!sR/29O!$IT$!wl/!%F9$12p-0!s%%!um&!$%p+!$%e&!|p%f!s632Q69O4S8LO4!#nmC205S8M!#50N!#5$94O6S8N!#nbBg03d9S8O!$#4%2LO2S8P!#m$'!tBR5O6S8Q!#o~C8O!#vU+S8R!t7$!$%\B!tVP6O6S8S!tVA8P!#od1!#8IIOQ8>!#r5&OO2!$%V,!#3z@!s+$9!#8N$i2@4__p!|&%@i2A4__p!#@&$A!y|3!{F$f!#Lw'f1O3S8TO2S8UQ27f3!#Q<+9O3S8!&Ft&f5Q28f!#t%$O2Q2;f!t~%!$$h:!#9]$!s+$@!s+$Af!'H1-!{q&!%Da%8!s5,!|O%!}5/!sJ%!s2+f1f2f}O7!#6B$i2B2z!#8@$Bi2C2H!s2%CO4g0<eSS8W!#:f%1Q!#U4$8X!#{|c!#:bJ29!#:]/S8Y!#?kr89Q6s!z$Lv!#y7+8X!z$-!y~F=S8Z!#?H'f1Q6zO!#vr&8X!#vp0!#?F&[!x^7K!x:-!#=D/O5Q28!#CA+!tn$2!vMw!#|QJ3hO2S8\!~+_AO2S8]!#4F'^!w0I!w,/!#>v$!#yy%;f!$oN$S8_!w65!w31!#G}1L!#G}2`O2Q8`fL!wD'i2D1H!s1$Dp+03DQ87Q2]Q85Q7^O2S8aQ!$Q6'1H!s=%!'FT+S8b!sE7!'F\&S8c!sE7!'Fd1S8d!sL7!'Fl&S8e!sE7!'Ft&S8f!sE7!'F|/S8g!sJ7!'G+/S8h!sJ7!'G4&S8i!sB4!'G9&S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2S8pO2S8qO2Q8!t-5nO3Q2oO3S8r!tM7!'B_,S8s!sH7!'Bg,S8t!sH7!'Bl&S8u!sE7!'Bn&S8v!sE7!'Bp+S8w!sD4!'Bo&S8xO2S8yO2S8zO2S8{O2S8|O2!#_v'fIQ84Q1!#lU&S8}Q7F!sD&2oQ7F!#B}&!vQ$~Q70fI!sU+2S90f:!#_\'1!$FF'3L=S91!t$/2f0Q90i2E1en10112>00021012E0!#nd$e!sl&8}!s5&70Q85!t:/2Q72!t~2!tJ4Q91Q7^!s\/3f0Q92!tC41!t4&8reQ87Q8sQ8|!v43>O3S94Q7!#XL%!xa%Q7D!v2%!xp&2S95!v5&>O2S96f;!td8!sw%!u~$6!uy5!ye'!u|'94!s8,!v#&!t+$7!uz,>!uu>!sR$8f0Q97!up5!t$,8s!us%tQ8{!us3WO3S99Q7B!us,tpQ7B!us,t!us$:!us&WO2S9;f<!us<W!us%;!us9t!us/9!s8,!us&!t+$<!us,W!us>!sR$=f0Q9<!us9!t$%8t!us%uQ8z!us3{O3S9>Q7@!{q'wQ7@!{q'wO2S9?!um&{O2S9@f=!um<{!um%@!{]7w!uj->!s5&!ug&!s~$A!ug,{!ug>!sR$Bf0Q9A!{N7!s}$8u!ud%vQ8y!ud23HO3S9CQ7>!ud'zQ7>!ud'zO2S9D!ud%3HO2S9Ef>!ud;3H!ud%E!ud7z!ud-C!s5&!ud%!s~%F!ud+!$#;/!ud2!sR%Gf0Q9F!ud7!s}$8v!ud%wQ8x!ud22IO3S9HQ7<!{?'2pbQ7<!{>'2pbO2S9I!uh%2IO2S9Jf?!uh;2I!uh%J!{=72pb!uj-H!s7+!ul%!t&%K!ul+!$'E/!ul2!sR%Lf0Q9K!{;7!t#&8we!{13@O3S9MQ7!$K4&32Q7:!#TB&2O2S9N!{1&@O2S9Of@!{1<@!ua%O!xK632!u_-M!s5&!{1&!s~$P!{1,@!{1>!sR$Qf0Q9P!xK6!s}%8xeO4!s$,Q8a!x[%bQ8q!ut3TO3S9RQ7Z!s?'NQ7Z!ut&1NO2S9S!ut&TO2S9Tf1!ut<T!ut%T!ut61N!ut-R!s5&!ut&!s~$U!ut,T!ut>!sR$Vf0Q9U!ut6!s}%8b!s&&7Q8cQ8p!uh3zO3S9WQ7X!s?'OQ7X!uh'OO2S9X!uh&!~8$Yf2!uh<z!uh%Y!uh7O!uh-W!s5&!uh&!s~$Z!uh,z!uh>!sR$[f0Q9Z!uh7!s}$8c!s&&7Q8dQ8o!uh3\O3S9\Q7V!#4m&!$fp'7V!#4t&!$f]+S9]!uv&\O2S9^f3!uv<\!uv%^!#4{6!#GO+!u}+\!s<1!v+&!t4$_!v+,\!v+>!sR$`f0Q9_!#516!t+/8d!s&&7Q8eQ8n!v327SO3S9aQ7T!v3'dQ7T!v+'dO2S9b!u}%7SO2S9cf4!u};7S!u}%c!u}7d!uv-a!s5&!uo%!s~%d!uo+!$&Y/!uo2!sR%ef0Q9d!uo7!s}$8e!s&&7Q8fQ8m!xu3?O3S9fQ7Q!uh'!s2$!uh&fO2S9g!xg&?O2S9hf5!xg<?!uh%h!uh7f!uh-f!s5&!xY&!s~$i!xY,?!xY>!sR$jf0Q9i!uh7!s}$8f!s&&7Q8gQ8l!#:h2LO3S9kQ7O!s?'!#P{%7!#e'&!#ip+9l!#:n%LO2S9mf6!#:n;L!ur%m!~S7!#Nx&!uw+k!s:/!#:t%!t0$n!#:t+L!#:t=!sR$of0Q9n!~]7!t&,8g!s&&7Q8hQ8k!xk3YO3S9pQ7L!s?'!#PO$Q7L!v%'!#yW'9q!xu&YO2S9rf7!xu<Y!v%%r!v%7e!v%3p!s:/!y#&!t0$s!y#,Y!y#>!sR$tf0Q9s!v%7!t&,8h!s&&7Q8iQ8j!v%3nO3S9uQ7J!{n'lQ7J!{n'lO2S9v!uw&nO2S9wf8!uw<n!uw%w!{n7l!ur-u!s5&!um&!s~$x!um,n!um>!sR$yf0Q9x!{n7!s}$8i!s&%!u_2]O3S9zQ7H!s?'iQ7H!x]'iO2S9{!u_&]O2S9|!+:n$!u_8]!u_%|!xX7i!u_-z!s5&!u_&!s~$}!u_,]!u_>!sR$~f0Q9}!xN7!s}$8j!s&$!#@l-!#@r%1FQ85Q7^O2e!#WV533O3!$Ka%JO1O3S:0!#V35!'k8+!sL'1!sL7!'k:'!sL'2!sL7!'k<'!sL'3!sL7!'k>'!sL'4!sL7!'k@7!#~e&S:5O3S:6!s_7!'kE1!#sd%:7O3S:8!sT4!'kG-!sQ$1S:9O3S::O2S:;O2S:<O2S:=O2S:>O2S:?!#Xx4AO3S:@!s9$8!#k\$!w>%KO!$=r+:A!s\&!wY+Q:A!#HA&!wl+2!z[&AO2S:BfA!z[<A!z[$:B!z[6!xb-!zb':@!s<1!zi&!t4$C!zi,A!zi>!sR$Df0Q:C!zi6!t+0:0!zN$:1Q:?!#:=2HO3S:E!vI07!vI4!#\[&!#wV+:FQ8K!#:L%HO2S:GfB!#:L;!#P~$:G!v:77!v:5!#xz/!#:P'!t4$H!#:P+!#Q4=!sR%If0Q:H!v:7!t+/:1!v:%2Q:>!y]3fO3S:J!v:09!v:4K!v:'!}D'Q:K!y]'9!y]3fO2S:LfC!y]<f!vI%L!vI79!vI5J!s<1!y]&!t4$M!y],f!y]>!sR$Nf0Q:M!vI7!t+/:!#5,$:3Q:=!vI23`O3S:O!vI0;!vI4P!vI'!#4A&Q:P!vI';!vI23`O2S:QfD!vI;3`!vI%Q!vI7;!vI5O!s<1!#Wz%!t4$R!#Wz+`!#Wz=!sR$Sf0Q:R!vI7!t+/:3!vI%4Q:<!yl3XO3S:T!vI0=!vI4U!vI'!#7>&Q:U!vI'=!yl3XO2S:VfE!yl<X!vI%V!vI7=!vI5T!s<1!yl&!t4$W!yl,X!yl>!sR$Xf0Q:W!vI7!t+/:4!vI%6Q:;!vI3SO3S:Y!vI/!#9x4!'}d$!$`Q+:!#VD&:5Q:!#VD&:5!vK+SO2S:[fF!vK<!#M`$:[!vK6:5!vD-Y!s5&!v=&!s~$\!v=,!#M`=!sR%]f0Q:\!v=6!s}%:6!v6%8Q::!||3qO3S:^!v6/!#<O-!+$n%!v-'_!v-'7Q:_!v-'7!|v+qO2S:`fG!|v<q!v-%`!v-77!v--^!s5&!|h&!s~$a!|h,q!|h>!sR$bf0Q:a!v-7!s}$:8!#E23|O3S:c!u}/!#>x'KO1!|]/d!uz'9Q:d!uz'9!y&+|O2S:efH!y&<|!uz%!#o}6:9!uz-c!s5&!y&&!s~$f!y&,|!y&>!sR$gf0Q:f!uz7!s}$::!#EM1Q1G!|Y$!#At$O3!vA32}O3S:h!vA/!$S:$!#3s/i!s\'!$TK&Q:i!#Hq&J!#3s12}O2S:jf0!#>+;}!vJ%j!vJ6!$UT,!vQ+h!s<1!#>+%!t4$k!#>++}!#>+=!sR$lf0Q:k!vX6!tB6!#ED'1IO3!sG1!yx2sO3S:m!v]/86!vV'!v@&80!$9p'!yL3s!v$$!yy%sO!#u540Q80!v$-m!s5&!yS&sO2S:!#TQ+1s!yS>!t8%:!#TN6!t1/!uo'g00TEO3!sB%fn!$|G'1Ff0Q7^O2!yn&Lf1!ym$!se+f2!vU2MO1!sE/3!t'%XbS:oO3g0:LPS:pQ12Q2Og0=@]S:q!#8M%NO1!$&Q4!&Wb/O2O4!$\D'!sl'Q!sg+O!#J;$rg0<iX!$'J+!sq'!&PD0:!vl$tO4!x:+!sx6P!sx%u!td3P!$+71:vO4S:wf0!xy+!tr%!s]%!t9%x!t7-w!t:-uf0O4!yY2!sD,rQ:xO4S:yO2Q:tg0<kDQ:s!$P\1PO1p+01A!$P_,6g0=BN!v7,!uz,O2g0=DC!sA9!yf+:yg0=F:S:z!sB'3S:{eQ:{g0=Gj!v>,!tt$v!$J1-!vJ2Q!vJ3|!$LW$:|fQ!$3|'4Q!$QA':!&e3%:wQ:vO2!%K$'!wd5Q!yG$:|!x2/1Hf7Q7^Q:oO3!wU,f2Q!u?%QO1!#mB-Hf6!sS'!sG,O3!t@<R!za7R!uW3}!t_%!%K3%8!#<{'!sX+!&G,0:~O2S;0!$SV+f1!t[&RO1f2!'wE%!v:%!s='!vA&!s5'Q:}!$F\$W!z-$~Q8XQ8YQ8ZQ!$8M8!&B_$!s2+p+01E!$8P0;0Q1QQ2>O1S;1O2Q1dQ2WQ2j!tB&T!u8/!v;&!s{%!sF+O2!+/d$JeS;!s='!&:\%2g05KES;!#3-&!sC03S;4Q4?Q;4!sj$!sK2!+3z&S;5!sK$5O1!v=,!tp/W!tp6W!w6$;6!v\%;6!s=/O2!%[v'!sg,!t8%7!~+'9!xE'!t<'8@!si&Y!t$%!&K#%;8!s=/!xE'!#I7/XO1!y:2!sX6!$<fs:Q89O7S;9!%9YB8:!$=8GO!%8qK!s+$!$<B+Q2:f!vP$:Q27Q8<Q28f1f!uq&!$<B6;!v>,Q2A!x@+YO1f}O3S;;!z{%Q2Wg0:JF!xi+1S;<!w9,O2g0=I\S;=!s:-1O6!xa&XO1f0O6i2F2E!$RT$Ff0!%^e$;7O1Q8!z#7X!~'0;>!t</S;?!y$&?!s=/Q!#=A$!y`-!$UE%!$J4$8Q29f2O2S;@Q8<O2S;A!%`~%2P!vJ$:!$\E&Q2Wf2!vU/S;BQ;A!sC,3f!%`1,g0=J?!t8%f0n20010!s#$12!s-%0i2G1b!un$Gi2H1a!s1$H!t|&;B!wT$G!s+$Hf0!ux,Y!|y6YO1!$L\+!{#4!$SL$]!%Uf/;C!$a8Z!$``E!#ZR$<!wl+D!$D<&;EQ!$aU/!$TQ98NQ;E!{LLB012@!uu,;:Q2Pf3!x:$!{D5!$NY$!#<%%9!vt,!&A40;F!$NL$!v|%Z!{l1ZO1f~O4!#7f%!#7n$Dg0=JdQ!zN/!#3UZg05YbS;G!v89RO6S;H!$U>B!#3y-w!$S[I!#35&8Vg03d`S;I!{K'J!#3<$f2!{o,jf!#v7,!$Rm;!#@1%!zv,!#=01Y!#EE12!sQ,f1f6!w&'!#7?[!u}-!$h&D!u{0;:Q!$gf6Q!#5P&O4O4i2I3N!#4h%If0O1i2J1n!~H$12100021112E1112J!s\$!#<&9U!~/6U!zE%K!#4~%K!s=/O2g078mS;L!#=<02g079OS;MQ;5g05TaS;N!sH2S;OO2Q!s=+!#<c%2Q1LQ;M!#<~/!+E;11L!#?E$TCS;Pf1O1!#@1%!|/,;FO2S;Q!|],O2S;RQ29n!#5O&20000Q2WQ1dg0=LUS;S!sp%!#yl';T!s}&;F!t$,O2S;U!s}1VO2O3f1!u#0!&Ei&S;WQ!$rp$!t8$!#Bi'!t4+Q;VO2Q29g0=M!s3$1O4!u\/Q;PQ1`O1Q!u4<Q;S!sH%!u0-X!s}$O3e!#:g1W!%L^';!%^Q$!t7%!v[-[!#ML$!u<%!&GM0;Y!{y+[O1O2!#L`3;U!sz/f0!sS/!vi'Y!t6,!st1!#Lt1!v5$;Qg0=MT!xF2O6!sp$<!sJ&=!vT%6!vT4x!vTDx!vT1Z!vT0!|S&K1rn10212G12K!|U6G!s+$K!tL%g0=N7S;[!{L+!t9';O!t9/f!uf$S;\eQ;\!%n6%1l!{j'!#4<$W!#SR$2!%?Z$!s:%!#Dg%!#DBUt!#C{e!$YK'1jO2S;]!%UyL;^!si${!#Cv&;f1!+U%%!%U=/;_!#R4'Y!#K_$JO!%U@2!%q^'!vN%X!vN+XO1O3S;`!#;q$;`!%qm%g0:U1S;aQ!%}p&!#850S;bQ!#H4q!veMVO2S;!%`I&S;dO7S;e!%[Gd!%eq,pO3S;f!$dU'!sa?;f!$^t,E!$bx+!xLFgQ12Q!%vH/d!%Z{/;h!w[&h!+S}48S;i!#}$'Z!xd%O!xd-!|e'OfS;j!x,';bO3S;keQ;kg0=QT!tH-O!#:B$1O!$jC&!%wL&3X!%bI-Q6VQ!%k}4^p+02_!#>#&!#5+%6[Q6\Q6dQ!%h'-2]O!%h'+Q!%g~$hQ6iO:Q6j!%cj-3Y!%cj2!vT$!%dj1Q!%de&3Y!%de0Q!%d`03Z!st8<!v7%2!+cg+2]fB!$an$;lO!+sR2!sA$Q!,-W=!sF%!,-S<!sF%!$at1!sM;!$au&!sF;!$av&!sF;!,,vA!sK%!,,rA!sK%!$ay&O1!sC6!,,HK1!,ES923O1S;mO1S;nO1S;oO1S;p!%3B&S;qQ26!w[&!x8$!wz%5!#4j$3fAQ;l!tb,C!wh0!s>,D!w`0!s>,E!wX7!sE,F!wP0!s>,G!wH0!s>,H!w@5!sC,I!w85!sC,J!w00!s>,K!w'0!,-:5L!sG$!$e\';r!x45!sI%!,,x?!sI%!,,t?!sI%!$eb&!sF;!$ec&!sF;!,+i;!sE%!$ee&!yd1!y^0!y#%L!y#+dp+03c!y#%bO3f9Q;r!s},M!ur3!sA,N!uj3!sA,O!ub0!s>,P!uZ0!s>,Q!uR2!s@,R!uM0!x-6SQ!$:40n!#<~$s!v_5!sP%!$:8+n!}j9!sM%!$:9+!sM@!$::+!sM@!$:;+!sM@!$:<8n!x;&!s]<!$::2!sW%!y73!sR%!$:8/!,4z$!#4%3!yE6S!yE+kp+03j!yE%iO3fQQ;s!t3,T!w&2o!}\1U!vz140!sE1V!vr141!sE1W!vj142!sE1X!vb=4!%l&+!sU+Y!vZ74!%mY$!sM-Z!vU445!vU%Q26f[!#;3%t!%r53f\Q!#|?$!%PH/!sj+8!#~Y-f!%^%%!sZ$O!%q{%;uQ72!sl,!#K/';u!sl,7!tX&!tC+]!t|$!%ql<49!#Lb-f!%]}%!s]$!%qd&;vQ72!so,!tF,v!so0!+^s$!tI-^!tx$!%qZB4:!wP'!tQ&!%^6%!se$O!%qR%;wQ72!sw,!tQ,w!sw69!xI+!tY+_!s`$!%qH64;!w<-!%^:%!sU$O!%q@%;xQ72!sg,!tI,x!sg&:!w71`!vF$!%q664<!t9-!%]~%!sU$!%q-&;yQ72!sg,!t9,y!sg&;!t91a!tc$!%p|64=!t9-!%]r%!sU$O!%pt%;zQ72!sg,!t9,z!sg&<!t91bQ7^!%pj84>!t9-!%]c%!sU$O!%pb%;{Q72!sg,!t9,{!sg&=!t91c!tc$!%pX64?!t9-!%]U%!sU$O!%pP%;|Q72!sg,!t9,|!sg&>!t91d!sP$@O3Q7:f!%],%!s;$O!%p$%;}Q72!sM,!sw,}!%o{0fe!uU$IO3Q7<f!%\]%!s;$O!%oV%;~Q72!sM,!sp,~!%oQ2ff!xo$HO3Q7>fE!sr&f!y>&HO2S<0Q72!sM,!sr+<0!%o%0fg!u/${O3Q7@fG!sp&g!uV&{O2S<1Q72!sM,!sp,1!%nY0fh!sI$WO3Q7BfI!sp&h!sp&WO2S<2Q72!sM,!sp,!$wU&!ss-i!sL$>O3Q7DfK!ss&i!ss&>O2S<3Q72!sM,!ss,!#?[+!ss+j!sL$!%mV'7FfM!sx&j!sx&!$|~'<4Q72!sW2!t&,4!%m30fk!sN$]O3Q7HfO!sz&k!sz&]O2S<5Q72!sM,!sp,5!%lc0fl!sI$nO3Q7JfQ!sp&l!sp&nO2S<6Q72!sM,!sp,6!%l;0fm!sI$YO3Q7LfS!sp&m!sp&YO2S<7Q72!sM,!sp,7!#GJ,!su+nQ7^!%ka$7OfU!su&n!zt&LO2S<8Q72!sM,!su,8!#H^,!su+o!tE$?O3Q7Qf!&+'%!s;$O!%jk%<9Q72!sM,!su,9!%jf0fpQ!$ep$3Q7Tf!&'8%!s;$!%j;&<:Q72!sM,!sp,:!%j60fq!t;$\O3Q7Vf!&&M%!s;$O!%id%<;Q72!sM,!sp,;!%i_7fr!sP$zO3Q7Xf!&%y%!s;$O!%i<%<<Q72!sM,!sw,<!%i70fs!sI$TO3Q7Zf!&%F%!s;$O!%hl%<=Q72!sM,!sp,=!%hg0ftQ7^Q5!#={1:zp+04P!#61,!%y$%!sU$O2Q5qO2S<>Q72!sg,!t2,>!sg&O!uu1u!xz$!%iu64Q!t9-r!t9&u!yc&}O2S<?Q72!sg,!t9,?!sg&!tz$Q!%ic$;qfJ!%[E$4Np+04Mp+04L!%c=6!%iN=!%cI,!,Dh'<!,kW?S<A!%c++<A!%c+%=S@Q!%h^-2}O1S<B!%b_+<B!%c+$<C!sK$j!#j}'!%hS'!#\s'!sM$Dg0=Slg0=U[g0=W!ut$!$Sx&!w=%QO!%c06;q!%c0'K!%b>5;Sg06Z@S<EQ2Qf0Q2!~q$FQ2Q!t_+!,b-$O1!%he-4O!w,$O5!w/$!#iv'!%b`4!#VD,<GfJ!tA%Q!t<$!u,-!tD%H!#tq,1Q;S!#pm'!sJ%9O2S<IO1S<!xU7!v$6!yB%!sn/R!sn+KO1S<L!tZ%!%Y'-!zO,Q!#rt&!tL+!#r81!s>'3Q<IO2Q<K!#r[44SO!#r[/;[p+04UO1Q2WQ;Tfp!#JF,;Sf!um&<E!sd&!'Me0<MO1O3i2L2EHpB112L!#qo04!'Nn&S<N!t>8X!t>%g071HS<O!t39Pg071jS<QQ2;!sH7Q!$6S,!sE+O2Q<MO3S<R!u3,!'HN0<SQ1LQ!s|/!$,V0<T!t#5!$,a$<U!x7,!#sT$Sf1O1O3f1!ss,!#j70<V!%acbQ8OQ6p!%MzB!tf%!u''!tN'3!%af'!u-3!s-$!#qZ&Df0O1!uk5!$6P$<WQ!$,V<!uA%!%Z4+!%ZJ?1Q6]O4O4!$-2-O4S<X!#m<C!v@B!$,u'!#<L$Y!vK'!&Z}^<Y!%YB0<Z!%LeIp!s^0!$'-D!s[$y!#:+%!|D'[!x?229O3!$&n4!#;n'[!$&:%3!x\<x!x\2n200212G!#wx%11000!s'$i2M2b!yL%M!s+$G!s[$L!s+$E!#{I&<NO1!~78Z!#3O%<PQ<RQ!|y+<TQ!|K0x!|K1<V!$+=9!y2b<YQ8>!|L-!$00B!$0n8<ZO6!%_'Y!#smE!zm,!%p3O!~t/O8!$2,Q!&kE$!#6F'<[Q!$27'<\Q27Q;@f3O2S<]!wz&29!#3Z+!zF2!$2<<4[O!$2<24!$%B/O!$2<'!{$'fxO5!{&4x!#4`:<W!%]WdO!&\5E!uz+29!#6Q7x!|sS!|m:J!s[$!$%]9fl!%p;%!$%a&<Hg0;PnS<^!#>C-!$ep$2Q5tQ5uQ5v!&nM3{O1S<_O2S<`Q60O3S<aQ62O!}2+O3!#83O!s667O4!&n60O4!}|c!%\z';1O2S<b!#80J!$H%^!}O+!t6/!$$>d!#E7$!&eS'7S<d!%iXJ!xI&28f1!v#$!$I/-2O2S<e!s:%;@!%hc%YO!$<v<9!$Rs34!$SM2<f!yp&RO1fnfo!$@n+O6!#LX%<G!&,L47nQ<J!&13&<gp!#LtP!&131!&1033d!#Lc2h!#Lv2!sA,i!#L~,i!&05%dQ7xQ<CQ7lg0=Y9g0=Zhg0=\Wp!#L6I<G!#L6<1sQ7o!&/e7<L!v1+j!#L%?g04PIS<k!#{l3RQ;oO1S<l!uV,m!&1j6Q1d!u6/!$6X'<nO4Q<gO3S<o!w[X!#QT-!ws12=!wJ;!s$1S<p!wX-p!wX&!&5Y,5qO1S<q!#QS,q!#Q+%rQ!&;6+zO1S<sQ2O!sN&!s2$!sN&tg0=^Fg0=`5g0=ad!xD/!{M%!xD:m!xD=3r!&5S'2O!&y`$!&5:5!w@/R!w@1uO4Q<jO3S<v!xjCZZS<w!#Qr2!xb/x!xb5!tn$!uT-2OO2S<yO4Q<oO3S<z!x]L!}-2!xc5!s/'2LO1S<{O1!s$GS<|!xe-|!#W?&cSS<}!&:x,SO1S<~!xj-~!xB%=0Q7xQ=0g0=d?g0=eng0=g]!xH0=!xH>x!}f>XQ2WQ<uf0!x@7!vv/R!vv&O4Q<vO3S=1!#W#@!}w6!}z%nO1S=2O1S=3!v>'!}|6!tf%n!uO,O2S=4O4Q<zO3S=5p!#6T_R!xL1<Q!,oF-!s$?S=6!x8,=6!x8&8VHS=7Q7xQ<rQ7_Q<sQ1QQ3`O1S=8!}Z,=8!x>&9g0=iLg0=k;g0=lj!x8%!#ZQ4!v@,S=:fJQ1sQ4<Q2QQ<yQ2YO2!sx$S=;!,ef&7!vJ-<Q!vC5!$Iz$=;Q=<g08\aS==!~r1!$CZ~!$CZGQQ2CO1S=>O2S=?!#>c+=@!#PVG!$Cb/=>O!$=|1!#uM'RO1p+02C!$nm,4Q!&HS$!w/$!#504=<O4Q=5O3S=A!z:FR!y}4!zL2!s5$!-6b$!s$AS=B!z0-B!#=['=0Q=0Q<Cg0=nYg0>0Hg0>2!uT$!#=[F=:!~s@!&E5$!$MD$<u!}<&R!yp%C!&Ar%!#8O6!zG/!sU$!sL6XQ=CO4Q=1O3O3S=D!#cOP!|#%2O1S=E!vB,FfJ!u,0=4!ut,O2O2S=GflQ!x%5!{x&GQ!$mt04!$s9/!#43-!s}/S=Hg06;0Q=H!&/{+!#KEA!s%$<_O1S=IO1S=JO1S=KO2S=L!sR&<`Q5~O3S=MO3!#K`$!ss8=JO2S=N!s:1IO2S=OQ6!vy$!#LE1!#LG4!#L7?4!s656Q12f4O2S=P!%'q$!#]y34!s6;!sa$3O2S=Qf4!#M0-!#M4G!$m8_!$eO$sO2S=R!#L@5!#_YV!#_S$nO2S=SQ6IQ!#NOb;E!$M+ADQ6IQ=S!u5M!vP:!&9oA=RQ8>Q!&-#'!#O_D!vEA!#7y$e!#7y%TO2!$O}/;DO3S=U!#V{'!tg@UQ8>Q!#8_,!#[9$!#PEHi2N4__x!#3W$Ni2O4__x4!s4$O!#[]/1!$o}-!$uj$!$n{$Q28f4!#Q%'!$p+$!{3$VQ28f3f!,m5$27f7Q2;f5!'y:0=TQ1df4f5O2S=!'bm%=W!#:<2!#\A<!&;F$N!s+$O!#\S-!+cG&!#6g$Q<f!s5,!#HT,!#5+-R!#5+5!sc$flfnfop+027O9!#;Y,!#el$lQ=GO3eQ!#Hf$=F!#C56flO4Q=AO3S=Xp!#H<P<!#;r6!#B}-^O1!s$GS=Y!#;p,Y!#RM-!#H2+nO1S=Z!#H2+=Z!sN&xg0>3fg0>5Ug0>7Dp+04KQ=XQ16!#|/&!'P/$!#<61F!#<6'L!#M#7f0!#;[/S!#9/$[!#;`8fn!#<D7=[!#<57!$`f$!xI%S!#N//=\!xL&S!#<r8!#IO-S!#IO+!tH6\!#T{7!#wp-!#vW%!#z5,!s$+S=]!#=s&Pp+04O!#=s$!&kh'!uw6mO4Q=DO3Q16g0>93!#G93!#>3'!w6:Q1iQ!v}&=]O3S=^!tM,!tK$!zM:!z52!#CJ,3!&co?S=_!z4-_!yd%<C!z4'jQ29!$#/+29!#Ix%`!yd$j!$a|-!wr%!w[,g0>:Wg0><Fg0>>5!|^+FQ=^!zS-!ug$!yx/T!xp%aO2S=b!sI$8!$B\+!sQ1!$p`$=cO2S=!&tI'!sY$!#uH;7!${x/=e!#h8I!#8C$Rg04I5S=f!s4$b!#8Q%gO3S=hQ8OQ=h!#hYA!#7}-S=i!ty&!#s2%d!&kF%hO2!u\%f!uT$jO2S=kQ=kO3!#6T-S=l!#J,'UO1!-iI%!#5R$!~7$b!wt$g04IXS=mQ=bO1O6i2P2zL!sL$PQ;^Q!$gS+4!%44$2E!sk+!wm&!|b5b!~Y8o!}79a!~YDT!~Y1!#S:&T!~YET!~Y@n!~YDT!~Y=!}x$Q7zQ1;!/$Z$=ofmO!%6O$>?dfn!s4$!&Xp&fn!%<@$!x8%7zQ=ofnO2S=pfn!&Xj-hfn!sL+=pQ2jfn!#<[$!'{?%!su'o!su-f1fo!sj1o!sA,Q2jfo!si+!sI&1e!-Dq$=qf2O2S=rQ28f2fpO!%6a$!t1%p!t1/2fpO3O2!&R|/!#I+0g03aeS=s!s1%bN!sK$!w{,tQ5|O3S=uQ60!#I0%S=v!#I3+S=w!}@+!}'/!#D,P!&YjCQ8OQ!%,p+=x!#FP^8Q!#Dng=qO2S=y!%7S/!#InF!u=+O7S=z!&XSP!s+$@!x<08U!#xf%!-=l%!y''3!#my>!#C4$!s+$@f0Q2;fr!%/[$!s0$3hO2frf4f1fqO!tZ%!'ST$!$,f%!zm'p!y},Q2jfp!zm,!z#7Q!'dq'!z'$Q=tQ5}O3!#Pb%{!#O}3!yme!wS@8\!wS0!z?G!'O[$;DQ8]O3!#KQ4=z!#s4P!ve'!|v$|!#;T'2j!&Rc%!~W-=q!sL%}Q<e!%5?59f0!wv%!$,?&!wt,n2!#zx$!#{-0!y?$}!#tO$!/'C$!#dD8<Q1RQ;mO1S=~O1S>0O1S>!#?H+>2fQ!#7025qf!#kI;!#=|1!$6{$>3!#EI9s!sm8>3!#9nCX!#9n/>4!#9n%X!#9nDX!#9n>>4!#9nCX!#9n>O3S!#Ad$Up+04Tp+04S!#r>Z!s22}O1S>6!#D<>!s$/S>7!#DH+>7!#rK'!#gJ$7eQ2M!#KN+2M!sF&!#gd&!t;%!#gd,>!#gd%>9g0>AYg0>CHg0>E!#_R$Q>5!#DC,!w\%Q!#Ku4>2!#Ku'S!wh8!#rD$>8!#rD;5qf4!z7J!%3`$>:!z7:u!xm9:!z7DZ!z71!%?9%!t=%!z7AZ!z7@;!z7DZ!z7C<!#L^&Wp+04!+PI$4U!#L^:5qf3!vjJ!$?3$>=!vj:t!uH9=!vjDY!vj1!%BJ%!t=%!vjAY!vj@>!vjDY!vjAQ16!#ox5!#5l-?fSQ3rQ1eQ2XO1S>@Q>@Q><!wD,!wB$!%70%>@O2!$':%!s_$!uO5>@O4S>AQ><O3S>B!sm3!$Q3P!#3]03e!#3->!s$'S>C!#36,C!#Wf+g!s%$lg0>Ffg0>HUg0>JDp+04TQ>B!#K'+>A!yw65!ywJ[!xo%D!yw:v!xU9D!ywD[!yw1E!yw&[!ywE[!yw@E!ywD[!ywA!yy%!$#R2!y|%0O1S>!'{u'fU!t86!%;X%!t;'\!t;+S>G!ug,!ts+!wb86!wbJ\!vZ%H!wb:w!v@9H!wbD\!wb1I!wb&\!wbE\!wb@I!wb8>G!wN:O3S>Jp+04Yp+04X!}0$!$'%Z!s5-2LO1S>KO1!s$GS>L!}3-L!#Ze%}Q=0Q7gQ=0g0>L3g0>Mbg0>OQ!~w$Q>J!#U85!y25]!y2-M!y2K7!y2J]!x&%N!y2:x!wh9N!y2D]!y21O!y2&]!y2E]!y2@O!y29M!y2<!#8W9!}T+S>PfW!u4,!w?/^!w?-Q!uD/RfyO!$N9&^O1!t_7R!weA8!weJ^!t?%S!we:y!vC9S!weD^!we1!%J|%!t=%!weA^!we@T!we9Q!}q>Up+04!vi$Zp+04Yfw!#LU%!w_$!u=5!w=+O4Q>UO3S>V!sh2!#<[Q!sG7!#HuNW!~X-W!#Hu'7gQ<CQ>9g0>Q@g0>Rog0>T^p+04XQ>V!#`j6!uR'_!uR$!ve5!z]2_!z]-X!~vK9!z7J_!y/%Y!z7:z!xm9Y!z7D_!z71Z!z7&_!z7E_!z7@Z!z79X!z7<!#=V;!xn$!#SO$[O1S>\!xX'fY!t064=f:Q>8!vE9!x>&`!x>I`!x>-]!x>K:!x>J`!w6%^!x>:{!vt9^!x>D!%Yj0>_!x>&`!x>E`!x>@_!x>9]!x>>O3S>`p+04]p+04\p+04[!#>FH!#HF9!s>+5qO1S>aO1!s$IS>b!~q-b!#HX1<rg0>VMg0>X<g0>Ykp+04ZQ>`!#>K84=f;!ywCa!ywIa!yw-c!ywK;!ywJa!xo%d!yw:|!xU9d!ywDa!yw1e!yw&a!ywEa!yw@e!yw9c!yw@!#?39!#3%'S>ff[!w@&4=f<!x#$S>g!#PN$2vQ1df<!uE,Q1Q!#Q3%hO2S>i!t_7g!xf>b!xfIb!xf-j!xfK<!xfJb!w^%k!xf:}!wD9k!xfDb!xf1l!xf&b!xfEb!xf@l!xf9j!#3_Amp+04_p+04^p+04]!#^i%2vf<!$Zf%!}Z$!#yG,!x\%=!x\-!xT%!'e~%>@!%?^+Q1!'U5\!#{T%!+K'1!vW,oO3!s;&!tM%pO3S>qQ8O!sZ&!sf&OQ>p!sP,!tj$!#|;G!uf07o!t3&rQ1dQ2vf0!s6$!ub+!$G'$f=!'V6&Q>gg04Z1S>s!|:$!$gvc!$c/'!#6/%!u6?!$4r%>8O!'FW'!$_@,!~#$!y>6iO4Q>mO3S>t!y$3!#ELD!#EI4<Q3!#9MCS>!'i4,>u!#9E+_Q7eQ!$OH'!s2$!#fb%vQ>vQ<Dg0>[Zg0>]Ig0>_8p+04\Q>t!#fh+!%@$$c!#fj8f!#fj']!|W4A!$%c%Q!#3R2!vK/!{h%>!{h2!sQ84=f>!#;+Bd!#5DHd!#5D,w!#5DJ>!#5DId!|c%x!tw9p+01@!#3}8x!#5GCd!#5G0y!#5G%d!#5GDd!#5G?y!#5G8w!#5G?O3S>z!#h[&ap+04`!#h[$_!#h[:7nQ>n!xJ;=!xJCc!xJIc!xJ-{!xJK=!xJJc!w?%|!#:h9~!v}9|!xGDc!xG1}!xG&c!xGEc!xG@}!xG9{!xGB!#@R6!#@U$[O1S>~!#3}'?0f]!~H%!#3-%!z`$!%0&'?1Q;j!s='>z!y?,!y=$Q;aQ?1Q;gQ!%oA+4e!$4R$Z!%oA2!so-?!&Qi$]Q1cQ!tO$!uo3A!sS,O4Q>zO3S?2!tK3!#UWG!s/$!$n}=?3!#6u+?3!#6u'<C!$n}&>`gg0>bVg0>dEp+04^Q?2!#U/6!u&'e!{L:!#6#$?!#6#I?!|[Ce!|[Ie!|[,?4!|[K?!|[Je!y:%5!#6#<A!sp8?5!|^De!|^0?!&E[%!t@%!|^Ae!|^??6!vS8?4!|^B!$D[%4mG!#J63!|Z+f_!vi5Q1df@!u?/!#f16!yP'f!yP=?7!yD@@!yDCf!yDIf!yD-8!yDK@!yDJf!ux%9O2S?:!yG;B!w}99!yGDf!yG1!#~/&f!yGEf!yG@!#~/8?8!yGDO3S?<p+04cp+04bp+04a!$J6<!s2/!s;8!#Wt,2}O1S?=!#5&:!s$3S?>!#5:,>!$QB&Q<CQ=`Q?:g0>f4g0>gcg0>iRp+04`Q?<!$Iv>g!w'%?O2S?!&~n/!sQ5h!wG$2S?A!#?;'!#|\$?@O!t%$?@!z1$Q=mQ?@O1!$:D%Pg01^B!%~J$4cQ3FQ20Q?:Q5{p+03I!$A91g0544S?BQ5~!$:C,~Q5|!$:&%O2S?C!$@y,?D!$:2~1!%A%&!$@v+?EQ8NO7S?F!%95I!+bt'NO3S?GQ6I!$L%+!$?NO!vH+!$EO%!#=r$f!x/$Hf!v8$IQ28!$:K%0O2S?J!x6$df1!$LW-!sP$KO2S?L!$:V6!$[|-!y;+!+$},4g!$Lo%p+02X!&,P'!xz%!$H\$~O2S?M!$?p'@Q?MO3S?NeQ?N!&jv&!$R&,g!&5$&!zM$3S?O!sa'p+01@Q?OO3S?PeQ?!&{t&!$kG1hO!$]A4!zm$!sF,O2S?Q!s}/DQ?QO3S?ReQ?RQ8C!vq$d!{^6i!{^'SQ8A!%7y$?TO2S?UQ1d!{6%O2S?VO!%M:$dQ?S!+r[$?WQ!s<$!+%A+!|j%!x=$>!s4%Q12Q8G!$>3$0O2O!+0#$!+%2&?UQ?Wg01c!&uA$!s%2d!st/!s1:d!sS&!vU$g01d!#Vo$!s1$g!y0$!$}c$O2i2Q1m!s]$Q!s+$JQ?SQ?S!~B'SO2Q?TQ1bQ8HQ!+&_KJQ5{Q1b!w|'bO2O<OBQ?VQ?!'K{&?VO2O<!{C,!~/g!$L&B!$jA$!+nG+?XO7S?Y!~/J!#Z#$hQ6bO3S?Z!$hv+?G!~C$!~:bf!%9k%2JO2S?[O2S?\!yp'L!vb$!s1$J!z6$!}wC!{|&!{1&!,7+$!s2+!}|+[!%9c'4i2R6heq_v!#[;$Ri2S!s6$c!#Yk$Si2T7!s6%s!s7$T!ti':Q?TO!x=%eO9!#9m&!#AW9g!#H%?A!#H%IA!#AcBg!#AcHg!#Ac,!#r%K!#G79@!#AF:C!sV9?!#AFCg!#AF0^!#56%g!#AFDg!#AF?^!#AF8]!#GgH55iQ1cQ1bp+04eQ!$c#4!#6r%_Q?A!#?#+Q1dfB!uD/`p+04[Q=iQ!$_H,i!$_H2!$^z0i!#QN2<!/{L'g01fOS?a!tc$g01h0S?bQ?AO1g01iOS?cQ82Q1bO1Q?`!%_k$iQ1jg057OS?dQ?_!tz-?`O3O6g058oS?e!ud,f!/|U2Q?SQ?cQ5{Q1dfC!yW-2S?fp+03D!$Ut/!s%+!$[;25:WS?g!s1%;@S?!'$E$bO2S?i!$~T/=KO1S?!,??$3S?k!$Tr&NQ60O3!$~H9=NQ<aO3S?l!sE8!tG$Q?iQ=LO3S?mQ?l!so:!sP+!ta%?j!tT%nQ!%#k'S?o!s[4kQ61!sw1?o!%#V-!yt,!%#^5=P!%LQ-!%#033!$~x/5O2S?pf5!$~x0!#9AY?EQ!#8l$q!%W<y8>!%#\&>O2S?!#:2&!+7y:7O6S?s!%#zb!#n>$!tE%!%{;'?t!#mu&bQ?rO3O3S?u!%%L,\O2S?!,&4&!tNaQQ6IQ?t!#<n'w!suD_!t?aH!t?$!u3i!#>&$vQ!,?#'O!s}4o!y8o!#JO-S?x!#sgAhQ8>Q!%RQ-?y!tGX!#@g$!so+S?z!uMR?!,0EA?t!tx2!tuYu!tu0!&o7;!|\98O6!t,G!#Nn+!s$,8!s$/!#CpK!+nA$Oi2U4__x5!s4$U!#D2%B012@S?{!#8{827Q?HQ!#D>$!0#[+f4O2f!&}w%1df4!#OI%5O2S?}!sA,29!s9%~!%,s$2!#Ks%6Wf9!sb+:Q20!sX'!,Z/01df7!#PO-8O2O2S@!+W^%@!%y4$!$ow+dQ@0!#E~$2!/Po1!t<%;f9!sX3f9!t%&:!t%%!%xi$Q2Pf=Q28Q@1Q@!+Y9%!s$%!%/0=!%/BNU!$k:-S@2!#GZ%!#Ol6!,Tt%S@3!uQ%3ZO2Q3}!0c,$!#>K,Z!#H,6p!,_T&dp+02h!&FJ'lp+03mO>!#@V$g05;iS@4Q?SQ8Ag01mnS@5Q1:Q1;Q1?O1O1S@6Q?fO2!t8&tO4eO:!#A4'Q!#A/$fQ?bQ?SO1Q?fO3!0=j5!#@[-g!0>R2Q@3!#@[+D!#@[/@7p+03FQ?{Q!vJ@!,ZY&@8!vJ&W!vJ9W!sV,!vJ+\!vE+mp!,6u&!vE%!&JT$!vJ&Q@4Q@3Q8AQ@5Q@6Q@7!v3%W!v3;gQ?bQ@3O1Q@7O3!0A?5!v3/h!0Bg'Q@8!v+,E!v+1!'Wq$!%BkA?m!#B]+5~!#B{'S@:!sP4n!sP'OQ=M!#CM2!sV5!%Bm'<`!$r',!t1$S@;!t6+<!sg'<!t?6!sN+!#Bh6S@=!%'W7!#Bv0!%B?,f3!#BQ-S@>!#BRB!#B3E!#>6f!#@N%SO2S@!%=l&S@@!#>De@?!#>D4S@A!#?Fft!+IG&KO2S@B!t3%!u5-C!#B`b8>!#B`,@D!#@KB!#?,<!#>XS!#A#E!u{31O2S@EO3S@F!#>$&!sl@@F!#?Cf!xS&F!#G>+;c!|$%G!#?\H!%G%A@G!#?DE!#?BR!#\@2!s%%?|!#\D%VO2S@H!#><%5O2S@I!#<r%6!#>?$3O2S@J!s:+3KO2f7O2S@K!#?Y%!s3$L!#>c56!#>c-7!#5{$M!#>c%M!#>1%S@N!#>f,M!#>f+S@O!sy2f8!xf&!/~U%@P!#?O4P!#9o%1!uM$QO2S@R!#>z':Q28Q@RQ@M!#>zU!%G8C!#;A7!,k[%S@!#g&$Q32O2!&q#%1p!sJ,!&pb+!#:y+p+03op+040p+041O;!#;0,8!#;0,9!#;0$2Q@Q!#;07hQ?bQ@8O1Q@9O3!0VQ-!#;%-i!0W,,Q@!#Wf,F!#;'0Tp+03M!yd3!#8h,!#84~!#84+!#7TD!#6tD!#61D!#5\~!#5\e2tO2S@UO3S@V!#5\HV!#5\mV!#5\+!$EM%[O2S@W!#5g$X!#5ghX!#5g~!#5g2@HQ@IQ@JQ@KQ!#5#$!#4K$!#486!wB%Y!#48%Y!#484Y!#48&!v4$ZO2S@[!#481[!#48~!#482m!}x'\!#6b%u!#484m!#48,^!#436p+042!#48/S!#48,TO2O1Q2uQ@Z!#487iQ?bQ@SO1Q@TO3!0c~0!#4:%mp+04jQ!1CW,Q1q!-&z$4m!u6%]Q@\!#4M+G!#4M0^p+04_!#4M~!#4M~!#4M~!#4M~!#4M81oO2O3S@_!#4JH_!#4Jm_!#4J&!tW%m!,y_'1_O2!#4O$`!#4Oh`!#4O~!#4O^1oO2S@a!#4O%a!#4O4a!~}$m!v1$S@bO2S@c!#4O1c!#4O~!#4O2!&yR%S@d!#zs%p!#4O4n!#4O,_!#4J6p+043!#4O/\!#4O,^O2O1Q1pQ@b!#4O+m!#4O+jQ?bQ@\O1Q@^O3!#44%@]O6!wL,!#p4;OO3!#oW,@e!sP=NO3!#ob3@e!#Sx0!#SoCQ!#Sc-!s2/S@fO4S@g!#5=~!#5=X!#4Q;?z!%jrP!|:%!|$3!#L0$!/5t%1df5!#L,'!#Ka54!#Ka$?}O2S@!'<J%@h!|3+!|0%h!#KT+!%jKN!';Y%!zq&o!zq-`!#<82!+~<%g01lNS@iQ@d!zl,!#;%'H!#;%-O2O1O2S@jeQ@j!uv&!,0?-:!#u-C!#Y8D!-0&DP!xDC!#9;b!$cR'3T!#9;$k!#9;Hk!#9;3!#8|Ek!&+/+1?O1S@lO2S@mO3S@n!#8t/!&NlM!%Oh&!-&N$6Wf!~t$o!zZ&3!zZ%!s:$p!#7b23!uk$S@q!zU&q!zU2qQ@l!zUA!%PB,!'B|/!#5{/5!#5{&iQ3U!sy$S@reQ@rg028MS@s!$BB%m!#7R450!#7R&t!ze,J!#Bh0u!1#`/p+03Mg02:5S@vQ@t!#7;,u!#Qv$UQ@lf1f!,1[0!$7cO!$Ax,!#=d:!,6BA!x]%!#=d-!%ZV`?IQ2Pf4!#;9'f1!xI$!x-%?LO!$6m=!s+$@!#;u<51!w/%!#VU%U!y5%!sA+!$B>,51!#40,b!xe'!uR$3N!#;B+mQ?bQ@tO1Q@uO3!1+e3!#3o~!#3o~!#3oLP!#3o$w!#3oHw!#3oVwQ!#3\$x!#3\e@oQ!#3A7PO2S@y!#3A%y!#3A1y!#3A\3p+044p+045!#3A/Q!#3A%zeQ@zQ!#3<'o!zq62!~z'{!#3<+L!#3<0|!148/p+03PQ@vQ@{!#37,|!#37$QQ@lf3!#37~!#37Ex!#37~!#37$P!#37i3!#37/Q!#37-3!#3703!#37,d!#37;oQ?bQ@{O1Q@|O3!1982!#GW:=O!#sk+S@}!#F}&}!&89=@f!$7G67O4S@~O!&]4`6K!~h$!-BX&!#4=C!~BE!,If%HO2SA0!#rk+K!t0nOQ!#r]&A0!s}h!$9'$!$3|~!$3|$!#6p12yO2SA1O3SA2!#6sGA2!#6sUA2Q@m!vM%!#6p3!#K5X!,Iv$!$/Y&X!#K$$8Q1df!#wD$!s7%;!&6f%!#7I24!un&!sK&A3!#7I0A3!#7IC!#K;<sp!#S7'p+045p+047p+048p+049!#K5&Q@iQ2z!#7^$A4eQA4!#7^'51!#3@5!-9B%SA5!#7^+N!#7^/A6!1E'$p+03SQ@vQA5!#7W+A6!#aN$zQ@lf5!#7W1!#3'7!#S2'<`!#S2/!$`5+A7!#``M!#Q0:EQ8S!|JE!#`8O!#9>9?s!~8H!#^~&A1O3!zt+!#9T/!#\=]!#9d4!{5&7Q?H!#S>,4!$\o$A8!-TH,4!{?%5O2Q2Pf8!#:>+5!{4$!zq%!s8%3!-T\$A!$7$&4!y7%:!#?XD!{/%!s+$O!#:rI5!z>';!#TY%z!#:u-5!#:u%!#\4155!#:~,f!|,-9!#;0851Q?bQA5O1QA6O3!1MU&g01nNSA<!|G&2QA;!|,,O!|,1=!1Nz%p+03WO7!1O;$!t+&2!t+$;O1QA=O3!1OK+!t$+3!uo6!1Pq%SA>!tB,P!tB1?!$b&$p+03Y!tA23!tA$>O1QA?O3!$bR%4p!1QH%54!t?67!s}'@!t?,Q!t?1Ap+01!$4n0!$NW%!$kE3=OO!$kE'AB!sM=N!sM+!#>^7!#]|f!#]ZO!,axP!~QAR!~;0!sSA!$aL%`!#;@+8Q!~mZ!#g~0?|Q!#WE$3O2SACQ28QA8f!w]$D!&4@&8QA9QA:!#:A+:!$al&f3!-\c$2!$Cn$!~=L=f0!#_w0!z&1!19{%SAE!tB,E!~?&9O!$%x&!sS,!~'+ip+04:p+04;!#;2&O5!'r^155!'sT9!|%%4!|%$@O1QAAO3O2g05=I!s`'!tU$dfR!$\`,AF!vn0!#:6-g!#:6]Q!#:6E!zwO?x!yCf!#8x$3O2QACQAD!x-&A:!xhS!#7F&9!#7F-!s:,!x=+j!x8$p+04<!x='!t^,!#>q:!$x$$0O!&31]!$l$-!x$:!#X&+?!&7ER!#OS+\!#i,%!#:y$6!#~p%!&7<$!#hI+!vt@!$k]65!17y$!vn::!#O7'6g05?2!#8d+5!{a$EO1!#80%AFO2O3QAEQAFO4!sK&6Q?b!}i6!'c@&1!#8l+S!#i,/3Q1DQ19Q@6O1!uB%Q17!#~_'!}I%1jQ?d!$fs-5;!u@-;!$fm$U!s}-3O6SAGg0>kA!$48$f1!sn9<!sn-<!sn%V!sn/!sS%g0>lkSAH!sX+SAIf!wt$3!+eh'!+;=$>n[SAJQ;N!sz&>!${~$g0>o9!tD,>!wX+!1't$2g0?0gSAKQ!wQ$1W!%G$,1SAL!u%0!sy%3SAM!+6:0SA!#KQ$8!}H$Q!+6k&Nf!uV'?!u0%OQ1dfY!#4X-P!t-0?O1f2O3SAQ!+7B2AO2SAR!'NF%!s3$S!%C=+!u|%j!tQ,!sP$!tT&!v1/!t-%2QAJg02=]SATQ!,o1&!tq%Q<E!sQ-!$T=%Q!v;+X!v;/Q!tt8!td+;Lf!w0/!'M8+!s=03Q;N!sN1SAUO2QAO!'MH-f!'rN%5@!#3<$!w-0f!yQ$\!vt/V!vt0BO1f5O3SAW!t~6!vG9!sY%2SAXQAJQ!vE/B!vE1BO!+7Y&!vF/[!vF1!tF7!+AQ+f4!sr&A!#M\$Y!'&:-!t/%!{S$!ul,df^!ud/Z!y$&[!uB9D!{n%!u?3!0ju$A\!uB,D!uB+SA]!uE/]!{z1^!v|0!t,%3!uY8i2V2H!1h1$V!y,$2!#?I+!vm/2;!vm4!u{$LQ1`!s+$!{<%!uW0f0Q!tt%!t]4!uW-3!z`=Gg09DG!tX,!0nb$<Q!tm0C!tm1C!$y;%!vg0!0o&$3QA\!'Q}&!sg-E!sg1!0a<%!#31-dfa!x;/_!zT51`QAJf1!wo,G!vD&SA`!z61`!wo1a!v80G!v8+G!v8<f1!u40F!v2%O!tF4b!'T]%!s>1Q28Q1j!t3-2QA`O3SAc!u2,H!sj+d!'UL+!sA%I!sA+e!sp0I!v8%f!vS0e!vS/g!{h&h!vV5Q1`!+[S$!vD,d!%La,AiO1SA!$zt/5K!vG+K!}H%k!vJ<!u1'J!u1+!,Ka&2QQAi!te&!+ur+!u3&f!u3,!sI&nQ!#7w3!s]/An!+Jt,!&W;&!uB%!&V3,e!s8$!&WA/!s8%!sG+!ux+!&OX+!t-&Q2Q!sC&e!%5},!u`&d!t?,e!t?/!1f]%!t?'!sG$f!sG/g!s8$!#7Y/dfh!ut2!tI,g!tI4SAof0!t$&h!t$/!sV$!'o~'p+0!#;F-2QQ7o!t&2k!xd/!&RQ$SAqO3i2W3c0s!vz$WSAr!%3y%!s^+!'eC,SAs!te%2fk!+dC$X1B!s_$Xi2Y1A!s1$Y!%6,$!+b&'10!+Vf$000i2Z2H!+i>$Z!&T@/!ve%!vt+!wO+2!&P\0!sO%f!v|,!sO&f!sO&Q!vK%!sO'!vK-!sO&i!sO'!zb&!uW&!v&%tQArQ1!%i,\!#^n%v!$==%>o!&Su$3!%hg+!%@u'8]O3SAuQ>oO3SA!$wX'!#H~?!xL,1dQ8@Q2v!y]'!u6&w!#^,$2j!#AY%!#Dz-!#Hr$f0!xw$!%hz'!su+AsQ!se'At!#EZ/!+uL$1dQAp!sI$SA!+zR,AS!y=,l!zy2SAy!~-3q!s`+f0Q!sE-!z/%Aq!zl%Ax!sf$g0?2TQAp!u[/3O6!uX%!{6%!u[1f0!%Gs%Z!z[%!zV%!zQC!zK,!&Vo'1!&Vo0QQAm!t`'39!#5'$!%lDC!'ZW9!yV@8]!'`706!x~;!~C'AQ29O3!'Xx'!%la/Ajg0?3ZSAzQAi!+XU,!#8q9Q1!#<8%jQ!#8<9ei2[2H!%BY$[!'eu'j!#8N+O2SA{!+lNC!s+/!vR%f1Q;C!'eZ0!&ox/A|!#vL_;]Q!$j<+YO2SA}!#tNJ!#XX8!-3oBA}Q6!->j88N!#TDI!#j63!w1$f0O2Q?\f4!#T'9!#hh+!#:r-!#=o-L!#=o'LO1O3!#9Y'~!#T]4!0cG$!s2+f1p+03=!'^J1!yc<x!ycC!y],!']%-1!']%:i2\2H!}b%\!z:%;!#C$+!#Eh%bQAcQ!#B3'AeQ!#Ag'!tu9x!#AM&!tt<f1QAl!{8=!zWbA}Q8>!'`z,!zLY!#:0@pQ6IQ!{W,!+u+0!zL];f0!w;%?I!zLF!yu%!ya+!$'[-LO1f5!yp0SB0!w|A!#4XE!#4R,A{Q!swE!zls!zf,!sUH!#Q`+!1=n'!#Mj$g0?5L!s7-1!#:s%Vf5f0f4O7i2]2Ej!s:$]!'oo&AYO1Q;!s]'!#Tv%!'|i+!s=/3QAX!+pw$!t2+f6O!+pv0!s@%DO1f7!#FD/!#3\,FO1f9O3SB!#?o%B!#N|/f1!#T#2!#Mk%E!}x-!#S|%B3!#Km-_!#EO,B4O1SB5QB1!#VI?!sy&EO1f8O3SB6!#eq5={!#}N2B7!#:DE!s6+]!'go0!%BR/!s[58L!'h<cA}Q!-Sz'>KO2SB8!#3:I!#?lVB8Q8O!#3:+!'so,!#37K!#g{38T!#C}%2f!w6$9!#@B+4!#gpC!z28GO1f:O3SB:!#D4$!~75!z0/!#T9'!~F$aQB:!y\9:!sV,f1f!$>Q'!uE$!'y`'B6O!-\w&B2!#PO'!{[1Q1xQ!{3$!zq=!#3[$!'po21!+sN:i2^3N!~J&^!s[K!2?[-!#b;$p+03Q!#D;'!u$,UQ1df!&MH,SB;Q!#fc3B<!w3+AN!u='!#ht&5E\SB=!t=0!vl&>O1QALO4f1O3g0?5n!sK:f!sM$5!tl/B<g0?7`Q1bO1SB>O!xv-!t:>KQ2j!#i,2!sF,O3!#[k-!te%QB>O!-3},2Q!#kr2>!#AE,>O1QB;f1O4Q!ta1!#kk$!#jB%!sy'!#7X$!s+$2O9i2_2Hq!s4$_i2`2M!s2%`Q17QAG!#n9+!#mI&AIO6!|&-`f0f1fBO2!sP5!tQ/;!uR$6QAz!#6I%U!#6I-?O!#6+&!vH5!1zN'5<!vH3!wV$?!#81%@!vK,4>!s_'B@O3SBAeQBAQ;2p+0!38_%!#O{$!,BS&!s>13SBB!|d$B!sK4W!sK/C!sK$CO1!+k:EvO1SBDO1SBEO1SB!&]n+BGQ26fxQ!%]?3QAP!%[F5!%_o%5?!%_o<AP!%_c?Y!%_cA!t%<!%_c05?O!%_c'B!$^x-!%_c?!&Vx6!%zH5!#qR%BI!tw9p+01!'Fk6sQBI!%_}B!u-$!#3Z,J!%_}$!t@%!%_}?!uh%!%_}:BJ!vS8BH!%zEEO2f5!|2%!s,$:!/}j+p!#r?/3SBK!#bH/Y!#_d-Z!s8$O3O2SBL!#]4/Y!sJ,!}3&Y!#6%%O2SB!#r-&!#p/+3fY!t2,Z!t2/[!s8$!s^%N!$#J;=uQ!'3J,4O!'\BI9!#@T1!#Sx,!$KC`!#So$gO2SBO!+22/SBP!#SxZ!';lGBO!#Sx4!s]F!tn-Q!#@nZ!wv%!+@4,SBR!-k6-!#zs$BS!xI+!,?=+3!$&$D!y0$\!y0$!s0$f]f3f1!#@'/\!#d|3Z!y],!zE&Z!zE-T!#ZFI!yL&!s<1;C!#Z>/BU!+A50!yaO!y%\!#_/@\Q6I!x~,!#RUj7NQ27Q=|f2O2!#Y{Jf!#y1+!x{']!wV&\!wV&!xB%!x@8!':b9!#3e&!t$+g05L>SBVQ1xQ1cQBGfz!#;&51df[!#74-W!#;9=A!#;9<BW!&R0$BX!#;<:[!#;<BA!#;<HA!#;<,Y!#;<J[!#;<I!1tW$BZ!#;<<]!#9r8Z!#;<CA!#;<0[!#;<%A!#;<DA!#;<?[!#;<8Y!&6[FB\f!t0$!tX$<!&6X?!&DK?!0$A4!s$5SB]!&6A+B]!&T/$B^g05NDSB_!+ZZ+!'Z#+e!xW$!sN$`Q!+/z$3qO1SB!3Rp$UO1SB!&gh&BaQB!&gh$SBcg0?9CSBdg0?;2SBeg0?<aSBfp+05;QB\!&7>+2vQAV!zy&gQ!#7\%LQ;PQ;N!#]f%SBhO1Q1x!&\s+LQ!#k5%LQ;Pf0!sD&!s8%f1Q1`O3SBi!$8J&!s<$0!s<$!s[,1!sy+1000SBjQBi!sD,2!sD0g05U>f0O1!,YB8!td$GQ1LQB!$,'$Gf0Q;N!{>$df!%}+,!u]&k!$&J%!$@w&!tD&N!#ou$SBl!ty%B9!u7-2!sC$3SBm!sU,!/~Z$Bn!sU$!u>'oQB9!sI,3f2O2SBp!sI-g05U`!,[a>!uE$!&/o%SB!#r|$2QBo!uQ$Q!s+$JSBrf0!x&$Z!uK&sQ!$mH$!$Mv%CQ!$N#;u!$N#5SBt!#AY-!+&+CBQ!#?3H!&av%!+Sd'Bu!#9[B!}u$!+\;&!x0%1!x04vQ!+S//!&ac$_f4!%}m'!'Lf$\!s6&\Q2QQBgQ2YO2g05V@SBwQ!{T%!$E18hQ!&d4&Bx!'QL+!#D{$!vH^!$d|[>qO!$PIF>q!%qw2By!w6J!$6>'B!1YU%Bv!$bv2!w+%]f2O!,uR,!s0$P!#3X&!#;}9B!#:w9Bg!#;r:\!#;rBB!#;rHB!#;r,z!#;rJ\!#;rIB!#:g${!#;r<^!#:P8{!#;rCB!#;r0|!#;r%B!#;rDB!#;r?|!wN9z!#;rCSB}!#9&,!$$l&\!#Wo,!#XP$~Q12Q8!#Zw$!$Dq'!#vA%1!$0V,8@!#^s%9O3SC0i2a2c!#5P$a!$08&9!#IO&3O6!#YE%!#kQ$!#^H&!s:+!sl&1Q;!#k`,!,Kc$!,u&'!s>03SC2Q4?QC2O1!sK5E!sK+3!sK$3!#YU;RQ!#Y=,C4!/^F$1@!yj5Q1df`!x@-C!&Wc6!|='F!#E<<C5!#YO?`!|ECF!|EIF!|E,C6!|EK`!|EJF!ux%7!|E=!'n66sQC7!|EDF!|E0C!,xj%!t@%!|EAF!|E?C8!vS8C6!#YOGSC9f<!}Q%5p+05A!0X>,!tK,!z/%:QBVQ1`Q1cQC4p+01!w/6QA_!yS>G!#_|=_!yS@a!ySCG!ySIG!yS-;!ySKa!ySJG!xH%<!yS=c!x19<!ySDG!yS1!,zV%!t@%!ySAG!yS@=!yS9;!#KfFC>f!tS$C!yV$!#KfH!s%8!sG-!,#B@!s$1SC?!#Kz+C?!#J}$C@g0?>PSCA!+TY%!+-1%WO1SC!,#V,C!,#V%CCQ7_Q!#Kz$3JO1SCD!#Kz+CD!sK&Eg0??BSCFg0?A1SCGg0?B`SCH!|B$QC>!&z',!w<$H!#9I+LQ;NQ!,#%$70p+01CQ1zO!$|H&SCI!#HN%!#:3-O!sc02Q!s|&IO!&+o%<FO2SCJ!s`5!tL8f!/d`$O!sb$SCKO2SCL!tDD!tA+f0O2SCM!sW/BqQBr!&EO&!$L3$!sc%2Q!#}0,!$chD=x!#EW'=x!%90O8TQBS!#_i4f0Q1!$Ny&JO1f!zf$N!#HG0QCKQBw!u$&!$D$>!#cxP:!/I20<d!#F\F27Q2:!/HM%!+MK+!y1'O!#F^0Q1Op!34Z%!#Fb%SCPO6!y6,H!y6&SCQQBw!x{1!u_Vt!uCR6{Q!u%4!y8+p!00d$!u0,RO6!{w&B!,7]$CSfj!s:-2HO2SCTfz!#I?'!|u&!#9S9H!#9S<1dfb!#Nf1!#9_:b!#9_BH!#9_HH!#9_,U!#9_Jb!#9_IH!#8T$V!#9_<d!#8=8V!#9_CH!#9_0!,xZ%!t@%!#9_@H!#9_?W!#9_8U!#ISDC!+><,!~]&!z+$!$'?'Bh!#[X$!~U,!/-i$C!1ER$!#{r%!46J&!3{V0!sD&3]!s`'!yb%JO1O3O2!,Y&&5JO!$+@2!s>+!#5j'!$7#'I!#IV'!$6P0!s>&3!#6[/!sP$O2QCYQ!$7&4K!sX'!uh2;NQ!$y&$2SCZ!#]G%O2SC[!ucNM!uc+M!uc2M!uc:!sN$!$6u1L!#DL'\!#M1%!sR,!$UL$!$0S'C\!-3A'!#X&45}!+&H,!&8]+!#[K,C]!#oV78L!$Jd/2!#o/L!$6$V;D!$7>+1UO2SC!0^''C_!,'#DC_!$6Xh!,%_'C`QBS!$6OK!yV+!yK$!+~i$2SCa!yLNN!yL+N!yL2N!yL:!sN$!#='+NO1f1f7!#pG/!,#Y60!$537!#S\$IO1!/15-!{|-!sF+!#dt$!~u/!2@R%2SCbO1SCc!~x+4EQ!0|K$!u^/I!u^+I!u^'SCd!sq,!ua8!sQ$!$02%g0?DOSCe!%xB$5IO!~d-O3SCfeQCfp+05:!#TG%D!#8^4Q1dfd!#74-!'Lt6A!#4a,!#;E9Cg!#;9?d!#;9BJ!#;9HJ!#;9,h!#;9Jd!#;9I!$Vl$Ci!#;9<f!#9o8i!#;9CJ!#;90!-W;%!t@%!#;9@J!#;9?j!#;98h!#MrGkO2SClf@Q!/`I$C!,WS$SCmQ!/%@-!s=$!/`I,Cn!sE7!/`I'Co!sE7!/`I2Cp!sL7!/`I'Cq!sE7!/`I'Cr!sE7!/`I0Cs!sJ7!/`I0Ct!sJ7!/`I'Cu!sB4!/`I'CvO2SCwO2SCxO2SCyO2SCzO2SC{O2SC|O2SC}!/`I1!sj&!,yk'C~!tM7!/`I-D0!sH7!/`I-D1!sH7!/`I'D2!sE7!/`I'D3!sE7!/`I,D4!sD4!/`I'D5O2SD6O2SD7O2SD8O2SD9!/-O,!#3y$Ck!&cn'3SD:!/`L28~!#H\%D!&d=,D;ft!#6{+!-gV,!ss-2f0QD!/ZJ5!/`:/D:!/`:+Cl!t0/<!0B<$!to2!tC63f0QD!/ZF5!t#&C~eQ87QD0QD9!up6>O3SD=!/`0595!un,>O2SD>fu!ui<!/_}$D>!ud5p!/_}1D=p!/_}-Cl!t+&?!ue0!/`$88f0QD?!u`5!sx,D!/0[$D1QD8!uc6WO3SD@!/_x59:!uc,WO2SDAfv!uc<!/_m$DA!uc9!/_m-D@!/_m/Cl!t+&B!uc0!/_p8=f0QDB!uc9!sx%D!/0+$D2QD7!uc6{O3SDC!/_h29?!u`,{O2SDDfw!u`<!/_`$DD!{'7!/_`,DC!/_`+Cl!s~&E!uZ0!/_c8Bf0QDE!zy7!su$D!//:$D3QD6!uW53HO3SDF!/_[29D!uW+3HO2SDGfx!uW;!/_S%D!/5S6!/_S-DF!/_S+Cl!s~&H!uW/!/_V9Gf0QD!/5=6!su%D!/-H$D4QD5!uW52IO3SDI!/_N49I!uY+2IO2SDJfy!uY;!/_D%D!/_DDDI!/_D-Cl!t&&K!u]/!/_G9Lf0QD!/_<>D4e!z`6@O3SDL!/_?29N!z`,@O2SDMfz!z`<!/_7$D!/5u4!/_70DL!/_7+Cl!s~&N!z`0!/_:8Qf0QDN!x/6!su%D5!/_/0Cm!x?$CnQC}!ug6TO3SDO!/_229S!ug,TO2SDPfk!ug<!/_&$D!/`j4!/_&0DO!/_&+Cl!s~&Q!ug0!/_,8Vf0QD!/7]4!/^z&Cn!s&%87QCoQC|!u[6zO3SDR!/^}29X!u[,zO2SDSfl!u[<!/^u$DS!u[7!/^u,DRQ!/^u'Cl!s~&T!u[0!/^x8[f0QDT!u[7!su$Co!s&%87QCpQC{!u[6\O3SDU!/^p99]!ub,\O2SDVfm!ub<!/^a$D!/8M6!/^a5DU!/^a3Cl!t4&W!up0!/^d8`f0QD!/8E6!s|0Cp!s&%87QCqQCz!uw57SO3SDX!/^\29b!up+7SO2SDYfn!up;!/^T%D!/dK62!/^T,DX!/^T+Cl!s~&Z!ub/!/^W9ef0QD!/dC6!su%Cq!s&%87QCrQCy!xT6?O3SD[!/^O29g!xM,?O2SD\fo!xM<!/^G$D\!u[7!/^G,D[!/^G+Cl!s~&]!x?0!/^J8jf0QD]!u[7!su$Cr!s&%87QCsQCx!#9\5LO3SD^!/^B79l!#9_+LO2SD_fp!#9_;!/^5$D_!}k7!#Ld&!ue+^!s:/!#9e%!t0$`!#9e/!/^88of0QD`!}u7!sz,Cs!s&%87QCtQCw!xL6YO3SDa!/^079q!xQ,YO2SDbfq!xQ<!/]{$Db!uo7e!uo3a!s:/!x[&!t0$c!x[0!/]~8tf0QDc!uo7!sz,Ct!s&%87QCuQCv!uo6nO3SDd!/]v29v!uj,nO2SDefr!uj<!/]n$D!0,a7!/]n,Dd!/]n+Cl!s~&f!u`0!/]q8yf0QD!/<Z6!su%Cu!s&%!uR5]O3SDg!/]i29{!uR,]O2SDhfs!uR<!/]a$D!/i26!/]a-Dg!/]a+Cl!s~&i!uR0!/]d8~f0QD!/i&6!su%Cv!s&$!#?>-!#?D%1FQClQ7^O2!up'!#Yy+1!#SO0!#_6$E!#_65A!#_#>K!$,s=!#_#@e!#_#BK!#_#HK!#_#+D!+,xKe!#_#IK!#Sa$k!#_#<!v;7sQD!+,{C5!0dq0D!+,{%!t@%!#_#@K!#_#>D!+,{8Dj!$4HHDmQ7!-PU%!xO,!#YJ0!sI&6!/7J$!sA7!-LF'!sd=!-LJ'!sI=<O3!xx-!sI8!-LR7!va&2SDn!s\9!-LY1!xS'o!#s9+!sQ+!-L]-!sN$1SDpO!2LX,!$G6$0124!#^W533O3SDq!#uu-SD!#`x636O3SDs!#f4,3SD!#`Y638O3SDu!v|&!sO&v!sO7:O3SDw!w&&!sO&x!sO7<O3SDy!#i',3SDz!sO7>O3SD{!w66J!w6'|O3SD}!sb7@O3SD~!w<0!#hj$E0O3SE1!sW4BO3SE2!wB,J!wB$E3O3SE4O2SE5O2SE6O2SE7O2SE8O2SE!#`98AO3SE:!s<$8!%G9$!{@-!x&&!-uJ%!wn+!#{u'!#881!/g>$!#8h'A!/I}7!x]-!#8I&E:!s<1!#8P%AO2SE;!#8P/!/gK7:Df0QE!#aQ4!#|h/eQD!#C>$DtQE!#`H52HO3SE<!v#/!#5;+!v#&SE=!#8w3E=!#zC/!v=%!#Cl'HO2SE>f|!#Cl;!#Y$$E!#`x5!{U/!vG+<!s<1!#Cp%!t4$!#a$/!/gX8:If0QE!#a$5!s|1D!#@}$DvQE!#a+6fO3SE!/n/09!vG4!/n/'!}A'QE!/n/'9!vG51fO2SEBf}!#?+;!/gS$E!/n279!vG5@!s<1!yh&!t4$C!yh0!/gV7:Nf0QE!/n&7!s|/D!0='$DxQE!#ah53`O3SED!vG0;!vG4!0tk'!#49&QEE!vG';!vG53`O2SEFf~!vG;!/gQ%EF!vG7;!vG5D!s<1!#_x%!t4$G!#_x/!/gT7:Sf0QEG!vG7!s|/Dx!vG%zQE!#bX51XO3SEH!vG/!#:x,!#420!#7-'!#42:X!#420X!#428[!v#5H!s<1!yH&XO2SEI!yH0!/g27:Xf0QEI!#426!s|/Dz!v#%}QE!#c$51SO3SE!/q;/Dn!yA,!,`M&D|QE!/q,&D|!|T/SO2SELp+01A!|W<!#U}$E!/q+6D|!v--J!s5&!v#&!t%$M!v#0!#U}7:]f0QE!/pn6!su%D}!ux$E1QE4!|B6qO3SEN!ux0!1C7+E!#SZ&E0QE!02q&E0!|,/qO2SEPp+01B!|0<!/fc$E!#a&6E!/\/,EN!s5&!{z&!t%$!#a&/!/ff8:bf0QE!#a&6!su%E1!#N#6|O3SER!uo0!1GJ+ES!uo'3QE!'rF&E3!xi/|O2SETp+01C!xi<!/fX$E!0Cw6E3!uo-R!s5&!xi&!t%$U!xi0!/f[7:gf0QE!0Co6!su%E4!/fP2!$-J'JO2f0O!0&1,DqQ34g0?F=SEV!sK,SE!/3?$!sN,sQ37Q!s<4uQ39!s<5wQ3;!s<5yQ3=!s<5!#CQ2!sH%!&'5$!sL,!#C;+!sF'!#GL&!#B}&!s>%1!#G<2eQ1GQEW!#CW$O3!y$62}O3SEXQ!y$-1J!#953!%zD&!sA%JO1QEY!'wi&J!#9542}O2SEZfi!#?w;!/iH$E!#`v40!sw-!yA,X!s<1!#?w%!t4$[!#?w/!/iK7:lf0QE!/t+41!t:7!#F}'!/ei+!sG&fBQ8!&Bd%f@!&BQ&Q2!s9+!&D#'SE\!x'$!%@D&@!'/O/SE]!sD2!'=#+SE^!sw$N!s]&!&E~$SE_!s</!&ZF0SE`!sC0!&ft/SEa!t:3!'RE2SEb!sF0!'Ur2SEcO2SEdO2SEeO2SEfO2SEgO2SEhO2SEiO2fCQ87QE\QEifD!s1$]QEhfM!s1$^QEgfN!s1$_QEffE!s1$`QEefG!s1$aQEdfI!s1$bQEcfOfP!#Y:4Kf@O!#|#$!tz-!%D:4!zE$O6!&~T'f@!'3O75!27u$6f>fL!x1%!s|:1l!}#'!sz<3!sI,O2eg0?GkSEjQEWf@!#[8+!$I4+L!$I-&N!#VG,!$G0%!$Ve;!sJ%f4!$Tv'!sp+CZQCY!sa&e!$>C%J!$kU,L!$>]/!$:F&!$JQ04@O2SEk!sl+!s^$g0?IWSEl!vO,!sD%O9i2b2E!,W&$b!$QU$!s+%OCi2c2L!1u,$c!$Fz':O1Q!%1c'!$dl&!$_#1C@Q!$]L$CCQCEQCFQCGQ!$\QICI!%%:-!#4U%!$Zn,CJ!sF5!sm7L!smBM!%&I/2Q!%$3-Bl!%&H$4?QB9O1SEm!%$2%4?QBmO1!sM'n!%&:-EnQE!%$E&Bp!%&60YA!%#qC!+20%SEo!t\&EnpB1!s>$1!s>$p!$]<8!$Jl,!$]<D!$JH9=xO6SE!&NW+Eq!$]XOC`QBS!$IA'!$I34Q!$]N6CPO6QCQQCRO6Q!$Y#%!$Xr5!$S:$!/=Y+!2D|+!u}%!$uo&SEr!'P1$E!/0k+!&L<%!$G31ErO3SEt!%O|$!sN%!&Lg+!$JL-EtO2SEu!$}?$Eu!2E9%O1!sY,!$vq'!$K<1EuO3SEvO2Q28QEv!2EE&!#>G$!/<#=RQBEO1SE!5\w'SEx!#gk%C!#gk51df!+rU,SEy!#gz=I!#gz<Ey!#gz?c!#gzBI!#gzHI!#gz+E!$~cKc!#gzI!&3+$E!$~c=!#hl8E!$~cDI!#gz/E!$~c&IO!#gzCI!#gz>E!$~c8Ez!%OmH?p+05E!$uA$DO3p+02Rf5f2O2QEs!{`6JO1!|H,J!|H/!&,y,!{i4!sh/K!sh/K!sh3SE}!|7&}!2NJ>!$THFL!t7/L!t73O3SE!2$T%E~!/L>'fQ3\!$[U,3!~[0!+Ks$!sv%!3ZY0F0O3!#h:%Hf2Q3Lp+03g!2L_%!2F;+!se,M!vX4!tI/N!tI&!vk>!tZ/!0&^0F1!vf$F!vY$;QF!'T,$!tl4h!/{E-!vc8LQ!uM%SF!&o8%F!3KM'!t{/O!t{/!wlN!u8/!0'}/SF4!wg&F5!wg%F5!2-7'!u:0i!u:+!y4PLQF!$Wh&F!'{=%F6!xq-12!snL!tx$SF7O3Q12Q6{!#>F$f0!'^l$F7O1SF8g0?KESF9!s;+2!u-4F!/{#%F!3G$&!#?Q&!v@'!-7`012Q5!+Gi$4f7!#7@%Q!/U6$!xF$;!s:,!2U6$!st2R!st3!zf1f0O3SF:!#pL&f4!su&!-?F$1i!{?5!sF+!{2%!t<1S!t<4!z69F:O2SF!3B0%F;!zv/!tR,S!tR%j!z}F!sW+!wk%<!t#&<!{++!tu1T!tu9!s9&!x'&;O1SF=!ws&=!zU/4f!#w=&!0+#%k!xT3!si%!t{@T!#TZ%1SF>!t3&>!y$'!,@L$Exp+01O!#=]8o!#9X,F?!#=]=U!#=]<F?!#=]?o!#=]BU!#=]HU!#=]+F@!#=]Jo!#=]I!-#$$FA!#=];21!sp8FA!#=]CUO!#=]-FB!#=]%U!#=]DU!#=]>FB!vS8F@!$^ZFFCfKp+05Qp+05PQ7!-PCL!%R?1RQ6EO1!s$ESFD!%,?+FD!,Es+iQ>vQ<tg0?M6g0?Neg0?PTp+05OQFC!$zK5!zv%p!vq/E!zv>V!zv>E!zv@p!zvCV!zvIV!zv-F!zvKp!zvJV!ux%G!zv=!yT:G!zvDV!zv1H!zv&V!zvEV!zv@H!zv9F!zvFQ16!,t$3RQ!#K|+p+01!,sh32HQ4=!x|&W!th<!ym%q!uh/I!ym>W!ym>I!ym@q!ymCW!ymIW!ym-J!ymKq!ymJ!0<M$FK!ym=!,l^8FK!ymDW!ym1L!ym&W!ymEW!ym@L!ym9J!#LDF3SFMfMp+05Sp+05R!#5gWR!s>33`O1!s$KSFN!#5v,N!#5v$=7Q7iQ7iQ=9g0?RCg0?T2g0?Uap+05QQFM!#5v5!{U/X!{UBr!wP/O!{U>X!{U>O!{U@r!{UCX!{UI!,{q+SFP!{UKr!{UJ!-#@$FQ!{U=!,xy8FQ!{UD!-#C0FR!{U&!-#CD5!-#C?FR!{U9P!{UH!,109!#[O$DO1SFSO1SFT!z\,Up+01S!ys$<Q2Q!yy,!,v<&SFV!%AN$=8O2SF!5LI&!sK+O2SFX!zj6FV!z[;s!vV/Y!z[>Y!z[>Y!z[@s!z[CY!z[I!,xQ+SFZ!z[Ks!z[J!v[&[!z[=!,uq8F!-MCC5!,{{0F!-MC%5!,{{D5!,{{?F!-MC8FZ!#72I]fOp+05Up+05T!-by%FWQFXQ=!z5-!',f/!s%%!%5$$=vQ=wO3SF^!%}5?5!s<17!+_|-!sC,!sS+?pO4SF_O!-`}/!sw9!s6+!-aV$!t82=Q!t83!s2'O4SF`O4SFa!#jmCd!&E[v8PQ8O!-_E,6SFb!t6C!/@^-!&-wVO!&e~,!$2h$TO2SFcQ6p!+t]'SFd!&%#v!%jZ$F!'}N'?sO7SF!01i+=@O!'|f`!+Y4&!zg6!#qf$2f3f5!&b&,SF!&Y3%f5!%c:$Fg!sN'Q!'sp$!#a8+SFhQ27Q?~f9O2SFi!s3%!-_^$!-_:C!%:C6!+V|5f!0T]$4p+05Z!#[`&1O!#xS%Z!&@D'!s0$!sL+!}X%ZO1f8fCf!2Q'$p+03O!'|;&O2O4!,ig%!#9O&!#8g5XO4QF]O3SFj!~n07!-_+L!#:x01RQ!,4?HSFk!#Bk,k!,RF+!%Wt&2J!%|p,J!sF&ig0?WPg0?Y?g0?Znp+05SQFj!#yk,!#[k$!,R<0FU!,R<&p+01U!v$6!-^z,!vy%!--a$Fl!#6}62HQFl!s=8!#=I'[!#DDAu!#8b-m!#<g=[!#<g=m!#<g?u!#<gB[!#<gH!-/A+SFn!#<gJu!#<gI!w,&o!#<g<!-$j8Fo!#<gC!-2k0Fp!#<g%!-2kD5!-2k?Fp!#<g8n!#<gGO3SFqO3O2fQp+05W!#rB$V!$$Z+!yi4!zS/!-?\9!z7/Z!z7B!&uZ,SFr!z7>Z!z7>r!z7@t!z7CZ!z7I!-A7+SFs!z7Kt!z7J!-D^$Ft!z7=!-6/8Ft!z7D!-Da0F!/$`%5!-DaD5!-Da?Fu!z79s!z7J!,L#$BBSFv!#Z|2!#KL+!#5v<Q32Q!#5e%FqO3SFw!{%&!{#$!%j5<<!#9$5!,v\>SFx!#8g,x!%hh$Fy!#TT&`!+er+!#5w'g0?\]g0?^Lg0?`;p+05Uf_QFw!,F9/32!|Z0!-;-$FzO2SF{!sI$8!#uV+!sQ1!-5M$F|O2SF}!$2u1!%bN2!-htQ!'m9'EO3Q=gO3SF~Q8OQF~!&,D'!$0xK!$@a%d!#:k$31O2Q=jO2SG0QG0O!-h_/!$_y']O1!6/K$!#>t$Q1dQF{!$9,$=mQF{!,HV+!#B@5!#Is,!#Guf!#G/f!#FDD!#ES,;e!#ES~FfQFgQFhQ!#Df01V!#Dft\!#Df3\!#Df'\!#Df'\!#Df'\O1f:fEfHp+023!&dh$!#Df%SG1p+02_!#@V,G1O2!|['!~w4F{!#:-7Fz!#:E@\!#:EAv!#6@,G2!#:E=\!#:E<G!%iy@v!#:EB\!#:EH!-H\,G3!#:EJv!#:EI!#4T$G4!#:E<!->[8G4!#:EC!-H_0G!3'1%5!-H_D5!-H_?G5!vS8G3!#:EI!#n@8!#:E$SO1SG6!#:J-W!y{6!#}T1]O1O3!zc9}!s=9|!s=8!zz+]!zzB!,t6,SG!,`v=!th$!vJ72vQG!,`v@w!zzC]!zzI!-JL,G!,`vK!-Oi8!zz5!#;}$G9!zz=!-?F8G!,`sC5!-JO0G:!zz&!-JOD5!-JO?G:!vS8G8!zzLO3SG;fSp+05Yp+05X!#~6Y!/T\DSG<!#A^+G<!#~+-!#SJ$!-fY%=!0+K'!s7,!sS$g0?ajg0?cYg0?eHp+05WQG;!#858!|b2^!|b<!#At4!-K\$G!-b+72HQG=!s=8!||+^!||Bx!xw/!,}p6A!tV-!xL72vQG>!||@x!||C^!||I!-P1,G?!||K!-S[8!||5!w,&@!||=!-D+8G!,Q%7!||0!-Of0GA!||&!-OfD5!-Of?GA!vS8G?!||N!#pt6RQ!#8r+SGBp!&ng$!yi$!{,2_O1O3SGC!{~,SGD!vt&GCO2SGE!zY6GC!zp8!{`5!-M,$GF!{`;F!s=8!{`+_!{`By!w[/!$,B6A!tV-!w072vQGG!{`@y!{`C!-Q4H5!-Q4,G!&x4K!-WV8!{`5!w,&!&x4<2!-Em8G!&x4D!-Q70G!&x4&!-Q7D5!-Q7?G!&x48GH!#9^OKfUp+05!#YI$!$bZ&vQGC!$mW%!{;-LO!#P0,!vZ%!{q2`!{q%MO2SGN!'\@,1!-?ScbQ6O!'UA$!->|'!3]?%bQ1;!tq%3!-?#V!2uo$!->x$GLO!'Tz,QGM!'Tx'GDQ>sQ!~B,!'QWC!#o6E!07JD!$FA%!wH'!'Q7/!#k\$!#4G&!~_5GEO4QGKO3SGO!xQ0!#k\[2~O!#?4AO1SGP!#?6,P!#kW41QQ1\O1SGQ!#k_+GQ!#k_,g7g0?hfg0?j!u+$YQGO!&4B,w!s+$!#k_0GB!#k_-[!v'6!#k_,!zp2a!zp%RO2SGS!#6a:S!s=9R!s=8!#7h4!-Q^$GT!t,;T!s=8!#7h'a!#7hA!-:4,SGU!#315A!tV-!#3862vQGU!#7h?{!#7hB!-UeH5!-Ue,GV!#7hJ!-[o8!#7h4!w,&W!#7h<!-=,8G!&x76!#7h0!-Uh0GX!#7h%!-UhD5!-Uh?G!&xq8GV!#7hMO3SGYO3O2fWp+05!6SV$5\!#lz=GN!zE9M!s=8!{55!-`f$GZ!{5;Z!s=8!{5+`!{5B!$f7,SG!$/@6A!tV-!v]72vQG[!{5@z!{5C!-dmH5!-dm,G\!{5K!-i>8!{55!w,&]!{5=!-X~8G!&}-6!{51!-dp0G!,r+%5!-dpD5!-dp?G!,r+8G\!{5PQ16Q!#ms2<Q1!$Iq/!#828Q2wQ!#7k%GYO3SG_!{z&!{x$Q!#lm-!,?^,!$Yk0!#8X$`g0?lDg0?n3g0?obp+05[fdQG_!#l{/2w!#9K8b!#9K$aO2SGbO2SG!1u5/1dQ2u!s_'!$[8>c!sm%dO2SGeO2O2!#mL11!'3d;7f1Q=Q!&Bu-!#m\K!#mb'UO3SGfQ=gO3!,kY,tO!'q$/Gf!#C#,!s8$;D!sK&!#BkI!#j3-!uN,!#nD,!#=S%tO2SGgQ=jO2Q?KO!sC$Gg!ve+!0:o$!vC'!#io2f0QG!w0/p,1pO!0Lj'dQGc!#nl'Gc!#nl+!t^-!w4?!$8Z/!$8z4!$9A'F`O!,r`Z!#D}E!/moO@W!&xi+Gh!#pboGh!#or^!w93!$fG,f0f1O2SG!5pe%G!5pe'!#p2$!sP/3f4O2SG!6s]%Gj!$gV'!#p2P!&]w$!#or$b!#or'bO1QGa!yd-f>fKfNO8!yf%SGkp+056QG`QGkO2!#3;&!#4_3Gc!#<-8b!s=9a!s=8!#=54!-j<$G!$3::G!$3:Ab!#=5A|!#90-!$3:>b!#=5=!$3:@|!#=5B!-nCH5!-nC,G!$3:K!-s<8!#=54!w,&!$3:=!-`o8G!$3:D!-nF0G!$3:&!-nFD5!-nF?G!$3:8Gn!#=5O!#=7$!%9Z2!&[h<dO!&[h%GqO!&[hPd!#y`'dO!&R]0d!&Oz2!$pME!sj$SGr!x}%s!#<9'!&\8'cO!&\88!s>&!&\8,!sP'O2QGq!&\85eO!&\85!&[vOg!uq+g!uq'SGt!t,&g!utV!sm&SGuO1SGv!&\I3f!u%&SGw!$#n/!'Rk45}!+S+<!#;V/!#;L/!-/C']!,kf0!s?,!sO+@~!s?:!s6C=Q!%CC'!'Sh^!'l}-3`!|Z$6LO7SGx!$NHYGxO6!$MQ_=S!';B/!sr+8QO!+Z>d!#El%f!%OG'f1f3!$Kp,!$K]'29O3f6!#<1K!&^H<`!~fRh!{s+h!~f2h!{pV!sj'1SGyO3!#=v+h!#=v'hO1f1fQfT!+\-'B0!&e1,Gw!1@4$3\Q3LQ3\!u\6!4Fq$!uWE!$5W'!uODQG!+75&HQ!%+\&GuO!#36,p+04!%^Z,!#3z$aQ!#3<<QGv!'p4:0!'oW;!vJ%cO1fO!t:2!%Ik-!-pB&!#8W/c!%In%!xl-!&aD7c!x]+c!v42c!x]9GeO1SG!&Gl,!%Ys'cO2QGzO3SG{eQG{p+05U!#a\%^Q!#A:4Gs!#AQ7!#OO-GrO2SG|!#B::!$'z8Gr!s~;!#CA1!-x9$G}!t,;!$,@8!#CA'd!#CAA~!#?<-!-sb6A!tV-!#>i62vQG~!#CA?~!#CAB!-|@H5!-|@,H0!#CAJ!-v,8!#CA4!w,%H1!#CA<!-gk8H1!uO8!#CA-!-|@0H!-Zf%5!-|@D5!-|@?H!w79H0!#CAQO3SH3O2SH4fZQ!&cs$H!sh$2SH5Q!%}W-!s=$!&cs,H6!sE7!&cs'H7!sE7!&cs2H8!sL7!&cs'H9!sE7!&cs'H:!sE7!&cs0!7<~$!sJ3!&cs0H<!sJ7!&cs'H=!sB4!&cs'H>O2SH?O2SH@O2SHAO2SHBO2SHCO2SHDO2SHE!&cs1!sj&!&cs'HF!tM7!&cs-HG!sH7!&cs-HH!sH7!&cs'HI!sE7!&cs'HJ!sE7!&cs,HK!sD4!&cs'HLO2SHMO2SHNO2SHOO2SHP!&&`1^QH3Q1!&cs'HQ!&cs;!3CG-HRp+01O!%f@7!sv-2f0QH!2_c4!&cv0HQ!&cv+H!3Es,SHS!%f<%!tr1!tC63f0QH!&P%4!&cv&HFeQ87QHGQHP!us6>O3SHT!&cv>!3CC%HUp+01P!ul<!&cy$H!%n<4!&cy3HT!&cy/H!3E]$SHV!uh0!&cy<H!&P&4!&cy,HG!uf%HQHO!uf6WO3SHW!&cy>!3C6%HXp+01Q!uf<!&c|$HX!uf9!&c|-HW!&c|/H!3EP$SHY!uf0!&c|<HY!uf9!sx%HH!uf%IQHN!uf6{O3SHZ!&c|;!3C2%H[p+01R!uc<!&d#$H!2bE6!&d#-HZ!&d#+H!3E@$SH\!u]0!&d#<H!2b=6!su%HI!uZ%JQHM!uZ53HO3SH]!&d#;!3C$%H^p+01S!uZ;!&d&%H!36Z7!#C<,H]!&d&+H!3E6$SH_!uZ/!&d&=H!36D7!su$HJ!uZ%KQHL!uZ52IO3SH`!&d&=!3Bp%Hap+01T!u\;!&d,%Ha!zu7!&d,/H`!&d,-H!3E-$SHb!u`/!&d,=Hb!zs7!sw&HKe!zi6@O3SHc!&d,;!3Bj%Hdp+01U!zi<!&d0$H!37\4!&d00Hc!&d0+H!3Dx$SHe!zi0!&d0<H!&ON4!&d0&HL!&d00H5!xE%6QHE!uj6TO3SHf!&d0;!3B`%Hgp+01F!uj<!&d3$Hg!%y&6!&d3,Hf!&d3+H!3Dn$SHh!uj0!&d3<Hh!%xt6!su$H6!s&%87QH7QHD!u^6zO3SHi!&d3;!3BV%Hjp+01G!u^<!&d6$H!2f+7!&d6,Hi!&d6+H!3Dd$SHk!u^0!&d6<H!2en7!su$H7!s&%87QH8QHC!u^6\O3SHl!&d6B!3B7%Hmp+01H!ue<!&d9$H!3;?6!&d95Hl!&d93H!3Da$SHn!us0!&d9<H!2ek6!s|0H8!s&%87QH9QHB!uz57SO3SHo!&d9;!3B;%Hpp+01I!us;!&d<%Hp!us7!&d<,Ho!&d<+H!3DI$SHq!ue/!&d<=Hq!ue7!su$H9!s&%87QH:QHA!xZ6?O3SHr!&d<;!3B1%Hsp+01J!xS<!&d?$Hs!u^7!&d?,Hr!&d?+H!3D?$SHt!xE0!&d?<Ht!u^7!su$H:!s&%87QH;QH@!#9q5LO3SHu!&d?@!3Ap%Hvp+01K!#9t;!&dB$Hv!}w7!#M3&!uh+u!s:/!#9z%!t3$w!#9z/!&dB<Hw!~%7!sz,H;!s&%87QH<QH?!xR6YO3SHx!&dB@!3Aa%Hyp+01L!xW<!&dE$Hy!ur7e!ur3x!s:/!xa&!t3$z!xa0!&dE<Hz!ur7!sz,H<!s&%87QH=QH>!ur6nO3SH{!&dE;!3Aa%H|p+01M!um<!&dH$H!3@W6!&dH-H{!&dH+H!3Co$SH}!uc0!&dH<H!3@O6!su%H=!s&%!uU5]O3SH~!&dH;!3AW%I!s3$N!uU<!&dK$I0!xD7!&dK,H~!&dK+H!3Ce$SI1!uU0!&dK<I1!x:7!su$H>!s&$O!&251!&dK$H4Q!&dK-GsQ1!&dD6!/Gh32H!#hoEeO1O3SI2O2O1SI!$]v;!#bq'I2O2SI4!#aj9I4!s=92!s~;!#bq1!/M'$I5!t,;5!s=8!#bq'e!#bq@p+01!/Jo-I!%$}6A!tY-!#^D62vQI6!#bt>!t4%!#bwA!/Q8H5!/Q8,I7!#bwIp!/_J;!#bz4!w6&8!#bz<!/1&8I!$q86!#bz0!/Q;0I!0ub%5!/Q;D5!/Q;?I9!vV8I7!#bzSO2SI:Q!&gn0!{t$!|j0!sI&!&gn6!sA&!&gn+!sd<!&gn+!sI<!&gn+!sI<!&gn8!vo%2SI;!s\9!&gn2!xa&<!#~o+!sQ+!&gn/eO1O1SI=O!&gnD!#`C$33O3SI>!$%7/I?!#a2536O3SI@QGsO3SIA!sH78O3SIB!vu&!sq&C!sO7:O3SI!&Y2&!sO&E!sO7<O3SIF!#m,,3SI!#d#63>O3SIH!w/6d!w/'IO3SI!#c[63@O3SIK!w50!#ll$ILO3SIM!sW4BO3SIN!w;,d!w;%OO3SIPO2SIQO2SIRO2SISO2SITO2SIU!#d,7AO3SI!2_U+!#x;'!ye$!w{&!&gg-!tg$!t_'!#;T1!&gg-^!&gg@d!#@~-IV!s<1!#;l%AO2SIW!#;l/!&gg<I!'1=6!s|0I?eQ87QIAQIU!#Ff5HO3SI!&Nn/I3!ux2Gs!uq;!&g/%!#G4'H!uq8Gs!uj-X!s5&!#FY%HO2SI!#aJ/!&g'=I!#aJ5!su&IA!u\%CQIT!x]6fO3SIZ!u\/!#42,!uc%SI[!s_&!|V+QI[!&f|/!xs%!xW+fO2SI\p+01X!#A`;!&g#$I!'1p6!}e-!v<+Z!s<1!y$&!t7$]!y$0!&g#<I!'1~6!s|0IC!vJ%EQIS!vJ53`O3SI!3EQ/!#73,!vJ'!3EI&!#3Q'QI_!&g#/!vJ13`O2SI`p+01Y!vJ;!&g&%I!3E]6!#4`,!vJ+^!s<1!#bx%!t7$a!#bx/!&g&<I!3Ec6!s|0IE!vJ%GQIR!yn6XO3SI!1#}/!#:4,!#3M0!#6I'!#3M:X!#3M0!&g&>!v#1b!s<1!yK&XO2SIc!yK0!&g&<I!'2n6!s|0I!#mx$IJQIQ!v#6SO3SId!v#/I;!yD,!#H[&IIQIe!v/&II!|Z/SO2SIfp+01[!|Z<!#Xk$I!'2/40QII!v--d!s5&!v#&!t%$g!v#0!&g&<I!#b,41!su&I!#hz$IMQI!#sZ53qO3SI!3HV/I<!ux,!,ae&ILQI!3HH&IL!|0/qO2SIjp+01\!|0<!&g&$I!#aA6IL!ux-h!s5&!{z&!t%$!#aA/!&g&=I!#aA6!su%IM!#Pa6|O3SIl!uo0=!uo,!3xn&IOQIm!uo'O!xi/|O2SInp+01]!xi<!&g&$In!uo7!#d2,Il!s5&!xi&!t%$o!xi0!&g&<Io!uo7!su$IP!&g&;dO!&g&1I>Q34Q!&f}'dO2SIpO!#E{/I@Q37Q!s<4BQ39!s<5DQ3;!s<5FQ3=!s<5!#Bg2!sH%2O!&f}/!#BQ,!sF'!#F[&!#B;&!s>%1O!&f}6Ip!#Bm$O3!x{62}O3SI!,K2/!&cy$!#93/r!s_'J!#93'r!&f}/!#9302}O2SIsp+01D!y8;!&g$%I!#b06!sz,!y?,q!s<1!#?t%!t7$!#b>/!&g$=I!#b>6!t:6!#F>'!&g$,!sG%f\Q!&g$'Z!&g$4Z!&g$+I!4J{$!&b4&Z!&g$0Iv!sD2!&g$,IwQ!&fM'Z!&g$'Ix!s</!&g$1Iy!sC0!&g$0Iz!t:3!&g$3I{!sF0!&g$3I!}M$!w2$~O2SJ0O2SJ1O2SJ2O2SJ3O2f]Q87QIuQJ3f^!s1$vQJ2fg!s1$wQJ1fh!s1$xQJ0f_!s1$yQI~fa!s1$zQI}fc!s1${QI|fifj!#[o4KfZ!&g$2ZQ!&g$4!zH$O!&f+,Z!&g$8d!|0$6fXff!&g$1!s|11l!}&'!sz<3!sI,O2eQEjQIpfZ!&f{Ge!$Qs+!&b<,EoQ!&`L,!sJ%fNO!&f{6Gq!sa&!&f{&dO1f!$-}&!&f{0!$=\&!$Ud04@!tL+!{f%LQ!&fs'd!s?'!-5n%!&fm0!4Xu$P!~T&ZQ1{!+U0$N!$f/&OAO<!sX0A!sf>TQ1!7Z~$1K!sfJAi2d2W!/h5$di2e2W!v?%ei2f2W!%Wd$fi2g2W!%+f$g!sP%!s+-e!sJ%!w<$d!s+$!$HP$!s8%g!/i9%!&iU,h3N!&iV%h!,F/&1121!,9J51i2i3EC!%+R$i!sn3j3C1!/ic$ji2k2C!,V#$k!,;{'KO1Q2PQBLQBMQ!5~a'2QQBX!&'t$29O3O1fYQB!+`r$;p+01[!,&--\!s8$!6&K-2QQBk!+@s$J4!sh&SJ5!+|c']!se/_p+01^!,d_-_Q12!ss0>r!tZ/SJ!,H=$WSJ7!,4~%_!z,&!,4T,!s9$3SJ8Q4?QJ!8Fn$!sF/`!sF&9!sF$9O1!t@02v!#cl%!,oj,Q>hO2!v30!,-_,a!su&:!}@0!tx&a!#8=&!,5m7!s%~!s%E!8b/F!s$cSJ;!v<$!&XW%J;!v&$2p-0f0Q;Ig0<@<Q;In011240003!,aE'00!&n@$ESJ<Q7b!4z+$6!sZ$3\SQ;If0O2SJ=!{G$[!sQ$\!x65!wS$!x4<ep+01b!,bx'!3<''J:!2nT'!x|+!+Ew2SJ>!zj&8V!/{E%4SJ?!$Y_%!+m17Bx!-3<$5~O3SJ@!+<02JA!+IsM!3HYE!$]18BQO6SJB!sdD!3F@+!so;uO6!$\{K!$\o&;JQBR!&%I+JCQ!2>=+vQ!-IM$!wu2!,d~-!$\y?!,1P+c!+gw$JD!s3$f1f:!x0$!,^i'2QQJ>!+TX%^!s1%!w~0ABQJAO3!wUp!w9E!&/rC>Q!4p/'!x,NBy!%h9M!wn-JC!28/$3!wL$7Q=V!1IM&!$vr$!wv%4!{}4E!$w$$JE!-VZL=f0Q!ws-f5!wu%!tm%:O3!}V&I!#;UBf`!,m|Q!,7K$B!39L&!,7N$[!#:}+!+ni%[!,2v%Q!#:g$!sO']!#:g+!sO&^!sO'!#3C%j!#:,%!zL$FQJ7!#3\-Q1dQJ!&UK,SJG!+o>$!{^$!#3Q'!#3T=<`O3QJ@!$kdH8L!/t:2!s2'!{CC!zyF!%$QU!1Qe$!+Ho'Q8N!-b>aC^Q8OQAu!|1J!&;4@\Q!/Xj/JH!#5eB!%KXF!-a_$vQ8]O3!0cP$!,sd0!%rrS!$lF,7N!$l-+27Q=rf!-&%'f3!3Y-$!zE%IO3!{%%!sG,!zN,2jf4!zC%!~5,!zR,!#72D0!$m35!-Dj$fap+01`O2!s/&f7f_f1f!/,r'!#=I%JG!#=<+g0@1QQJG!,AM:!#7<CJH!zwZ89Q8^!-hqE!#7X?!'RL$eQ1RQ2>!#AC$J!1x,$!-#E,!$tE?vQ6IQ>o!%1-'!#7kQ!xT%0O2!06\$8_!#7e'JJQ1dQJI!#4'-!3[9%JK!$%Y,2!#<Y>8Q29!xB&!x@%!#HK$!06R'2O6!#77X!,~59!#Cc3fZ!#Cb=!+uc+BGfzQ!,<[1B^Q!,;<$B`QBcQBdQBeQ!,:A0!,9_6!,9<'f!,8q$SJL!}%&!s<%0!,:&,!,9_'!,7G+JMQJL!sD,2!sD0g05X`!,9_FJM!wJ$!,9_%!#M|$2!#T}'2QQBs!v#'Q!'6I0!#@VO;H!+gzF;JQ<\!y6/!tQ%!wf%_!yv/N!#>^%!+oM$!,6-<!s+$!,24&!,+h-B~QJ?!#O\%\!#O\4\!#NE%PQ4?QJP!#O\3]!sF&Q!sF$Q!#O\2!#=V%!%Y0'!,,9+!#OT0^!sm&R!#OT/4?QC0!#I}%!#OY,3fO1SJS!#Lq/SQ!#L?1Q!#L3>j!%Zm/!tc/e!||$!#L'5R!#L''B4!#?,+!#6<T!#FRf!#JeD!#6B@v!#;h7!#FGS!#K'+jf!,dp,SJT!#J~W!3\`$!#5K$1f7!#5M$!#J{,B!#<2%<^!s1%!wF~!wFB!+uc<!#:~G!68PD!24y0!weG!w\,!2\4-AO2!#J{-JT!#Jd%T!sA&!w`;!-;F$!wM-!2\,,!t>$!#JS00!#JS4!,8,14?QC1!,}F$!s?%D!#cX'!$3A&!s>03!#d&+!sP'!#d+$!s:%!-M4&SJU!%8E/!sD%!,5B%!+mW2f1!%%}/H!%%}IH!%%}'HO!%%}0H!+d@9!sN$!%7~'!tb%!,0Q%3SJ!2p?&!,|{48!y$$f!s6EBU!#jx%!%6]^!,{F$!,I?+JW!#3}C!#3r8JWO!,|&,9!#3QJSJX!v$&8VQ<\f!,aW:=SJY!%4q41`QCcO2Q!+hmH!wK&I!,{5%!3z#&B0!%3U,JVO!5Y-/!+xL$!sJ$!,z[;0!3o'7!#zO+D!+iw'D!#\{$ZeQJZp+056Q26f~!$Fa4QJN!$I0=E!$H&9J!1R984=f_!$H}BE!$H}HE!$H}+J[!$H}If_!$HzI!8?/$J\!$Hz;1!,9C8J\!$HzCE!$Hz/J]!$Hz%EO!$HzCE!$Hz>J]!wN9[!'2%FJ^O2SJ_f;Q!%+h$J!3Nv$SJ`Q!$BX-!s=$!%+h,Ja!sE7!%+h'Jb!sE7!%+h2Jc!sL7!%+h'Jd!sE7!%+h'Je!sE7!%+h0Jf!sJ7!%+h0Jg!sJ7!%+h'Jh!sB4!%+h'JiO2SJjO2SJkO2SJlO2SJmO2SJnO2SJoO2SJp!%+h1!sj&!%+h'Jq!tM7!%+h-Jr!sH7!%+h-Js!sH7!%+h'Jt!sE7!%+h'Ju!sE7!%+h,Jv!sD4!%+h'JwO2SJxO2SJyO2SJzO2SJ{!$Ga,f~QJ!3JJ,SJ|!%+e7f~!%'U,J}!+LB9!sp-2f0QJ!$]`4!%+_0J|!%+_+J_!t0/~Q72!ti2!t@63f0QJ~!$'u5!s|%J!+O#$JrQJ{!ug3>O3SK0!%+Y:f~!%'M$K1!+LB9!si%2f0QK!$]f4!%+S3K0!%+S/J_!t+&2!u\,!%+P<K!5M45!su,J!+2f$JsQJz!uZ3WO3SK3!%+M:f~!%'A$K4!+L,9!si%!uZ$4!uZ9!%+G-K3!%+G/J_!t+&5!uZ,!%+D<K5!uZ9!su%J!+Ni$JtQJy!uZ3{O3SK6!%+A7f~!%';$K7!+Kr9!sf%!uW$7!zh7!%+;,K6!%+;+J_!s~&8!uQ,!%+8<K8!z^7!sr$J!+4I$JuQJx!uN23HO3SK9!%+57f~!%'/$K:!+Kn9!sf%!uN$:!uN7!%+/,K9!%+/+J_!s~&;!uN+!%++=K!+:A6!sr%J!5L;$JvQJw!uN22IO3SK<!%+%9f~!%&w$K=!+v@9!sh%!uP$=!zQ7!%'{/K<!%'{-J_!t&&>!uT+!%'x=K>!zO7!st&Jve!zE3@O3SK?!%'u7f~!%&o$K@!+uz9!sf%!uK$!5Q=6!%'o-K?!%'o+J_!s~&A!zE,!%'l<K!5Q26!sr%Jw!%'l0J`!x,%aQJp!u^3TO3SKB!%'i7f~!%&c$KCff!u^<!%'c$KC!$=e6!%'c,KB!%'c+J_!s~&D!u^,!%'`<KD!$=T6!sr$Ja!s&%87QJbQJo!uR3zO3SKE!%']7f~!%&W$KFfg!uR<!%'W$K!+:J6!%'W-KE!%'W+J_!s~&G!uR,!%'T<K!+:96!sr%Jb!s&%87QJcQJn!uR3\O3SKH!%'Q>f~!%&=$KIfh!uY<!%'K$KI!#3\6!%'K4KH!%'K3J_!t4&J!ug,!%'H<KJ!#3j6!sy/Jc!s&%87QJdQJm!un27SO3SKK!%'E7f~!%&?$KL!+,W9!sf%!ug$!+9V6!%'?-KK!%'?+J_!s~&M!uY+!%'<=K!+9S6!sr%Jd!s&%87QJeQJl!xB3?O3SKN!%'97f~!%&3$KOfj!x;<!%'3$K!5V-6!%'3-KN!%'3+J_!s~&P!x,,!%'0<K!5U{6!sr%Je!s&%87QJfQJk!#8u2LO3SKQ!%',<f~!%%u$KR!+ue9!sk%!uW$!%K=6!%'#3KQ!%'#1J_!t0&S!#8~+!%&|<K!%K:6!sw-Jf!s&%87QJgQJj!x:3YO3SKT!%&y<f~!%%i$KU!+up9!sk%!uf$!%K<5!#Mf+!uf+T!s:/!xI&!t0$V!xI,!%&p<K!%K=5!sw/Jg!s&%87QJhQJi!uf3nO3SKW!%&m7f~!%%g$KX!+uo9!sf%!ua$!%K75!%&g/KW!%&g+J_!s~&Y!uW,!%&d<K!$hb6!sr%Jh!s&%!uI2]O3SKZ!%&a7f~!%%[$K[!+uH9!sf%!uI$!%Ju6!%&[-KZ!%&[+J_!s~&\!uI,!%&X<K!%Jr6!sr%Ji!s&$!$Me2!%&X$J_Q!+g}4EO!+g}3C9Q!$y>0!:2W$!sI6!$y>6!sA&!$y>+!sd<!$y>+!sI<!$y>+!sI<!$y>8!,s3$2SK]!s\9!$y>2!,t}$K!4|X-!sQ'!$y>/FO1O1SK_!$y>E!#Tq$33O3SK`!#`[,3SK!#Zt636O3SK!#^]-3SK!#ZX638O3SKd!v|&!sO&!#ZC63:O3SKf!w&&!sO&!#Y|63<O3SKh!#aT,3SKi!sO7>O3SKj!w66!8t^%SKkO3SKl!sb7@O3SKm!w<0!#a;$KnO3SKo!sW4BO3SKp!wB,E!wB%qO3SKrO2SKsO2SKtO2SKuO2SKvO2SKw!#Xb4AO3SK!/&x+!$yB'!yi$!x#&!$yB-!/<E$!t\&!~;2!$yB&f~!$y?@E!#7J/x!s<1!~P&AO2SKy!~P,!$y<<K!%<N41!sy1K!#G6$KcQK!#Ni3HO3SKz!uv/!yz%!uv-SK{!~t4K{!#j9/!v4%!#=H$HO2SK|!,>R9!tA%2f0QK!%;f6!{F-!v>+z!s<1!#=L%!t4$}!#=L+!$yo<K!%;q6!sy0K!#E2$KeQKv!y63fO3SK~!v>09!v>3L0!v>'!}+'QL0!$ys/!v>-1fO2SL1!,?99!tA%2f0QL!#\a5!~5/!v>+~!s<1!yV&!t4$!#\i,!$yj<L!6&w6!sy0K!#CJ$KgQKu!v>23`O3SL!4824!v>1!+Ab'!#3s&QL4!$yg/!v>-3`O2SL5!,?v9!tA%!v>$5!v>7;!v>4L3!s<1!#XR%!t4$6!#XR+!$y^<L6!v>7!sy/K!#A:$KiQKt!yV3XO3SL7!v>/!#:Q,!#3f0!#6_'!#3f:X!#3f,!$yX>!uv17!s<1!y6&XO2SL!#]r,!$yU<L!#]r6!sy0Ki!uv%lQKs!uv3SO3SL9!uv/K]!y/,!#Y@&KkQL!1TS&Kk!|9+SO2SL;f{!|9<!#Nx$L!,S&6Kk!uz-9!s5&!us&!s~$<!us,!$yI<L!,Ru6!sr%Kl!ul%oQKr!{|3qO3SL=!ul0^!ul,!#`}&KnQL!6'j&Kn!{g+qO2SL?!+q89!t+%!ul$?!ul7n!ul-=!s5&!{Y&!s~$@!{Y,!$y=<L@!ul7!sr$Ko!#G:3|O3SLA!uc0!1x$'SL!%X~&KqQL!64#%QKq!xQ+|O2SLC!+pT9!t+%!uc$!#\;6Kq!uc-A!s5&!xQ&!s~$!#\;,!$y1<L!#\;6!sr%Kr!$y1;EO!$y11K`!$y1/EO2SL!|-$!sI-bQ37Q!s<4dQ39!s<5fQ3;!s<5hQ3=!s<5!#BS2!sH%!$y11!#B=,!sF'!#FN&!#B#&!s>%!$y18LE!#BY$O3!xo32}O3SL!1\5$8!$y--!#8R/G!s\'J!#8R'G!$y-/!#8R,2}O2SLHfd!#?&;!$y$$L!,Rw40!st-!y3,F!s<1!#?&%!t4$I!#?&+!$x}<L!+p56!t76!#Ev'!$x},!sG%f=Q!$x}';!$x}4;!$x}+L!%Af$!$t1&;!$x}0LK!sD2!$x},LLQ!$xJ';!$x}'LM!s</!$x}1LN!sC0!$x}0LO!t:3!$x}3LP!sF0!$x}3LQO2SLRO2SLSO2SLTO2SLUO2SLVO2SLWO2f>Q87QLJQLWf?!s1$KQLVfH!s1$LQLU!+`^$LMQLT!,l7$LNQLS!+do$LOQLR!+a^$LPQLQfJfK!#R<4Kf;!$x}2;!$x}5!{z%!$x%,;!$x}8E!{|$6f9fG!$x}1;!$x}2L!szB3!sI,!$x}%LEf;O2e!$:w+E!$:w9!9Bu'JU!$:h-!/Bu'!$:e$JV!s[$L!$:M$Cb!$wl%!$9C1!99h&SLXQJXQ!$5v'L!$5p%!+`_$x!$5N'JO!50O0!$5N/LX!$5N%LQ1x!$5G90!$5G?!$ym,E!$ym2i2l3E!+Zr%l!s+$!$vJ,m3HNZ!s5$mi2n3N!$vK%n!$wGDo2EC!s2$oi2p4Hcn!7bd$pi2q5Hcnt'!s5$qi2r2M!$wo$r!s+$Di2s3HA!u4%si2t2W!7cg$ti2u2W!7ca$ui2v5Hnex!s{%vi2w4ZRg!$z%$wi2x4HslD!s4$xi2y4ZRg!t2%yi2z4Hsl!+dP$zi2{3ZR!$zZ${i2|3ZR!$y0$|i2}4Htb!v/%}i2~5Hlen!sC%~i305HworkpB2130i314H!tZ&31i325Hbase!s5$!$OC$!u+%!vv+!s40!$|v'Q70f\!#RR$T!$}<J!sDIQ70fR!#co$@!t$,i333HSRpB2133i344HS1!sC$3!zD%W!&~{/>2Q26fN!$;V57zQ=o!}X+p!43w%37!s0&O3!$7H9=!2P,7!+=<9=c!$9?B4!+DB0L!50U%4!+DBD4!+DB?LY!$9?7!$<i,4!+Gl+!$9S82p+04Rp+04Q!2<V$PO3e!wq0G!wo,K!#cZ$;!xq/Q70fJ!4Mm$LZf1O6OAO<OA!s=%1XO2fFO6!s6'2HO2fC!s6$!sS,!s1+i352L8!xU$5i362L!~e$36i373LA7!s3$7i383LT!|A$38i393LA!{/$39i3:3LT3!s3$:i3;3LT!yD$3;i3<3LS!sM%<i3=3LS!sM%=i3>3LS!sM%>i3?3LS5!s3$?i3@3LS!u{$3@i3A3LG!s3%Ai3B3LT!s3%Bi3C3LA!~<$3Ci3D3LA!t%%Di3E3LA!t%%Ei3F3LA!t%%Fi3G3LT!{6%Gi3H3LT!sg%Hi3I3LA!s@%Ii3J3LT!sZ%Ji3K3LS!sM%Ki3L3LS!uz%Li3M3LT!uS%Mi3N3LS!vI%Ni3O2R!sL%O!4o42;tp!0Z8&2!xg%1!&PV%3N!s+$M!s+$L!s+$K!s+$J!s+$I!s+$H!s+$GO4!s-$F!s+$E!s+$D!s+$C!s+$B!s+$A!s+$@!sR&?!s+$>!s+$=!s+$<!s+$;!s+$:!s+$9!s+$8!s+$7i3P2HP!s2$P!#9{%si3Q3HST!uQ$Qi3R3MX!#33$Ri3S3ESY!s3$Si3T3H!%0Z$3!sS$2a!s+$Li3U2HL!s>$Ui3V2!1si$3Vi3W3I1!wz%Wi3X2I!s}%X!s+$!w^%Xi3Y2EI!s2$Y!te$6!s+$5i3Z2HS!s2$Zi3[2H!u{%[i3\2R1!s2$\OCO<Q!6=e$OAQ!6&H$OAi3]3LS!{`%]!s+$!x0%!s8%!{l%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!~3$3H!s+$!uA%J!s+$K!s+$!v8%M!s+$Ni3^1!u|%^i3_2P!sC%_p!wO$!s2$Qi3`3HWr!s3$`i3a4Ff!7x$$3!w6$3ai3b3Fwm!s3$bi3c5Fcont!v1$ci3d5Flook!s5$!1~E%n21!$h>&!$h\0!yu%a!$i&'!sL?b!srCi3e2Fw!sR$e!sxCi3f4Fmin!sT$f!sTEg5Fused!sU$g!sUEh5F!#>r$013h!sUEi5Fhuff!sU$i!sUEj5Fcurr!sU$j!sUEk5Fdrop!sU$k!sUEl4Fle!v7%l!sTEm4Fsym!sT$m!sT?2!sT$n2X!#4>$ni3o3XB2!s3$o!$nrADi3p3XB!}'%p!sSEq3XA!t$%q!sSEr3XA!t$%r!udEs3XS!t$%s!zLEt3XS!t$%t!sS?212D!#7v/!:bq'!:d{%!$kC$p+01[O5p!/@n$ei3u2T!#7v$ui3v2C!s2%vi3w3HT!y2%wi3x3HC!s3%xi3y3NX!t_%yi3z3NX!ty$3zi3{5DROPR!s5${i3|4LOW!s4%|i3}2W!#9%$}!#8C%!ux%!#Ho$!8=[$!75W$v!s>$!uv%~!s+$u!s+$t!s^&!#:%~!#:%U!s+$PO4i3~5Hret!uM%~i404Hre!}s$40i415Hpro!{I$41i425Hspal!s5$2i434Hs!7,>$43i445Hz!sR'4i453Hs!}-$45i466Hpcei!s`%6i473Hp!vJ$47i484H!s{'8i493Hpb!s3$9i4:5Hro!sz&:i4;3Hn!w5$4;i4<6Hbits!tN%<i4=5!s6$!s5$=i4>4Hty!vV$4>i4?4Hty!v^$4?i4@7Hlens15!s7$@i4A7Hcode!ss&Ai4B6!s7%!s6$Bi4C5Hof!sE&Ci4D4Hof!sC%Di4E3Hwf!s3$Ei4F3Hc!s3%Fi4G3Hl!s3%GfHfGfFfEfDfCfBfAf@f?f>f=!;]6$f9f8!;g?$f4f3f!/0c$Ii4H4C_lfi4I4C_cfi4J4C_wfi4K5C_ofsi4L6!s/$2i4M7C_!u&$i4N8!s1&2i4O8C_!uc%i4P5C_tyCi4Q!s/$Di4R6C_bitsi4S7!s0%2i4T4C_nxi4U6C_roomi4V4C_pbi4W5C_pali4X4C_p0i4Y7C_!xH$i4Z4C_spi4[6C_zromi4\5C_sp2i4]6C_s!s^$^6C_p!sC$_5C_reti4`6!s/$2n>0!s#0!#34&I114H14I14J14K14L14M14N14O14P14Q14R14S14T14U14V14W14X14Y14Z14[14\14]14^14_14`i4a2C'pB214ai4b2K!|\$4bi4c2KS!s2$cpB012}!s+$pi4d3TO!}a$4di4e2HU!s2$ei4f2H!~,$4!#:Z$]!s+$Z!s+$[i4g2Hh!sD$gi4h1T!s1$hi4i2M!zR%i!t-$;i4j1!{a%ji4k2R!{`%ki4l2s!}<%lo").
Qed.
End S7IT3.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.

Module PIc_mod.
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
  ltac2:(KReplay.run1z (kr_t_S_It3 ()) [] "##?zp%1p'2g006SS10g01>NS11g0@3GS12p,2tyg0@5=g06XSp,2lfp,8lens_ofsp,5codesp,4bitsO4S13O1S14O2g05MdS15O3Q10g03kQ!sr&3mHO3g0@71g07\kS16!s|$O1!s~82Hcp,2HlO5g01kWS17g00]AS18g00j^S19g0@8aQ!sl?O3S1:O2Q18Q1:!s;+2O2g0@:K!te$!sf@!uT&p,5HtyC'f1O7Q18!sD'g00]]S1;g00^;S1<Q1<g008PS1=Q1=g0095S1>O1O1O1S1?!s/$2g0@<;Q!uqIp,3HmxO6!u6$;Q1>O1Q1:!sj$=gg000]S1@Q1@Q17!s%$8Q19f0O2g01l2S1Af0!sU$!sW$>AS1B!uhEQ13p,2nxf0g0@?mg05e@!xj;O!sQ%Q13g05]X!sM=g0@A`S1Cp,2cfO1g085k!yg=2wfO4O6S1DO8O2i201jpB0120Q19g05Wi!ub+Q19O2S1EQ1A!s4$!ub$Q!u]O!s]$DO8Q1@g00gbS1Fg014KS1GO1g001;S1HQ!s3%157Q1@f1O2S1Ig015US1JQ1@!sB$63S1Kg016WS1L!s;'7BS1Mg017aS1NQ1Ng018AS1Og018aS1PQ!sQ&Q1MQ!sG$Q!sB$9ES1Q!t`$1:0S1R!xP$!xm%!xJ$:SS1Sg01;:!s@$>O2S1TO4g01;]S1UO7g00:QS1VQ1N!tV$jLS1W!t;7Q!tR9Q!tM$Q!tH&!w&$XQ1SQ1XO4Q1UO7!s^BXg01k0Q1T!sU&O7O8g01<`!s[,OO2S1Yg01=Bf0f2g01>4Q11g01>nS1ZO2Q10!s6%?Nf0f!xF$ZO3dg01@!um%9f1O3O4S1[i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yk$4!sr$!|m+f0O2!yu$!yj&f1O2O2pB1000pB1124!|b$f1O2i257__arith!s~$5g0@CL!#3UH!~?,2Hbg0@E=S1\O8!uj$@Q14g01A7!tb$=!xe%1Q13O2S1]O3g05XD!sM%!s+$0Q11Q!#7V%!u5%5O3i261z!uW$6f5Q1]f0O6!sQ1Q1]!sR&g0@Fn!|AG!}v'!|H$!uB&g0@H\S1^!}m%1!uQ41@Y!z}'=!s%1!#5f$!s$&S1_!wO%!t<'f0O2!u6%p-!v3%F!}=$Q!}E&Q1IQ!}4&Q1K!zK9!{Y8g020Y!s?7f3O6!{>BT!{k$!{|%_O2!{D&S1`O7Q!||&Q1`O8Q1YQ1[!zM%!zA%!z8%!z0%i274__p!z>%7!uU'7f1Q18f0!t$%2Q18f1!s2$!z;/!s+$7f0!#5U$!#:o+!#91/O3!zN'5B>!t&$!wd'O2g0@JI!s4'6Q1\f0O>i283Hne!s\$8i292HU!s2$9O4O4i2:2N!u<%:i2;3C19!s3$;i2<2NR!s2$<i2=3Ety!uH$=g0@L:!yf$!#82=!yW+Q1DO7e!s`$8o").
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
End PIc_mod.
