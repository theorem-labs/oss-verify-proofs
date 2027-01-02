(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzReadContractsB I_alloca GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessWalkS HarnessVlaK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessKitEB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessVlaW () := KReplay.lz_vm "#$C6I47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!tj+7Numbers7BinNums1N02!sD=8positive!sKI3!uz<6option00C!u|d1B8RT_iface3rtsI!uQ=Z!w;j6GzDefs4gzst!u8g4GzBH<HarnessDefsP7hworldA!v^25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xM>Z!x$I1!uLe3Lib5Frame5munchK!{vA2!|>=prod!zr/!sF81!v/<3sub!tKB!ueqwmono!sxi6ImageA5bsegs!syi3Mem7mem_inv!umo3stk!{rj;!{r&VlaK5vla_R!twfGzB<!#6+,B5env_AC!#6'?7Z_to_bv!#4TpART!uFv8ERRNO_IVK!#:6?2!sEA!{pf!#:52owned!s}t3gzf!s{t7mode_ok!t#t6api!s~h!#8z6cellsPC!xF<orb!#5s<ltb!#8}?!y#i!#;y&zlen!tZ<6of_nat!#5=l8bytes_!syg2Gz5GzRel8gz_!s}$!#:N+5Lists7ListDef6Forall!#=8?!t_f1A6Shadow3acc!xM=add!sC=pow!#?H72or!#F>3!s@&eq!uO>6modulo!{Lj8!{L&B=FUZZ_STACK_GZ!#72o:U!s}%TOP!s~p6rt_sp!#F\p9!ty%WIN!s}qrt_fram!{8/!x`%Peano2le00!#3b;6length!sF23Nat!z8$!tvscredit!yvs@HARNESS_FRAME_CRC4!{G&!~8%4List:fold_rightC!~X:3map!uip7rt_live!#9,v9live_us!#=1f!vm1:!}e$F!}bu!we$S_MAX!u%yCR!u%h!t%1<!t%$LIVE!v-s8!s{$MAX!#7P9x00!{/72I!#<p=shiftrC!sw73not!{Dqaclient!#6wsvsh!#AC<ap!}Zh;R_glue_defs4zru!vr=3div!~ttceil!~tw7vsh_okP!t&hAW5GzSzA5sz_ok!#N$@;bv_unsig!#JJg3GzB8I_alloca7apois!#PRf!wK/call!uL$ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!u_f!#Fh%2wa!#O>;!#_R&2!t=m3mrd!t>D1!#8Lpaf_sp0_wi!|y=7div_mo!#Fp=mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#H@:1!#^Z;:comparison!#Hf=7!sL%e!#8]'9micr!tY$;ZifyClasses7rew_iff!sMB5mkre!ve44Znat5Nat2Z6inj_l!t<C6mkapp2!v9,!sm$8PeanoNa!#Dr+!t6=7inj_!sIA9is_nonneg!v;<>pow!xe$!sN%!#<;74True!w#>:pow!sf+!ul4:ZM!uw,!s_$!{s$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Un?!t_L2!u\N!sRO1!tOK5!sOK7!sO66VarMap1t!ug8!sD,1!sD@2I!sD?!xv75Tauto8GFormula08I!u;C7!sQ'0C!su;5eKind!#k/<uni!t\?4kind!u`8!t|35!sJF4K!uHL1!zi>5PExpr!x|F3Op2!x38!sp2!#dO<!v>%!t8J!uyG7!sqI!uuF5!sIE3!y,<8B!t_&!sH6!}4-CZ!sT$Checker_sou!yb?bool!#qk>!sF$1!t@A=!t@0!sR6!|R&4f!{=5!#7_$5False!#wK{!#HV$!tf59SatDivModCZ_mod!#8j%!#:%&!sWBdiv!sW1K!#>=F2K!#:X<!#u6i9LiaTuning9zify_done!{MF!}'F4!smF6!u;i6MState<!#K4&_lit!toE7!tKi!#v%$9stk_sp!tG$!#Sp6and01!#T378eq_ind_r!#H&f6ZA_kit<ART_of_munch!s~ow!#U6$_cons!#FZ8or!#JDq=!tA&static!#OXpin!#_si!#c[-in_ffram!s}q@!s}+_shadow!xEn;!xE'n!#W%f!#]f-RT!#lS$!|yi4Step8rw_cellsI!}uiCells4cell00K!syt1!syu5!#4fn?stk_of_!vs'C!t}n:!sx$_siz!#PGB;!#Q]%_rev!#5{8!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#RnD!#b3g!#8n1merg!~tf!#^I/9!#^I$vsh!}pqrt_after!#6oprt_pres!#h|<to_natC:!tCc!$3;2W4VlaW>vla_world_preG".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section VlaW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The poison's premises after the probe stores ([m1]: the stores changed only [P, sp1 - 96), the probes' pages,
    which reach down to [P], at or below the VLA's base), for a cell of [S] bytes, 1 to 65026 (g14a's case 19:
    [n * sz + 1]). *)
Lemma vla_poison_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z) (m1 : mem),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 65026 ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp1 - 96) ->
  lo <= P -> P <= sp1 - 160 - vla_R S ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#;;<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000S10g000OS11g000oS12O1p,2Clp,2Stg002HS13g002kS14g003IS15Q!s%1g003nS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004SS1>Q13Q14Q18!s\%?O1S1@pB1!td$Ag0055S1Bp,2RTO1g006FS1CQ1CQ1=Q11Q1=O1Q!s7&1Q!se%D!u'$Q1AQ!s_+Q1>g006dp,3ptrp,2DSp,2ISO3!se0C!s4,Ag0087!sp$!s[3!v7&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!uO$p,5cr_ofp,4hpotfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3O[g009SS1Eg009nS1Fg00:JS1GQ16O1f3O2Q1Ff3Q1G!xE%:hS1HQ!x_4!s%$H!s%4!xo&IO1S1JO1S1K!s7%LO1!s/%M!s/%!s$'S1NO2O2g00;Mg00<_S1Og00=?S1P!wU%O2S1Qg00=_S1R!s9%f3g00>?S1Sf>!tv%!te4!tV&TO1S1UO1S1V!t>'WO2O4g00>\S1XQ1QO1S1YO3f:f2O3g00?<g00@NS1Zf;f3!s9$AaS1[Q1Zf4!tx$C3S1\Q1Zf5fEQ1SfAQ!s{%Q1FfFf7!v_%8Q1SQ1SfC!to:5!tr+]O1S1^O1S1_O1S1`!tw'a!t;$DCS1bf9O1O2O2Q!w|$E\S1c!z\1!zR/!yh$!yW92RTfIfLfKfJQ1XQ1P!sg%!w+$O1S1dg00G5S1eQ1<fGO2S1ffFfHO@!tG%G[S1g!sl'JO3Q1E!zz'!s{$AfJf@Q1fg00HlS1hO7Q1EQ!tz^?!{Z,fLQ!xm&0fCg00JHS1iQ1ig00JgS1j!vR%kO4S1lO2S1mfAf@g00KFS1n!}|5!}B5f>O6Q!up$Q1SfD!xB$S1oO2S1p!u{/L]S1qQ1Z!~}:!~xj!}{$=f>OB!tD%N2S1r!t<3f>O4!sE%OKS1s!sE=PcS1tf@fGfDfCf=g00R?S1ug00R\S1vg00S9S1wg00SWS1xQ1Cf;O2S1yO2Q1vQ!s@$ThS1zfN!zG%fE!xJ$g00UHS1{Q1Zf@f<g00V[S1|f;O1!tI'WoS1}!#6W&EQ1FQ1wf0O2S1~g00XPS20f0!|2-;O1S21O1S22O1S23O2O2i201xpB0120S24f;!z8$Q20Q1wQ1yO2S25g00XlS26Q1ZfAf=Q!u;%<O2O4!#9G$!zj$!#6^%Q1mfAQ1pf<Q1yO5!ss+f<O2S2!zs%Fg00Z;S28!sK%2fH!}5$!sO$yg00ZXS29!u-'!~$%2:!s6$KO1S2;O2S2<!}h'[5S2=g00[OS2>Q1CfDQ1SfGQ!uU$3Q!s:0!#352HQ18O1S2?!#63,2@O2O3!t_&>Q1Cg00[iS2AfD!sf$:O1S2BO2Q1w!vJ&>Q1CQ2A!t-&9O1S2C!sF-1FQ28fHg00\IS2DO2fG!t+%!s?%GQ2CO2g00]gS2E!v#,wfCO2S2F!t10!#5H$!x6$G!t14C!uj$S2HQ1Sg00_?S2I!#3X%O2S2Jg00`SS2KO2S2L!t7&=!sb$H!#6G6!s%8!#:''!#:@7!s%%LO!#9}/O1S2!#:81!s$7S2NO2!{&$!tYJ!tb5!s%J!se1!{r%O!tU,PO1!s$aS2QfC!#9I%Q!#7{&?f@!wr&[!~0$!sD&\!~=%HQ1o!~4$!xY$1Q!#=7%0O2S2RO1S2Sg00ajS2T!st&O2Q1OQ2RQ1lQ!s;'!xT$UO3!zU0I!sW,2!#9M$g00cAS2Vg00c[S2WQ12fM!z@$d;S2XQ1iQ1jO1fN!u9+FQ28!yj%dRS2Y!t<-ZQ!s5'?O2O2!#Af&>O1O2Q28g00eiS2[g00gJS2\!#4Z%28!#5M$giS2]Q12Q1C!#BP&fMO4O5!tH'2VQ2WQ1Qg00hES2^!t9-Q2X!sB%Q!s='IO2O2S2_g00iZS2`!#6N&!u9'L!#3m'V!sc&2RQ2U!up$k8S2!#>R$lSS2b!s['g00mkS2cQ2Z!v%0zQ2_O1g00oFS2dO2g010cS2e!t-&5g0129S2f!uf'!s/'1Eg012SS2gQ1Q!#<b&Cf1f0O4S2h!#=E+fOO1!~9'f1!x]%!~B$?!#6|%>O2S2iO2S2jQ28!sh$2S2kO2!#7z$11npB0121O2i221p!s3$2O2!#7V'!te$=!t/&Df0O2Q20f0Q28fD!#69$!xk/g012jS2l!#5Y%!#D2'2mO2!}fW!~nES2nO1S2oO2S2p!tm/Q2pQ2B!tn%!w?$3JS2qg013cS2r!x{+KO2S2s!|%+!s5$tQ1SfFQ1WO2f1O4O1!v+%pB1120!|A'Dg0158S2u!z&+g016LS2vQ1?fBQ!s-$g016iS2wg018>S2x!|'$18[S2y!|'-zfD!v=&8O1S2{O2O1Q!t#'IO2O3!}b&g01:0S2|fBO1!wY&GQ2z!tI$;LS2}!#?d6!uy'!s$k!#3:,A!#H-%EQ1GQ!#>o$~O2Q1bf;O1O2S30Q!#;H/1Fg01<_S31Q1<!#Cn'!sh&a!s`-O2S3!t9$SQ!sj&!y{1=IS33Q30f;O2!sE$S34Q!vr'@!tt+0Q34Q29Q!#>S%!#8#']O1S35O1S36O1S37O1S38O2S39O!#72/@f9O3g01>`S3:!s9+Q32fI!#4&$!s$%f7!#H-^KfNfMfLQ1d!v0%fIO2fHfJO@!tY/LfM!#Ib0OfNfDfMfC!s\&JO2Q!#IdeB!#Id,O!#Id+FQ1kO4S3;O2S3<fDfCQ!#IHIA!#IH-G!#IH$3=O2S3>fIfK!u\&!#IC~!#IC%DfCf@fAOB!t?$!#I>4A!#<F$!#I95!s@'tfCfJfGfFf@Q1u!#Hc$Q2iO!#Hn%Q1zfQ!#Hi%H!wO&{Q1ZfCf?Q1|f>!#H_%Q!#HZ$24f>!#Gk-2iO2S3?Q!#Gf$Df@!#7h%?O2S3@!#Gi73<fDQ3>f?Q2i!#Gi-?!|<,jfK!{s+2iQ!#G5%Q2=!#Fo%GQ1SfJ!#G'0!s:'!#F_2!#F:$!#FR8JQ!#FJ5KQ2DO2!zY%!s:'!sO&!#F@0F!t42FQ!#F55F!#F5$3AQ1S!#@>'LO2S3BQ2KO2S3C!uS+1FQ3AQ!#DX&2QfFO!#BF1BfC!#BF-!sa&!#BF$CfKQ3=!#BF'2S!#8n'!ur$OQ2RQ3;!s;+!tR$D!#B-8BO2Q3B!s@&!#@4$2fP!#?}$!#Aw&QO!#Aw1!#Ac'!t$$E!s5+BO!#Ar,A!#Ar%Q2[Q!#Ah0Q!#Ac3P!#Ac6!#;J'!#6]$!#A^3L!#7-$FQ2`!{>'!ts&3C!yl+!#AY,3DO2Q2aO2Q!#AO+Q2cQ3E!uT0zQ3FO1Q2dO2Q!#A@&3?Q!#A;6Q!#A6$!#A#/R!#A#/B!xO&8fB!|=&A!uC%!#@p%!#@k&!#@f@G!#@f/!#Oy$S3G!w]12lfGQ2mO2Q2oO2S3H!#?T/3H!#?T,Q2qQ!#?J,NO2S3I!yE+!s5$JQ1SfI!#?JB!#>D'BO2!#?8$fE!s-%Q2wQ2x!yB$y!yB-KfGO2Q!#?%1L!#?%,Q2|fE!#>|'JQ3KO2Q!#>w5A!#>wx!}4'MfN!#:m0PfOfEfNfD!#:m%!yv$!#:mdC!#:m,P!#:m+G!#:m%!vR$MfEfD!#:mJB!#:m-H!#:m%!x@$OfJfL!#:m~!#:m0EfDfAfB!#:m;B!#:m;!s@'tfDfKfHfGfA!#:m+3@O!#:m,R!#:m%I!#:m-Df@Q1|f?!#:m3?!#:m-3@O2S3P!#:m%EfA!}V&@!#[U93MfEQ3Of@Q3@!#:j-@!}:-!sC%2f!#W;&0Q3@!#:q4HQ1SfK!#:q0!s:'!#:q6H!#:q9K!#:q6L!#:q$K!td/K!#:q6GO2S3Q!sw0G!#:t33G!#:j-MO2S3R!#:j%S!uL+!sN%!#:j,G!|\3CfD!#:j-D!sD&\!wt%LQ3N!#:j6!uS$!#:j$L!s;+!tR$T!#:j8CO2Q3R!#:j1Q!#:j0RO!#:j:!t$$U!s5+CO!#:j,B!#:jMQ!#:j?!#YF$!#:j3MO2O2S3VQ2`!{;'!wI'S!ye+!#:j-T!#:j9U!uT0zQ3V!#:j3P!#:jKS!#:j/C!xO&8fC!|:&BO2S3WO2S3X!#:pQ!#:;/fH!#TX4Q2lfH!#:m-Y!#:m0Y!#:m<OO2S3Z!yH+!s5$[!#Da$!#:mJC!#:m'F!#:m:!yE$\fH!#:m4M!#:m1F!#:m'KQ3\!#:m8B!#:mrQ1!#Rd3IQ!#R\&?!#R\$]!#R\2Q!#RW4I!#RW'?!#RW&^O!#RW$]!#RW2Q33Q3]!#`1$!y1$_!vL+D!tb+0Q3_Q!#R#2Df=O3Q!#Qz&Df=Q3^fM!#Qz/0!sS+OfPO3S3`!#=5-SfRfHfQfG!#=5%NO!#=5gF!#=5,S!#=5+J!#=5%aO2S3bfHfG!#=5JE!#=5-K!#=5%cO2S3dfMfO!#=5~!#=50HfGfDfE!#=5;E!#=5;!s@'tfGfNfKfJfD!#=5,WO!#=5,U!#=5%L!#=5-GfCQ1|fB!#=53B!#=5/!v8$e!#=5%HfD!#3y%CO2S3f!#=88bfHQ3dfCQ3W!#=8%F!{>'XfO!z>,W!#=&4KQ1SfN!#=&0!s:'!#=&6K!#=&9N!#=&6O!#=&$N!|9-!sO'!#=&0J!t42J!#Pu6!#Rk$S3g!#=1-PO2S3h!#=1%i!uS+1FQ3g!#=1-JO!#=11FfG!#=1-!#r0&\!wp%OQ3c!#=16FO!#=1'a!s;+!tR$j!#=18FO2Q3h!#=11T!#=10UO!#=1:!t$$k!s5+FO!#=1,E!#=1MT!#=1?!#T1$!#=13P!#5L$lQ2`!{7'!ts&3i!yl+!#=1-j!#=19k!uT0zQ3l!#=13e!#=1KV!#=1/F!xO&8fF!|6&E!uC%!#='OK!#='/!#Ex$S3mO!#=-2K!#=--n!#=-0n!#=-<RO2S3o!yE+!s5$pQ1SfM!#=-KF!#=-'I!#=-:!yB$qfK!#=-4P!#=-1I!#=-'NQ3q!#=-8E!#=-u!#:S'TfSfIfRfH!#:S%!yc$!#:SdG!#:S,T!#:S+K!#:S%rO2S3sfIfH!#:SJF!#:S-L!#:S%tO2S3ufNfP!#:S~!#:S0IfHfEfF!#:S;F!#:S;!s@'tfHfOfLfKfE!#:S,fO!#:S,V!#:S%M!#:S-HfDQ1|fC!#:S3C!#:S/fO2S3v!#:S%IfE!}C&D!#Pb:sfIQ3ufDQ3f!#Pb-D!}#-!sC%!#_z$!sG%3f!#:^4LQ1SfO!#:^0!s:'!#:^6L!#:^9O!#:^6P!#:^$O!td/O!#:^6KO2S3w!sw0K!#Pb4m!#:W-QO2S3x!#:W%y!uL+!sN%!#:W,KO!#:W1GfH!#:W-!#{Y%!#:W$HfPQ3t!#:W6!tZ$!#:W$r!s;+!tR$z!#:W8GO2Q3x!#:W1U!#:W0VO!#:W:!t$${!s5+GO!#:W,F!#:WMU!#:W?!#Sv$!#:W3QO2O2S3|Q2`!{;'!wI'y!ye+!#:W-z!#:W9{!uT0zQ3|!#:W3v!#:WKW!#:W/G!xO&8fG!|:&FO2S3}O2S3~!#:]QL!#:]/L!#Pb8L!#:Z,40!#:Z/40!#:Z<SO2S41!yH+!s5$2!#DN$!#:ZJG!#:Z'J!#:Z:QO2S43fL!#:Z4Q!#:Z1J!#:Z'OQ43!#:Z8F!#:ZpQ1!#P`3M!#P`'CO1O2S44!#P`EM!#P`'C!#P`%45O2Q1SQ!se&!wx/33Q44!#T=$BO2S46!vJ+H!tb+0Q46!#P`3HfA!#P`,HfAQ45fQ!#P`0!#<w'VfUfKfTfJ!#<w%QO!#<wgJ!#<w,W!#<w+N!#<w$47O2S48fLfK!#<wJI!#<w-O!#<w$49O2S4:fQfS!#<w~!#<w0LfKfHfI!#<w;I!#<w;!s@'tfKfRfOfNfH!#<w,}O!#<w,Y!#<w%P!#<w-KfGQ1|fF!#<w3F!#<w/}O2S4;!#<w%LfH!#3c%GO2S4<!#<z748fLQ4:fGQ3}!#<z$!#dL$1FQ3~f!#ct&0Q3}!#<l4OQ1SfR!#<l0!s:'!#<l6O!#<l9R!#<l6S!#<l$R!{}-!sO'!#<l0N!t42N!#PL6!#RB$S4=!#<s-TO2S4>!#<s$4?!uS+1FQ4=!#<s-!$;P+!|t&JfK!#<s-!#hD&\!wp%SQ49!#<s6JO!#<s&47!s;+!tR$@!#<s8JO2Q4>!#<s1X!#<s0YO!#<s:!t$$A!s5+JO!#<s,I!#<sMX!#<s?!#S`$!#<s3T!#58$BQ2`!{7'!ts&4?!yl+!#<s,4@!#<s84A!uT0zQ4B!#<s24;!#<sKZ!#<s/J!xO&8fJ!|6&I!uC%!#<mOO!#<m/!#Eb$S4CO!#<p2O!#<p-!$<`/Q4D!#<p<VO2S4E!yE+!s5$FQ1SfQ!#<pKJ!#<p'M!#<p:!yB$GfO!#<p4T!#<p1M!#<p'RQ4G!#<p8I!#<pt!$7/^!#:,,X!#:,+O!#:,%HO2S4I!$7Q$!#:,HJ!#:,-P!#:,%JO2S4KfRfT!#:,~!#:,0MfLfIfJ!#:,;J!#:,;!s@'tfLfSfPfOfI!#:,+4<O!#:,,Z!#:,%Q!#:,-LfHQ1|fG!#:,3G!#:,-4<O2S4L!#:,%MfI!|u&H!#O~94IfMQ4KfHQ4<!#O~-H!|Y-!sC%!#_'$!sG%4<!#:84PQ1SfS!#:80!s:'!#:86P!#:89S!#:86T!#:8$S!td/S!#:86OO2S4M!sw0O!#:;34C!#:1-UO2S4N!#:1%!#_L&!#:1$C!#:1-OO!#:11KfL!#:1-!#v:%!#:1$LfTQ4J!#:1/t!#:$&H!#3a'!tI$P!#:$8KO2Q4N!#:$1Y!#:$0ZO!#:$:!t$$Q!s5+KO!#:$,J!#:$MY!#:$8s!#9w6UO2O2S4RQ2`!{%'!w7'O!yS+!#9w-P!#9w9Q!uK0zQ4R!#9w3L!#9wK[!#9w/K!x=&8fK!|$&JO2S4SO2S4T!#9}QP!#9}/P!#Ol8P!#9z-U!#9z0U!#9z<WO2S4V!y?+!s5$W!#Cn$!#5S$X!#9}FK!#9}'N!#9}:!y?$Y!$<6$!#9}0U!#9}1N!#9}'SQ4Y!#9}8J!#9}nQ1!#Om3Q!#Om'G!#Om$Z!#OmEQ!#Om'G!#Om&[O!#Om$Z!#Om7!#n[$!#Om$\!$7~$!#5N%\!#Od3LfE!#Od,LfEQ4[fU!#yF2!#<9\M!#<9,Z!#<9+QQ1kO4O2fOfN!#<3JL!#<3'4XO2fTfV!#;~~!#;~0PfOfLfM!#;~;M!#;~;!s@'tfOfVfSfRfL!#;~,SO!#;~,]!#;~%T!#;~-OfKQ1|fJ!#;~3J!#;~/!~`$]!#;~%PfL!~|&KO2S4^!#<%6!w^-[!w^,R!#@q%_O2fP!#@A+S!}l&`O2fKQ4S!#O]%w!z6&4!~@$!y{'S!#<K4!{-$V!#<K0!s:'!#<K6S!#<K9V!#<K6W!#<K$V!{m-!sO'!#<K0R!t42R!#O]6!#QS$S4a!#<R-XO2S4b!#<R%c!uS+1FQ4a!#<R-!$5J+!|m&NfO!#<R-!#g?&\!xH%WQ4`!#<R-3J!#<R&_!#69'!tI$d!#<R8NO2Q4b!#<R1\!#<R0]O!#<R:!t$$e!s5+NO!#<R,M!#<RM\!#<R73I!#<R6X!#4n$fQ2`!{U'!tj&4c!yZ+!#<R-d!#<R9e!uK0zQ4f!#<R3]!#<RK^!#<R/!x='8fN!|T&MO!#OKTS!#<L/!#E/$S4gO!#<O2S!#<O-h!#<O0h!#<O<ZO2S4i!y<+!s5$jQ1SfU!#OKKN!#<L'Q!#<L:!y9$kfS!#<L4X!#<L1Q!#<L'VQ4k!#<L8M!#<Lr!#8H~!#8H&QfPfMfN!#8H;N!#8H;!s@'tfPfWfTfSfM!#8H,^O!#8H,^!#8H%U!#8H-PfLQ1|fK!#8H3K!#8H/^O2S4l!#8H%QfM!zr&L!#MH8!#8E,\!#8E+S!#8E%mO2fQ!#8E+T!#8E%nO2fLQ4^!#Mx-L!{--!sC%!#\W$!sG%4^!#8S4TQ1SfW!#8S0!s:'!#8S6T!#8S9W!#8S6X!#8S$W!td/W!#8S6SO2S4o!sw0S!#Mx4!$2Q/YO2S4p!#8L%q!uL+!sN%!#8L,S!zV'3`!sn$[!x4$!t`&\!xA%XQ4n!#8A/[!#8A&m!~'+!t>$r!#8A8OO2Q4p!#8A1]!#8A0^O!#8A:!t$$s!s5+OO!#8A,N!#8AM]!#8A8Z!#8A6YO2O2S4tQ2`!{N'!w+'q!yH+!#8A-r!#8A9s!uK0zQ4t!#8A3l!#8AK_!#8A/O!x2&8fO!|M&NO2S4uO2S4v!#8GQT!#8G/T!#Mm8T!#8D-w!#8D0w!#8D<[O2S4x!y?+!s5$y!#A~$!#8DJO!#8D'R!#8D:!y<$z!$9'$!#8D0Y!#8D1R!#8D'WQ4z!#8D8N!#8DlQ1!#Mh3U!#Mh'K!#Mh${!#MhEU!#Mh'K!#Mh&|O!#Mh${!#Mh7{!#QA$BO2S4}!$4q$!#5>%}!#Mh3PfI!#Mh,PfIQ4|fY!#Mh2!#:X~!#:X%SfRfOfP!#:X;Q!#:X;!s@'tfSfZfWfVfP!#:X,uO!#:X,a!#:X%X!#:X-SfOQ1|fN!#:X3N!#:X/!|m$~!#:X%TfP!}1&OO2S50!#:[A_!#:[+V!#:[$51O2fT!#:[+W!#:[$52O2fOQ4u!#:[$!#_C$1FQ4vf[!x5,u!#:M4WQ1SfZ!#:M0!s:'!#:M6W!#:M9Z!#:M6[!#:M$!%+R-!sO'!#:M0V!t42V!#Kz6!#Mp$S53!#:T-\O2S54!#:T$55!uS+1FQ53!#:T-!$0b+!{#&RfS!t'&[!x;$!sD&\!xH%[Q52!#:_/p!#:_%5!$'{+!tI$6!#:_8RO2Q54!#:_1`!#:_0aO!#:_:!t$$7!s5+RO!#:_,Q!#:_M`!#:_8o!#:_6\O2O2S58Q2`!{U'!tj&55!yZ+!#:_,56!#:_857!uK0zQ58!#:_3~!#:_Kb!#:_/R!x=&8fR!|T&!$sQ$!#:YPW!#:Y/!#C1$S59O!#:\2W!#:\,5:!#:\/5:!#:\<^O2S5!$v'+!s5$!}a$Y!#:\KR!#:\'U!#:\:!y9$=fW!#:\4\!#:\1U!#:\'ZQ5=!#:\8Q!#:\p!#7,5R!#7,;!s@'tfTf[fXfWfQ!#7,+50O!#7,,b!#7,%Y!#7,-TfPQ1|fO!#7,3O!#7,-50O2S5>!#7,%UfQ!yW&P!#J_C`!#7&+W!#7&%?O2fU!#7&+X!#7&%@O2fPQ50!#J_-P!yk-!sC%!#Wb$!sG%50!#784XQ1Sf[!#780!s:'!#786X!#789[!#786\!#78$[!td/[!#786!uG$A!sw0W!#7;359!#71-]O2S5!%$%%5C!uL+!sN%!#71,WO!#711SfT!#71-!#nC%!#71$Tf\Q5@!#71-4!$+[&5?!|s+!tI$!%#x9SO2Q5!%#x2a!#710bO!#71:!t$$!%#x+SO!#71,R!#71Ma!#71741!#716]O2O2S5FQ2`!{Y'!w7'C!yS+!#71-!%#o95!%#o25!%#o35>!#71Kc!#71/S!x=&8fS!|X&RO2S5GO2S5H!#77QX!#77/X!#Jj8X!#74-I!#740I!#74<_O2S5J!y?+!s5$K!#@n$!#74JS!#74'V!#74:!y<$L!$3I$!#740]!#741V!#74'[Q5L!#748R!#74jQ1!#Jh3Y!#Jh'OO1O2S5M!#JhEY!#Jh'O!#Jh%5!~,$SQ!se&!wr/33Q5M!#N?$BO2S5O!$/5$!#5G%O!#Jh3TfM!#Jh,TfMQ5Nf]!#Jh2!#9H4T!#9H;U!#9H'Wf^f[fZfT!#9H,!t[$!#9H&e!#9H%\!#9H-WfSQ1|!~=$!#9H0R!#9H/!{R$!$~/&XfT!{n&SO2S5Q!#9KAc!#9K+Z!#9K%RO2fX!#9K+[!#9K%SO2fSQ5G!#IO%o!w/&5Hf_!vt,G!#9=4[Q1Sf^!#9=0!s:'!#9=6[!#9=9^!#9=6_!#9=$^!xf-!sO'!#9=0Z!t42Z!#IO6!#KE$S5T!#9D-`O2S5U!#9D%!#J>&!#9D$T!#9D-!$&<+!yf&VfW!#9D-!#^j&\!xH%_Q5S!#9D/F!#9D&R!#3''!tI$W!#9D8VO2Q5U!#9D1d!#9D0eO!#9D:!t$$X!s5+VO!#9D,U!#9DMd!#9D8E!#9D6`!}g%YQ2`!{U'!tj&5V!yZ+!#9D-W!#9D9X!uK0zQ5Y!#9D3!$~ILf!#9D/V!x=&8fV!|T&!$l'$!#9>P[!#9>/!#Ay$S5!$0M12lf[!#9A-!s[0Q5[!#9A<bO2S5\!y<+!s5$]Q1Sf]!#9AKV!#9A'Y!#9A:!y9$^f[!#9A4`!#9A1Y!#9A'^Q5^!#9A8U!#9An!#6i5V!#6i'Xf_f\f[fU!#6i,QO!#6i,f!#6i%]!#6i-XfTQ1|fS!#6i3S!#6i/QO2S5_!#6i%YfU!y;&T!#I3Cd!#6f+[!#6f%`O2fY!#6f+\!#6f%aO2fTQ5Q!#I3-T!yO-!sC%!#Ts$!sG%5Q!#6t4\Q1Sf_!#6t0!s:'!#6t6\!#6t9_!#6t6`!#6t$_!td/_!#6t6[O2S5b!sw0[!#I34Z!#6m-aO2S5c!#6m%d!uL+!sN%!#6m,[O!#6m1WfX!#6m-!#3'&\!xL%`Q5a!#6m/W!#6m&`!|W+!tI$e!#6m8WO2Q5c!#6m1e!#6m0fO!#6m:!t$$f!s5+WO!#6m,V!#6mMe!#6m8V!#6m6aO2O2S5gQ2`!{Y'!w7'd!yS+!#6m-e!#6m9f!uK0zQ5g!#6m3_!#6mKg!#6m/W!x=&8fW!|X&VO2S5hO2S5i!#6sQ\!#6s/\!#I38\!#6p-j!#6p0j!#6p<cO2S5k!y?+!s5$l!#@R$!#6pJW!#6p'Z!#6p:!y<$m!$,$$!#6p0a!#6p1Z!#6p'_Q5m!#6p8V!#6phQ1!#I13]!#I1'S!#I1$n!#I1E]!#I1'S!#I1&oO!#I1$n!#I17n!#L^$BO2S5p!$$s$!#5E%p!#I13XfQ!#I1,XfQQ5ofa!#I12!#9+4X!#9+'[fbf_f^fX!#9+,hO!#9+,i!#9+%`!#9+-[fWQ1|!}y$!#9+0V!#9+/!{6$q!#9+%\fX!{R&WO2S5r!#9/Ag!#9/+^!#9/%sO2f\!#9/+_!#9/%tO2fWQ5h!#9/$!#Y&$1FQ5ifc!vZ,h!#8y4_Q1Sfb!#8y0!s:'!#8y6_!#8y9b!#8y6c!#8y$!#3X,8!sO'!#8y0^!t42^!#Ho6!#Je$S5u!#9$-dO2S5v!#9$%w!uS+1FQ5u!#9$-!#}>+!yL&Zf[!#9$-!#\z&\!xH%cQ5!$vh/4j!#9$&!%n4+!tI$x!#9$8ZO2Q5v!#9$1h!#9$0iO!#9$:!t$$y!s5+ZO!#9$,Y!#9$Mh!#9$8i!#9$6d!}M%zQ2`!{U'!tj&5w!yZ+!#9$-x!#9$9y!uK0zQ5z!#9$3q!#9$Kj!#9$/Z!x=&8fZ!|T&YO2S5{O!#HrR_!#8}/!#A`$S5|O!#9$2_!#9$-}!#9$0}!#9$<fO2S5~!y?+fO2S60Q1Sfa!#9$KZ!#9$']!#9$:dO2S61f_!#9$4d!#9$1]!#9$'bQ61!#9$8Y!#9$l1tf\fcf`f_fY!#6P,rO!#6P,j!#6P%a!#6P-\fXQ1|fW!#6P3W!#6P/rO2S62!#6P%]fY!xz&X!#HVCh!#6M+_!#6M$63O2f]!#6M+`!#6M$64O2fXQ5r!#HV-!#Q0-!sC%!#Sz$!sG%5r!#6[4`Q1Sfc!#6[0!s:'!#6[6`!#6[9c!#6[6d!#6[$c!td/c!#6[6_O2S65!sw0_!#HV4|!#6T-eO2S66!#6T$67!uL+!sN%!#6T,_O!#6T1[f\!#6T-!#gM%!#6T$\fdQ64!#6T/y!#6T%63!|;+!tI$8!#6T8[O2Q66!#6T1i!#6T0jO!#6T:!t$$9!s5+[O!#6T,Z!#6TMi!#6T8x!#6T6eO2O2S6:Q2`!{Y'!tj&67!yS+!#6T,68!#6T869!uK0zQ6:!#6T262!#6TKk!#6T/[!x=&8f[!|X&ZO2S6;O2S6<!#6WQ`!#6W/`!#HV8`!#6T,6=!#6T/6=!#6T<gO2S6>!y?+!s5$?!#@9$!#6TJ[!#6T'^!#6T:!y<$@!$%\$!#6T0e!#6T1^!#6T'cQ6@!#6T8Z!#6TfQ1!#HT3a!#HT'WO1O2S6A!#HTEa!#HT'W!#HT%6!sZ$SQ!se&!wn/33Q6A!#L#$BO2S6C!#}M$!#3\$6C!#HT3\fU!#HT,\fUQ6Bfe!#HT2tf^fefbfaf[!#8h,{O!#8h,l!#8h%c!#8h-_f[Q1|!}]$!#8h0Z!#8h-!zr%D!#8h%`f\!{6&[O2S6E!#8kAk!#8k+b!#8k%FO2f`!#8k+c!#8k%GO2f[Q6;!#H:%b!vS&6<fg!v@,;!#8]4cQ1Sff!#8]0!s:'!#8]6c!#8]9f!#8]6g!#8]$!#T^-!sO'!#8]0b!t42b!#H:6!#J0$S6H!#8d-hO2S6I!#8d%!%TD&=!uq$H!#8d-!#zf+!y2&^f_!#8d-!#\%&\!xH%gQ6G!#8d-5<!#8d&F!~K+!tI$K!#8d8^O2Q6I!#8d1l!#8d0!%Nm1!#8d,!t$$L!s5+^O!#8d,]!#8dMl!#8d75;!#8d6h!}3%MQ2`fm!#8d0J!yZ+!#8d-K!#8d9!$O?-Q1zQ6M!#8d3D!#8dKn!#8d/^!x=&8f^!|T&!$]4$!#8^Pc!#8^/!#AA$S6!&Dj12lfc!#8a-!%&R/Q6O!#8a<jO2S6P!y<+!s5$QQ1Sfe!#8aK^!#8a'a!#8a:!y9$Rfc!#8a4h!#8a1a!#8a'fQ6R!#8a8]!#8aj!#5p$`f\Q1|f[!#5p3[!#5p/EO2S6S!#5p%af]!xB&\!#GZCl!#5m+c!#5m%TO2fa!#5m+d!#5m%UO2f\Q6E!#GZ-\!xV-!sC%!#Re$!sG%6E!#5{4dQ1Sfg!#5{0!s:'!#5{6d!#5{9g!#5{6h!#5{$g!td/g!#5{6cO2S6V!sw0c!#5~36N!#5t-iO2S6W!#5t%!$S2&!#5t$N!#5t-cO!#5t1_f`!#5t-!#et%!#5t$`fhQ6U!#5t/K!#5t&T!{^+!tI$Y!#5t8_O2Q6W!#5t1m!#5t0nO!#5t:!t$$!&O,+_O!#5t,^!#5tMm!#5t8J!#5t6iO2O2S6[Q2`fn!#5t0X!yS+!#5t-Y!#5t9!&NT26[!#5t3S!#5tKo!#5t/_!x=&8f_!|X&^O2S6\O2S6]!#5zQd!#5z/d!#GZ8d!#5w-^!#5w0^!#5w<kO2S6!$n_+!s5$`!#?Y$!#5wJ_!#5w'b!#5w:!y<$a!$#g$!#5w0i!#5w1b!#5w'gQ6a!#5w8^!#5wdQ1!#GX3e!#GX'[!#GX$b!#GXEe!#GX'[!#GX&cO!#GX$b!#GX7b!#K%$BO2S6d!#{V$!#5A%d!#GX3`fY!#GX,`fYQ6cfi!#GX2{Q1Zfbf^Q1|f]!#833^!#83/!z=$!%r|&df`!zY&_O2S6f!#86Ao!#86+f!#86%gO2fd!#86+g!#86%hO2f_Q6\!#86$!#VX$1FQ6]f!#km+6\!#8$4gQ1Sfj!#8$0!s:'!#8$6g!#8$9j!#8$6k!#8$$j!wW-!sO'!#8$0f!t42f!#F}6!#Hs$S6i!#8/-lO2S6j!#8/%!ua'!#8/$i!#8/-!#xX+!xW&bfc!#8/-!#ZP&\!s3$fkQ6h!#8//]!#8/&g!}n+!tI$l!#8/8bO2Q6j!#8/1p!#8/0qO!#8/:!t$$m!s5+bO!#8/,a!#8/Mp!#8/8\!#8/6l!|X%nQ2`fq!#8/0k!yZ+!#8/-l!#8/9m!uK0zQ6n!#8/3!%sBLr!#8//b!x=&8fb!|T&!$X7$!#8%Pg!#8%/!#@d$S6oO!#8+2g!#8+-!&]g06p!#8+<nO2S6q!y<+!s5$rQ1Sfi!#8+Kb!#8+'e!#8+:!y9$sfg!#8+4l!#8+1e!#8+'jQ6s!#8+8a!#8+h!#5X'_!#5X/fO2S6t!#5X%efa!x&&`!#FeCp!#5U+g!#5U%uO2fe!#5U+h!#5U%vO2f`Q6!%nY/`!x>-!sC%!#Q8$!sG%6!%nY5hQ1Sfk!#5c0!s:'!#5c6h!#5c9k!#5c6l!#5c$!%|I-!sO'!#5c0gO2S6!%nY0g!#Fe4o!#5\-mO2S6!%nY%6!%nY/6o!#5\-!%%t+!#5\%cfd!#5\-!#d'%!#5\$dflQ6v!#5\/l!#5\&u!{F+!tI$!%nP9cO2Q6!%nP2q!#5\0rO!#5\:!t$$!%nP+cO!#5\,b!#5\Mq!#5\8k!#5\6mO2O2S6|Q2`fr!#5\0y!yS+!#5\-!%nG96!%nG26!%nG36t!#5\Ks!#5\/c!x=&8fc!|X&bO2S6}O2S6!%nGR!%/V/fh!#Fe8h!#5_,7!%nG07!%nG=!sU$!$iJ+!s5$2!#?A$!#5_Jc!#5_'f!#5_:mO2S73!#}]$!#5_0m!#5_1f!#5_'kQ7!%nG9b!#5_bQ1!#Fc3i!#Fc'_O1O2S7!%n9Fi!#Fc'_!#Fc%7!%n9%7!%n9774!#J2$BO2S76!#yG$!#3X$7!%n04df]!#Fc,df]Q75fm!#Fc2!#7s&a!#7s/}O2S77!#7s%hfd!zA&cO2S78!#7vAs!#7v+j!#7v$79O2fh!#7v+k!#7v$7:O2fcQ6!%iU%!#UK$1FQ6~fo!uO+6!%iU5kQ1Sfn!#7h0!s:'!#7h6k!#7h9n!#7h6o!#7h$n!wA-!sO'!#7h0j!t42j!#FM6!#HC$S7;!#7o-pO2S7<!#7o$7!#lI&=Q1FQ7;!#7o-!#vO+!xA&ffg!#7o-!#YC&\!s3$foQ7:!#7o-60!#7o%79!}V+!tI$>!#7o8fO2Q7<!#7o1t!#7o0uO!#7o:!t$$?!s5+fO!#7o,e!#7oMt!#7o8~!#7o6p!|B%@Q2`fu!#7o/7=!yZ+!#7o,7>!#7o87?!uK0zQ7@!#7o277!#7oKv!#7o/f!x=&8ff!|T&eO2S7AO!#FPRk!#7l/!#@O$S7!#3'12lfk!#7o-C!#7o0C!#7o<rO2S7D!y?+!s5$EQ1Sfm!#7oKf!#7o'i!#7o:!y<$Ffk!#7o4p!#7o1i!#7o'nQ7F!#7o8e!#7og0Q1wQ78O2S7G!#5I%ife!ws&d!#F>Ct!#5F+k!#5F%HO2fi!#5F+l!#5F%IO2fdQ78!#F>-d!x+-!sC%!#PQ$!sG%78!#5T4lQ1Sfo!#5T0!s:'!#5T6l!#5T9o!#5T6p!#5T$o!td/o!#5T6kO2S7J!sw0k!#5W37B!#5M-qO2S7K!#5M%!':F/7B!#5M-kO!#5M1gfh!#5M-!#bg%!#5M$hfpQ7I!#5M/?!#5M&!%dq+!tI$M!#5M8gO2Q7K!#5M1u!#5M0vO!#5M:!t$$N!s5+gO!#5M,f!#5MMu!#5M76>!#5M6qO2O2S7OQ2`fv!#5M0L!yS+!#5M-M!#5M9N!uK0zQ7O!#5M3G!#5MKw!#5M/g!x=&8fg!|X&fO2S7PO2S7Q!#5PQl!#5P/l!#F>8l!#5M-R!#5M0R!#5M<sO2S7!%~I+!s5$T!#?2$!#5MJg!#5M'j!#5M:!y<$U!#{a$!#5M0q!#5M1j!#5M'oQ7U!#5M8f!#5M`Q1!#F<3m!#F<'c!#F<$V!#F<Em!#F<'c!#F<&WO!#F<$V!#F<7V!#Ia$BO2S7X!#wL$!#5=%X!#F<3hfa!#F<,hfaQ7Wfq!#F<1!#7a%AO!$?9&kfgQ7P!#7WAw!#7W+n!#7W%YO2fl!#7W+o!#7W%ZO2!sw%!#Ew$!%_o&7Qfs!u2,P!#7I4oQ1Sfr!#7I0!s:'!#7I6o!#7I9r!#7I6s!#7I$r!v|-!sO'!#7I0nO2S7[!sw0n!#Ez6!#Gp$S7\!#7S-tO2S7]!#7S%!#jk&!#7S$\!#7S-!#to+!x#&jfk!#7S-!#XX&\!we%sQ7Z!#7S/Q!#7S&Y!}:+!tI$_!#7S8jO2Q7]!#7S1x!#7S0yO!#7S:!t$$`!s5+jO!#7S,i!#7SMx!#7S8P!#7S6t!|$%aQ2`fy!#7S0^!y]+!#7S-_!#7S9!#^$-Q1zQ7a!#7S2!{u&!tU$!#7[Iz!#7[/j!xE&8fj!#7[%iO2S7bO!#F&Ro!#7X/!#@;$S7cO!#7[2o!#7[-!#w4/Q7d!#7[<vO2S7e!yG+!s5$fQ1Sfq!#7[KjO!#7[&m!#7[:!yD$gfoO!#7[3t!#7[1m!#7['rQ7gO!#7[7i!#7[c!#4z6x!#4z+o!#4z%hO2fm!#4z+p!#4z%i!#T2$!xD$gO2S7j!#E]-h!w_-fhQ7jO!#Oa$!sG%7j!#5:4pQ1Sfs!#5:0!s:'!#5:6p!#5:9s!#5:6t!#5:$!%W2-!sO'!#5:0o!t42o!#EZ4c!#5,-uO2S7k!#5,%!#`y&!#5,$c!#5,-!#m?+!#5,%kfl!#5,-!sa&!#5,$lftQ7i!#5,/`!#5,&h!zd+!tI$m!#5,8kO2Q7k!#5,1y!#5,0zO!#5,:!t$$n!s5+!}`$!#5,&j!#5,My!#5,8_!#5,6uO2O2S7oQ2`fz!#5,0l!yP+!#5,-m!#5,9!#Y_-Q1zQ7o!#5,9j!#5,M{!#5,/k!xE&8fk!{g&jO2S7pO2S7q!#50Q!#s%/fp!#Eb8p!#5,-r!#5,0r!#5,<wO2S7!$c++!s5$t!#>u$!}z%u!#50Fk!#50'n!#50:!yG$v!#zI$!#500u!#501n!#50'sQ7v!#508j!#50^Q1!#Ec3q!#Ec'g!#Ec$w!#EcEq!#Ec'g!#Ec&xO!#Ec$w!#Ec7w!#I-$BO2S7y!#v2$!z&%7y!#Ec3lfe!#Ec,lfeQ7xfu!#Ec0!#7D6z!#7D+qQ1!&&i$o!u,&7uO2fjQ7b!#7,$!#SR$1FQ7qfw!tZ,p!#6w4sQ1Sfv!#6w0!s:'!#6w6s!#6w9v!#6w6w!#6w$v!vL-!sO'!#6w0r!t42r!#E06!#G%$S7z!#7%-xO2S7{!#7%%|!uS+1FQ7z!#7%-!#s:+!wL&nfo!#7%-!#WJ&\!s3$fw!#9r$1!'yL%!#70'r!#70%!wP+r!wP$!|t+!t]$}!#7=8nO2Q7{!#7=1|!#7=0}O!#7=:!t$$~!s5+nO!#7=,m!#7=M|!#7=8q!#7=6x!{a$80Q2`f}!#7=0|!yn+!#7=-}!#7=9~!uK0zQ80!#7=9p!#7=M~!#7=/n!xY&8fn!#7=%!$OR$!#77Ps!#77/!#?w$S81O!#7:2s!#7:,82!#7:/82!#7:<zO2S8!$cj+!s5$4Q1Sfu!#EAKnO!#77&q!#77:xO2S85fsO!#773x!#771q!#77'vQ85O!#777m!#77c!~A$l!v`-fl!wi&kO2S86O!#N3$!sQ%86!#4S4tQ1Sfw!#4S0!s:'!#4S6t!#4S9w!#4S6x!#4S$w!tn/w!#4S6s!t42s!#4S381!#4I-yO2S87!#4I$88!uI+!sN%!#4I,sO!#4I1ofp!#4I-!#_j%!#4I$pfxQ1Sft!#4I372!#4I2s!#4I0!t]$9!#4I8oO2Q87!#4I1}!#4I0~O!#4I:!t$$:!s5+oO!#4I,n!#4IM}!#4I771!#4I6yO2O2S8;Q2`!~g$!tj,88!yd+!#4I,89!#4I88:!uK0zQ8;!#4I886!#4ILp+01@!#4L/o!x\&8fo!{a&nO2S8<O2S8=!#4RQt!#4R/t!#Dc8t!#4O->!#4O0>!#4O<{O2S8!%\x+!s5$@!#>M$!#4OJo!#4O'r!#4O:!yG$A!#x\$!#4O0y!#4O1r!#4O'wQ8A!#4O8n!#4O\Q1!#D^3u!#D^'kO1O2S8B!#D^Eu!#D^'k!#D^%8CO2Q1SQ!se&!wd/33Q8B!#H#$BO2S8D!#t@$!z$%8D!#D^3pfi!#D^,pfiQ8Cfy!#cC1!#`%$1FQ8=f{!st,!&XC5wQ1Sfz!#6K0!s:'!#6K6w!#6K9z!#6K6{!#6K$z!uf-!sO'!#6K0v!t42v!#Cx6!#En$S8E!#6U-|O2S8F!#6U%G!uS+1FQ8E!#6U-!#pt+!vf&rfs!#6U-!#Ue&\!s3$f{!#9F$!#6U3E!#6U2v!#6U0!t]$H!#6U8rO2Q8F!#6U0p+01A!#6X/p+01!y92!#6[,!t-$I!s5+rO!#6[,q!#6[L!tE%!#6^7D!#6^6|!{+%JQ2`!tn%!#6a/G!yz+!#6a-H!#6a9I!uQ0zQ8J!#6a9<!#6aPC!#6a/r!xh&8fr!#6a%!#u0$8K!#6^Q!&1Q/!#?]%S8LO!#6a2w!#6a-M!#6a0M!#6a<~O2S8N!yV+!s5$OQ1Sfy!#6aKr!#6a'u!#6a:!yM$Pfw!#6a4|!#6a1u!#6a'zQ8P!#6a8q!#6a`!w]%p!w]&!vN$QO!#Lj$!#4V%!%Q35xQ1Sf{!#4V0!s:'!#4V6x!#4V9{!#4V6|!#4V$!$Ai-!sO'!#4V0w!t42w!#C{4L!#4L-}O2S8!'`T%8!'`T/8L!#4L-wO!#4L1sft!#4L-!#^3%!#4L$tf|Q1Sfx!#4L4T!#4L2w!#4L0!t]$!'`_9sO2Q8R!#4L4B!#4L3!&tU1!#4L,!t-$!'`e+sO!#4L,r!#4LPB!#4L8S!#4L6}O!~8$V!#4L%C!#4L0S!yp+!#4L-!'`b98!'`b28V!#4L9Q!#4LPD!#4L/s!xh&8fs!{m&rO2S8WO!#QXRx!#4L/x!#D+8x!#4I-!%t?/Q8X!#4I;!#F5$2S8!#v<'!s8+Z!#>_$!#4OJs!#4O'v!#4O:!yP$[!#vl$!#4O0}!#4O1v!#4O'{Q8[!#4O8r!#4OZQ1!#D03y!#D0'o!#D0$\!#D0Ey!#D0'o!#D0&]O!#D0$\!#D07\!#GO$BO2S8^!#rF$!z%%8^!#D03tfm!#D0,tfmQ8]f}!$Gc2FQ8Kf~!sn,!'Z#5{Q1Sf~!#6R0!s:'!#6R6{!#6R9~!#6R5!yB$!#6U$!#[5-!sR'!#6U0z!t72z!#D,6!#E{$S8_!#6_,!#Au%S8`!#6b%a!uY+1FQ8_!#6b-!#oJ+!vf&vfw!#6b-!#UI&\!s3$!u6%1Sf{!#6e4f!#6e2z!#6e/!tc+b!#6h8vO2Q8`!#6h4EO!#6h2FO!#6h9!t1+c!#6k'vO!#6k,u!#6kPE!#6k8eO!#6k4!tH&O2S8d!#6n%F!#6n0a!#3,%!sr'!#6q'bO!#6q8!%EB-Q1zQ8d!#6q9WO!#6qOG!#6q/v!xw&8fv!#6q%uO2S8!uZ$!#6qO{!#6q/!#?y$S8!%f#12lf{!#6t-!$fq/Q8g!#6t?CO2S8h!ye/!s8$iQ1Sf}!#6tKvO!#6t&y!#6t9!y\+jf{O!#6w2!xW'!#6z-y!#6z'~Q8jO!#6z7u!#6z_0!wb&sO2S8k!#4a4|Q1S!#3a%!#4d-!s=-!#4g6|!#4g8!sX&!#4j7AQ2DO2!{1-!#5+-!#4p4{!t@2{!#DG4f!#4f1BO2S8l!#4f%m!u^+!sQ%!#4f,{O!#4f1wfx!#4f-!#]u%!#4f$x!u2%1Sf|!#4f4t!#4f2{!#4f3!tc$n!#4f8wO2Q8l!#4f4F!#4f3!+5D1!#4f0!t1$o!#4f'wO!#4f,v!#4fPF!#4f8s!#4f9!}%$S8p!#4f%G!#4f0m!{X&Q!#4f2n!#4f9!$KO-Q1zQ8p!#4f9k!#4fPH!#4f/w!xw&8fw!|&&vO2S8q!#4fS|!#4f/|!#DY8|!#4c-!$#D08r!#4c?DO2S8s!yb/!s8$t!#?6$!#4cJw!#4c'z!#4c=!yY$u!#v+$!#4c3B!#4c1z!#4c&!}s%8u!#4f8v!#4fXQ1!#D`3}!#D`'s!#D`$v!#D`E}!#D`'s!#D`&!xh$SQ!se&!wo/33Q8v!#G}$!v%$x!#qe$!z0%8x!#D`3xfq!#D`,xfqQ8w!vI%!$F238e!#6s3!vV%!#6_$C!#6v/!s@2!#6y5!sH%!#6|;C!#6|9D!#6|'C!un-!sX-!#6|0~!tC1f~!#Dn6!#Fg$S8y!#7-1EO2S8z!#7-%!#7n&!#7-$y!#7--!#oX+!vt&zf{!#7--!#V<&\!s3$!u<%!#:4&!#71284!#712~!#713!tf$|!#718zO2Q8z!#714!&|`%!#71,JO!#71=!t1$}!#71'zO!#71,y!#71PI!#71783O!#718E!{I%~!#71%J!#710!v\%!sr,!#71'!~P$!#715}!uZ0zQ8~!#719qO!#71OK!#71/z!xz&8fz!#71%!$IE$!#7-O!y#$!#6W-p!#@]'S90!wt12l!sC&!#7:'91!#7:/91!#7:?GO2S92!yk/!s8$3!zV&B!#7=KzO!#7=&}!#7==EO2S94p!#Aj%!#7@4E!#7@1}!#7@-CQ94O!#7@7y!#7@]!#4q,A!ul&D!#4q3!s@-!#4q9A!#4q<D!#4q9E!#4q'!'sh-!sX-!#4q/p!#MJ,!#690!#4w190!#4m1FO2S95!#4m$96O!#4m,90!#4m,!t/&O!#4p/{f|!#4p-!#^f%!#4p$|!u;%!v8%A!#4p4@!#4p1!t}%!#4s2!tl$7!#4s8{O2Q95!#4s4J!#4s3!'t?+!#4s5!t1$8!#4s'{O!#4s,z!#4sPJ!#4s8?!#4s9FO2O2S99!#4s%K!#4s/96p!#U&%!#4s197!#4s898!uZ0zQ99!#4s8!#4%$!#gY$!#4zML!#4z/{!y/&8f{!sw&zO2S9:!#4}VA!#4}2A!#E37!s@&!#4z+;!#4z0;!#4z?HO2S9<!yr/!s8$=!#?e'!#4zJ{!#4z'~!#4z=!yl$>p!#J1%!#4z4F!#4z1~!#4z-DQ9>!#4z8z!#4zVQ1!#E:2p+01B!#E='wO1O2S9?!#E=D!s^%!#E@&w!#E@%9@O2Q1SQ!sh&!w|/33Q9?!#Hd$BO2S9A!#rs$!zJ%9A!#E@3|fu!#E@,|fuQ9@!vM%!#E@1!#7?,C!tg&F!#7?3!s@-!#7?9D!#7?<G!#7?9H!#7?'G!u`-!sX-!#7?3C!tF5C!#E85p!#GF'S9B!#7L1IO2S9C!#7L%!#@h&!#7L$B!#7L1!,'L3~p+01!,'O-p!#W<,\!s6'!uQ%!#:g&!#7U3O!#7U5C!#7U3!tu$E!#7U8~O2Q9C!#7U4MO!#7U2!,'K3!#7U-!t1$F!#7U'~O!#7U,}!#7UP!,'=7Q8NO!#7U8!,'2$9G!#7U%!,'009D!v_$!sr,!#7U'EO!#7U8F!uZ0zQ9G!#7U8!#6R$!#7NL!,&d0~!y1&8f~!#7N%!$IK$!#7KSD!#7K2!#A>$S9HO!#7N5D!#7N-!&gx09I!#7N?!{H$J!yk/!s8$K!~%+!#7NJ~O!#7N%p!#5C$!#7Q;!yh$Lp!#BH%!#7Q4I!#7Q0!su$!#7T-GQ9!&h;9}!#7Tbp!#D7$!#4Q:H!#4Q9I!#4Q'!'hT-!sX-!#4Q3D!tF5D!#Dj4H!#4D1JO2S9M!#4D%!$|_%!#4D%H!#4D1!+Uk'!#4D%p!#3z&A!#4G1!'v:&!#4G&!tZ$I!xl&E!#4G4Z!#4G5D!#4G3!tx$O!#4G7p!#5d%9M!#4J4N!#4J3!'i:+!#4J5!t4$P!s8/@O!#4M,~!#4MPN!#4M8Y!#4M9JO2O2S9Q!#4M%O!#4M0Np!#U5%!#4M2O!#4M9!&|K-Q1zQ9Q!#D|>!#h3$!#4TMP!#4T-!wI'!ze+!,#V&~O2S9R!#4]VE!#4]2E!#E&;E!#4Z-!'S;/Q9S!#4Z?LO2S9T!y~/!s8$U!zl&G!#4ZJ!uv'!#4]'C!#4]=!y{$Vp!#x?&!#4]3J!#4]4C!#4]-HQ9V!#4]8~!#4]TQ1!#E16F!#E1'{!#E1$W!#E1HF!#E1'{!#E1&XO!#E1$W!#E17W!#H\$BO2S9Y!#sY$!zW%9Y!#E12p+01Afy!#E4+!s7&Q9X!vT%!#E71!#D80!#7$:K!#7$9L!#7$'!+qT-!sX-!#7$3G!vk1!tF&!#DS7!+~S%9Z!#751MO2S9[!#75%!'$Z&!#75$Z!#751!+qm2p+0!#GY$D!#751!+qv-!s6$!uT%!wv%H!#754i!#755G!#753!tx$]!#75;CO2Q9[!#754!+r>0p+01!+rA;!t4+^!s8/!+rG-p!$Dw&!#78L!+rM88!&R`%!#783!+rG$9_!#78%!+rJ09\!vh$!sr,!#78']O!#788!&x`-Q1zQ9_!#D_9RO!#71OS!#712CO!#71,!+r^%p!#uV&!#71TH!#712!+ra$S9`O!#745!+rg-9a!#740a!#74?OO2S9b!y}/!s8$c!zk&J!#74N!}Y$!#74&F!#74=!yz$dp!#BI%!#744M!#744F!#74-KQ9!x0$!#743!w7%!#77_p!#47$!#4O7M!#4O'!&6l-!sX-!#4O3H!t'5H!#DQ4`!#4B1NO2S9e!#4B%!%u<&!#4B$`!#4B1!#Jg+!#4B+Dp+01E!#4B1!th&!#4B'E!uG%!xU%I!#4B4t!#4B5H!#4B3!tx$g!#4B;DO2Q9e!#4B4R!#4B3!'_k'!#4B6!t4$h!s8/DO!#4B0C!#4BPR!#4B8!$$R:NO2O2S9i!#4B%S!#4B0!#Ru%!#4B4g!#4B9!%0&-Q1zQ9i!#DT=p!#gj'!#4LMT!#4L2DO!#4L,D!t$,CO2S9j!#4OVI!#4O2I!#DZ;I!#4L-!%Vt/Q9k!#4L?PO2S9l!z//!s8$m!zu&K!#4LND!#4L-G!#4L=!z+$np!#x$&!#4L3N!#4L4G!#4L-LQ9n!#4L;C!#4LRQ1!#D[6J!#D[&p!y5$1O2S9o!#D^HJ!#D^&!sa+O2S9pO!#Da$o!#Da7op!#H;&BO2S9q!#s=$!zg%9q!#Dd6Ef}!#Dd0Ef}Q9p!v^%!#Dd<N!#6x9P!#6x'!+e;-!s6$!#6x9K!vY1!s9$!#DI9!+r#%9r!#7,1QO2S9s!#7,%!%41&!#7,$r!#7,1!+eT2p+01Gp+01H!#7,1!+e]-!s6$!uT%!wa%L!#7,393!#7,5K!#7,3!tx$u!#7,;GO2Q9s!#7,4!+e}0p+01!+f$;!t4+v!s8/!+f--p!#=<$O!#7,M!+f489!~i$!#7,5!+f-$9w!#7,%!+f109!tO$!+f459uO!#7,8!%-R-Q1zQ9w!#DI9!%8wMp+01W!#6{2GO!#6{,G!#6{+!+|>%!#6xRL!#6x2!+fH$S9xO!#6{5!+fN-9y!#6{0y!#6{?SO2S9z!y}/!s8${!zk&N!#6{NGO!#6{,J!#6{=!yz$|p!#BA%!#6{4Q!#6{4J!#6{-OQ9|O!#6{:F!#6{V!x$+Q!#42'P!s@2P!#429!#Ko&!#E10!#D+2x!#3}1RO2S9}!#3}%!$5|&!#3}$x!#3}1!$iH+!#3}+Hp+01I!#3}1!$l-&!#3}&I!uG%!x8%M!#3}4=!#3}5L!#3}3RO2S:0!#3};HO2Q9}!#3}4V!#3}3WO!#3}=!t4$1!s8/HO!#3}0G!#3}PV!#3}8<!#3}9RO2O2S:2!#3}%W!#3}0~p!#Sj%!#3}1:0!#3}8:1!u`0zQ:2!#D+A!#g+$!#4/MX!#4/2HO!#4/,H!t$,GO2S:3!#42VM!#422M!#D+;M!#4/,:4!#4//:4!#4/?TO2S:5!z//!s8$6!zu&O!#4/NH!#4/-K!#4/=!z+$7p!#vb&!#4/3R!#4/4K!#4/-PQ:7!#4/;G!#4/PQ1!#D&6N!#D&-DO1O2S:8!#D&HN!#D&-D!#D&%:9O2Q1SQ!sk&!x0/33Q:!#JQ$O!#D&%::!#qo$!ze%::!#D&6Ip+01B!#D,0!s:%Q:9!vb%!$c~3!y\%S!#6a'!+l<-!s@&!#6a7O!vD1!s9$!#Cm9!+eH%:;!#6n1UO2S:!&%t%:!&%t/:;!#6n1!+YC2p+01Kp+01L!#6n1!+YL-!s6$p+01T!wL&P!#6n4K!#6n5O!#6n3!tx$>!#6n;KO2Q:<!#6n4!+Yu0p+01!+Yx;!t4+?!s8/!+Y~-p!$D$&!#6nL!+Z+89!&[86!tN&O2S:@!#6n%!+Z20:=!vh$!sr,!#6n'!&&i9:!&&i2:@!#6n8!#5_$!#6dL[!#6d2!+ZC'!s3$!#6d+!+o_%!#6aRP!#6a2!+ZI$S:AO!#6d5!+ZO-:B!#6d0B!#6d?WO2S:C!y}/!s8$!$Lv&R!#6dN!+ZX'p!#4V$!#6d;!yz$Ep!#B&%!#6d4U!#6d4N!#6d-SQ:EO!#6d:J!#6dT!w~+T!#3n9!#Jw&!#3n,P!#3n3:A!#3a1VO2S:!%4W%:!#nk&!#3a$A!#3a1PO!#3a4Lp+01M!#3a1!#\X%!#3a'M!vN$!wt&Q!#3a4U!#3a5P!#3a3!tx$H!#3a;LO2Q:!%4u5Z!#3a3[O!#3a=!t4$I!s8/LO!#3a0K!#3aPZ!#3a8T!#3a9VO2O2S:!%5%&[!#3a0Gp!#Rr%!#3a2!%5+9:!%5+2:J!#CQA!#f+$!#3kM\!#3k2LO!#3k,L!t$,!yx$K!#3nVQ!#3n2Q!#CQ;Q!#3k-!#Q=/Q:L!#3k?XO2S:M!z//!s8$N!zu&S!#3kNL!#3k-O!#3k=!z+$Op!#uZ&!#3k3V!#3k4O!#3k-TQ:O!#3k;K!#3kNQ1!#CO6R!#CO-H!#CO$P!#COHR!#CO-H!#CO&QO!#CO$P!#CO7Pp!#G-&BO2S:R!#pS$!zc%:R!#CO6Mp+01F!#CO0!s:%Q:Q!v`%!#CO9V!#6E9S!v&1!s9$!#C59!+Y2%:S!#6R1YO2S:T!#6R%!}d'!#6R$S!#6R1!#mk+!uJ,!x~$P!#6R1!+Nl-!s6$p+01X!w2&T!#6R4c!#6R5S!#6R3!tx$V!#6R;OO2Q:T!#6R4!+O=0p+01!+O@;!t4+W!s8/!+OF-p!$Ak&!#6RL!+OL89bO!#6R8!+OO$:X!#6R%!+OR0:U!vh$!sr,!#6R'VO!#6R8!+Ty-Q1zQ:X!#C59KO!#6HO_!#6H2!+Oc'!s3$!#6H+!$G/$!#6EST!#6E2!+Oi$S:!,661!#6H$!+Oo-:Z!#6H0Z!#6H?[O2S:[!y}/!s8$\!zk&V!#6HN!+O{'p!#4<$!#6H;!yz$]p!#HH%!#6H4Y!#6H4R!#6H-WQ:!{<$!#6H7N!#6HS!#3T&T!#3T4T!#Bs4Y!#3G1ZO2S:^!#3G%_!#3G/Y!#3G1TO!#3G4!~z$Q!#3G1Q!#3G1!sd$Y!wZ&U!#3G4m!#3G5T!#3G3!tx$`!#3G;PO2Q:^!#3G4^!#3G3!'Ms+!#3G5!t4$a!s8/PO!#3G0O!#3GP^!#3G8l!#3G9ZO2O2S:b!#3G%_!#3G0_p!#Qx%!#3G2`!#3G9a!#3G2b!#BsA!#ds$!#3QM`!#3Q2P!#3Q-P!t$,OO2S:c!#3TVU!#3T2U!#Bs;U!#3Q-!&4a0:d!#3Q?\O2S:e!z//!s8$f!zu&W!#3QNP!#3Q-S!#3Q=!z+$gp!#t+&!#3Q3Z!#3Q4S!#3Q-XQ:g!#3Q;O!#3QLQ1!#Bq6V!#Bq-L!#Bq$h!#BqHV!#Bq-L!#Bq&iO!#Bq$h!#Bq7hp!#FN&BO2S:j!#n{$!za%:j!#Bq6Qp+01J!#Bq0!s:%Q:i!v^%!#|L1!#6'&!+VQ1p!xP$!#BY8!+Oi%:k!#681]O2S:!%4l%:!%4l/:k!#681!#l@+!u2,!#B+$!#681!+F[-!s6$p+01!#:l&X!#684{!#685W!#683!tx$n!#68;SO2Q:!%5+5a!#683!+G/;!t4+o!s8/!+G5-p!$?e&!#68L!+G;89z!#689!+G>$:!%52&!+GA0:m!vh$O!#684!%529:!%522:!%529!#5%$!#6-Lc!#6-2!+GR'!s3$!#6-+!$E/$!#6'SX!#6'2!+GX$S:!'-j1!#6-$!+G^-:!%5D0:!%5D@_O2S:!%5D/!s8$t!zk&Z!#6-NS!#6--V!#6-=!yz$up!#Gl%!#6-4]!#6-4V!#6--[Q:u!#6-;R!#6-X!ve&!#BG2q!#351^O2S:!'vO%:!'vO/:q!#351XO!#354!s'$U!#351U!#351U!uz$!wH&Y!#353:6!#355X!#353!tx$x!#35;TO2Q:v!#354b!#353!&Jp1!#350!t4$y!s8/TO!#350S!#35Pb!#357:5!#359^O2O2S:z!#35%c!#350wp!#Q2%!#352!'wD9:!'wD2:z!#BGA!#ci$!#3?Md!#3?2T!#3?-T!t$,SO2S:{!#3BVY!#3B2Y!#BG;Y!#3?-!%B7/Q:|!#3??`O2S:}!z//!s8$~!zu&[!#3?NT!#3?-W!#3?=^O2S;!{V$Y!#3?7^!#3?4W!#3?-\Q;0!#3?;S!#3?JQ1!#BE6Z!#BE-PO1O2S;1!#BEHZ!#BE-P!#BE%;!t8$SQ!sk&!x&/33Q;!#Hs'2BO2S;3!#mS$!z_%;3!#BE6Up+01N!#BE0!s:%Q;!#Mz%!$?k<Z!#B59!+HO%;4!#5~1aO2S;!%2+%;!%2+/;4!#5~1!+?T2p+01Wp+01X!#5~1!+?]-!s6$p+01`!vb&\!#5~4D!#5~5[!#5~3!tx$7!#5~;WO2Q;!%2;5e!#5~3!+@1;!t4+8!s8/WO!#5~0V!#5~P!+@=8:C!#5~9!+@@$;!%2A&!+@C0;6!vh$O!#5~3;!%2A9;!%2A2;!%2A9!#4o$!#5tLg!#5t2!+@T'!s3$!#5t+!$Bs$!#5qS\!#5q2!+@Z$S;:O!#5t5!+@`-;!%2C0;!%2C@cO2S;!%2C/!s8$!%2C&^!#5tNW!#5t-Z!#5t=!yz$>p!#GH%!#5t4a!#5t4Z!#5t-_Q;>!#5t;V!#5tN1FQ;:!~p2bO2S;?!~p&@!~p0:!~p2\O!~p5!~K$Y!~p2Y!~p2Y!u]$!w'&]!~p5N!~p6\!~p4!tx$A!~p<XO2Q;?!~p5f!~p4!,Fa1!~p1!t4$B!s8/XO!~p1W!~pQf!~p9M!~p:bO!~p$C!~p&g!~p1@p!#PI%!~p3A!~p:B!~p3C!#ApA!#bf$!~zNh!~z3X!~z/X!t$,WO2S;D!~}W]!~}3]!#Ap;]!~z/!$xs/Q;E!~z@dO2S;F!z//!s8$G!zu&_!~zOX!~z/[!~z>!z+$Hp!#qA&!~z4b!~z5[!~z/`Q;H!~z<W!~zIQ1!#An6^!#An-T!#An$I!#AnH^!#An-T!#An&JO!#An$I!#An7Ip!#EG&BO2S;K!#l4$!z]%;K!#An6Yp+01R!#An0!s:%Q;J!vZ%!#y$9!+Gy$!#5^1!x[$LQ2!$Xm'!#5[$!sX%!+Ab$!#5e1!+8U2p+01[p+01\!#5e1!+8^-!s6$!t>$!vK&`!#5e4\!#5e5_!#5e3eO2S;M!#5e;[O2!s5/!sT$N!#5t4!+9>0p+01!+9A;!sm+O!s8/!+9G-p!$;J&!#5tL!+9M8:!u4$!#5t5!+9P$;P!#5t%!+9S01SQ;!,sm$!w#$O!#5|4!'2'9;!$`8-Q1zQ;P!#5|8!#4m$!#5rLk!#5r2!+9l'!s3$!#5r+!$@t$!#5oS`!#5o2!+9r$S;!/',1!#5r$!+9x-;!'2E0;R!#5r?gO2S;S!z</!s8$!$DT&b!#5rN!+:+'p!}A%!#5r;!z&$Up!#G%%!#5r4e!#5r4^!#5r-cQ;!'2c8!w7%!#5rL!#AD$Q!~]2!$z|+!~],!~8$]!~]2]!~]2]!u3$!vY&a!~]5f!~]6`!~]4fO2S;!$'x<\!~]1!sT$W!~]5j!~]4kO!~]>!sm$X!s8/\O!~]1[!~]Qj!~]9e!~]:fO!~]$Y!~]&k!~]4W!~]+e!~]6!$+79;!+v\2;Y!#A[A!#az$!~gNl!~g3\!~g/\!t$,[O2S;Z!~jWa!~j3a!#A[;a!~g/!+w'0;[!~g@hO2S;\!zF/!s8$!#dD&c!~gO\!~g/_!~g>!z4$^p!#pC&!~g4f!~g5_!~g/dQ;^!~g<[!~gGQ1!#AY6b!#AY-X!#AY$_!#AYHb!#AY-X!#AY&`O!#AY$_!#AY7_p!#E0&BO2S;a!#k4$!z[%;a!#AY6]p+01V!#AY0!s:%Q;!#Vn%!#\I1!#A&,b!#A&6!+@s2!w2$p+01`!#5K1!+2--!s6$p+01h!ut&d!#5K4!%'J6c!#5K3iO2S;b!#5K;_O!#5K/!sT$c!#5K4!{b$!#5K/!+2i;!sm+d!s8/!+2o-p!$9?&!#5KL!+2u8:!%'Y:!+2x$;e!#5K%n!#5K3c!#5K'!+3-5;bO!#5K8dO!#5K1e!#A&9ZO!#5AOo!#5A2!+3<'!s3$!#5A+!$>i$!#5>Sd!#5>2d!#5>;!+3E-;f!#5>0f!#5>?kO2S;g!z9/!s8$!{#'f!#5>N!+3Q'p!|d%!#5>;!z#$ip!#F:%!#5>4i!#5>4b!#5>-gQ;iO!#5>:^!#5>J!~8-!z-$a!~82a!~82a!ti$!v7&e!~85~!~86d!~84jO2S;j!~8<`!~81!sT$k!~85n!~84!+$D1!~81!sm$l!s8/`O!~81_!~8Qn!~89}!~8:jO!~8$m!~8&o!~84k!~8+i!~86!-yS9;l!~83m!#@]A!#`g$!~BM20!~B3`!~B/`!t$,_O2S;n!~EWe!~E3e!~E<e!~E/!'Ge/Q;o!~E@lO2S;p!zF/!s8$q!{4&g!~EO`!~E/c!~E>!z4$rp!#nk&!~E4j!~E5c!~E/hQ;r!~E<_!~EEQ1!#@[6f!#@[-\!#@[$s!#@[Hf!#@[-\!#@[&tO!#@[$s!#@[7sp!#D0&BO2S;u!#iZ$!zY%;u!#@[6ap+01Z!#@[0!s:%Q;!}b$j!#[62!sb,!th$c!#4w1!#;G&!#4w&dp+01l!uJ&h!#4w3;!%#O6g!#4w3mO2S;v!#4w;cO!#4w/!sT$w!#4w321O!#4w122O!#4w=!sm$x!s8/!++;-!ux$!#4wO21!#4w7;!%#^:!++D$;y!#4w$22!#4w3w!#4w'!++R5;vO!#4w8xO!#4w1y!#@19nO!#4mO3!#4m2!++`'!s3$!#4m+!#Fm$!#4jSh!#4j2h!#4j;!++i-;z!#4j0z!#4j?!sX${!z9/!,2{$p+01j!#4gN!++r'p!~e%!#4g;!y|$|p!#E>%!#4g4m!#4g4f!#4g-kQ;!%4_<b!#4gH!}t+e!}t2e!tP$!uv&i!}t5G!}t6h!}t4nO2S;!'@`1;L!}h/!sH$~!}h52!}h43O!}h>nO2S<0!s8/dO!}h1c!}hQ2!}h9F!}h:nO2O2S<1!}h&3!}h4~!}h+m!}h6!'A19<0!}h2<1!#?aA!#_+$!}rN4!}r3d!}r/d!t$,cO2S<!}uXi!}u3i!}u<i!}u-<3!}u0<3!}u?20O2S<!z:/20!}u+k!}uOd!}u/g!}u>!z1$5p!#lc&!}u4n!}u5g!}u/lQ<5!}u<c!}uC!u2'!#?\0j!#?\-`O1O2S<6!#?\Hj!#?\-`!#?\%<7!vc$Q!sk&!ww/33Q<!$/w'2BO2S<8!#gH$!zT%<8!#?\6ep+01^!#?\0!s:%Q<7!vT%!#?\1!#4O&!+3$-p+01h!xR$!u3&l!#4O4T!#4O5k!#4O22!v@$9!#?E;gO!#?E-!sT%:!#4[4!$BU%!#4[,6O!#4[<!sm%;!#4[-!'}B-p!$4#&!#4[L5!#4[8!&|+6!tN&O2S<<!#4[%6!#4[2<:!#4[&!|S%!#4[0<!'AC9<;O!#4[1<!#4[8<!#4QQ7!#4Q2!'}g'!s3$!#4Q+!$9Q$!#4NSl!#4N2l!#4N;!'}p-<!,,K0<=!#4N?3O2S<>!z9/!#{z$!{Z$!#4NN!'}y'p!~N%!#4N:!y|%!sL$!'~&4!xt'!#4N1j!#4N-oQ<?O!#4N:f!#4NF!}b+i!t>$!ud&m!}b5]!}b6l!}b4!zs$@!}b<h!}b1!sT$A!}b56!}b47O!}b>!sm$!$4-/hO!}b1g!}bQ6!}b9\!}b:!vk$S<!$4-%!{r$!}b1A!}b+1!}b6!/%%9<!$462<!$46BdO!}lR8!}l3h!}l/h!t$,gO2S<!$46Wm!}o3m!}o<m!}o/!$460<!$46?24O2S<!$46-24!}o+!+&{%<G!}rJh!}r/k!}r>!xb$Hp!#j{&!}r42!}r5k!}r-20Q<!$46<g!}rAQ1!#?@6n!#?@-d!#?@$!$4-In!#?@-d!#?@&!$4-%<!$4-7<Ip!#Bi&BO2S<K!#ea$!zU%<!$4-7ip+01b!#?@0!s:%Q<J!vR%!#?@1!#4L&kp+023Q<!,2^/;h!#4B5o!#4B35O2S<L!#4B;kO!#4B/!sT$!&:V429O!#4B2!$H71!#4B0!sm$N!#4B-!|H$!#4B,j!#4BP9!#4B8gO!#4B8!sQ$S<O!#4B%:!#4B3M!#4B'4O!#4B4LO!#4B8NO!#4B1O!#>~9!$2TP2;!#482!'w''!s3$!#48+!$6i$!#45R20!#45120!#45:20!#45-!%Hu/Q<P!#45?7O2S<Q!z9/!#Hi$p+022!#>~N!'w:'!}Q%!#42<!y|$Rp!#D3%!#4245!#424n!#42-3Q<!,4'8!w1%!#42F2SQ;q!}>520!}>46O2S<S!}><l!}>1!sT$!%6>42:!}>4;O!}>>!sm$U!}>/lO!}>1k!}>Q:!}>9p!}>:6O!}>$!'FG%2;!}>4T!}>+5!}>6S!}>:!'FR2<V!#>ZAhO!#>ZQ<!}H3l!}H/l!t$,kO2S<W!}KW1!}K31!}K<1!}K/!'Fn0<!'Fn?28O2S<!'Fn-!s8%Z!}N&3!}NOl!}N/o!}N>!z4$[p!#iL&!}N46!}N5o!}N/4Q<[!}N<k!}N?Q1!#>X522!#>X-h!#>X$\!#>XG22!#>X-h!#>X&!'Fy%<!'Fy7<\!z0&!#>X%^!#d3$!zS%<^!#>X6mp+01f!#>X0!s:%Q<]!vP%!$1,1!#4$$}!#4$52!#4$$<Z!#3q;oO!#3q/9O2S<_!#3q4=O!#3q2>O!#3q=!sm$`!#3q-!'p7-p!$-F&!#3qL=!#3q8{O!#3q89!wa%a!#3q%>!#3q3_!#3q'8O!#3q3!|/-!-Ur$!#3}6!+DC2<!+DC9<!'C^P2?!#3s2!'p]'!|x%!#3s'!$3|$!#3pS4!#3p24!#3p;4!#3p-b!#3p0b!#3p?;O2S<c!vg/;O!#>=&6!#3mN!'po'p!}q%!#3m;!z0$dp!#CJ%!#3m49!#3m322!#3m-7Q<!x&$!#3m7n!#3mI!|V,0!|e1:O2S<!&=u42>!|e4?O!|e>!sm$f!s8/0O!|e1o!|eQ>!|e8<4!|e::O!|e$g!|e&?!|e4e!|e+9!|e@!#JN$!|e7!-/b2<g!#=dAl!sq%!|oM@!|o2!#ak$F!#G3'!t$+!{]$h!|rW5!|r35!|r<5!|r/!#n9/Q<i!|r@<O2S<j!vt/<!|r+7!|rN!zj%!|r'3!|r>!z=$kp!#gh&!|r4:!|r53!|r/8Q<k!|r<o!|r=Q1!#=_66!#=_-l!#=_$l!#=_H6!#=_-!,dj%S<m!v]$Q!sk&!wq/33Q<!#e#$O!#=_&n!#bM$!zN%<n!#=_521p+01j!#=_/!s:&Q<m!vN%!#=_31CQ<A!#3@-<O2!#3=4!'vR3!u#3!#3=0=O2S<!%=T-!zK%!#3=+!$'9$!#3=L!'v[8<>!#3=9=!v~%!%=T%2B!#3=2!ue-=O2!#3I'<O!#3I>!s{$!#3I7!%=t2<!%=t9!~:%!#3?LC!#3?23O!#3?,3!#3?'!$0{%!#3<S8!#3<28!#3<;8!#3<-q!#3<0q!#3<??O!';x-!s5$!{z%:!#39N3O!#39,6!#39=!z9$rp!#BF%!#394=!#3946!#39-;Q<!$:L;22!#39A!|@-BO!|@3!'rF;p!#=-$S<s!s8/!t8$!|@-3!|@Q!'rO8<!$&~9!#H'$S<t!|@&C!|@>!}'$!|@&=!|@@!#I$$!|@7!/3@2<t!#<c@!#?]$!|JOD!|J34!|J/4!t$,3O2S<uO!|MV9!|M39!|M<9!|M/v!|M1v!|M@@O!|M0@!|M+;!|MO4O!|M-7!|M>!zF$wp!#eJ&!|M4>!|M57!|M/<Q<wO!|M;3!|M;Q!#<^7:!#<^,20!#<^$x!#<^H:!#<^,!sa%O2S<y!v[$Q!sk&!wl/33Q<xp!#@%&BO2S<z!#`,$!#<^%z!#<^65!#Hy$!#<^/!s:%Q<y!vL%!#<^1!#3#,!+27%!#3#,EO!#3#=AO2S<{!s8/7O!#3#06!#3#P!'nc8<!&nR%!#3#3!'nc$<|!#3#%F!#3#=AO!#3#+!'nw5!{4-!0ro%!#3#5!,GU2<|!#<A9!}p$!~uMG!~u3!1P]$!}w&7!~u,!$,w$!~rT<!~r3<!~r<<!~r/!-?]0<}!~r@CO!~r0CO!~r'>!~rO7O!~r-:!~r>!z9$~p!#AW%!~r5A!~r5:!~r/?Q<~O!~r;6!~r?!{o7BO2S=!$?p-28O!{o17!{oQ!'il8<!',n9!w^%S=!$?p&G!{o>B!{o-A!{o@!#4=$!{o6=0!{o2=!$@0A!#>v$!{yOH!{y38!{y/8!t$,7O2S=!{|X=!{|3=!{|<=!{|-=!$@00=!$@0@D!{|1D!{|+?!{|O8!{|/;!{|>!zF$4p!#Ja&!{|4B!{|5;!{|/@Q=4!{|<7!{|9Q!#;n7>!#;n-4O1O2S=5!#;nH>!#;n-4!#;n%=6!vY$Q!sk&!wj/33Q=5p!#?7&!uy$!#]^%!zG%=7!#;n69p+022!#;n0!s:%Q=6!vJ%!$#a1!~V6DO2Q<f!~G09!~GQH!~G9cO!~G9!'e&$=8!~G&J!~G>EO!~G,DO!~G?!0]2%!~G5!u`-!#>F2zQ=8!~S9=!~IRK!~I3;O!~I-;!~I,!#^m%!~FS!'e_22@!~F<!'e\-=!#Gp/Q=9!~F@GO!~F0GO!~F'B!~FO;O!~F->!~F>EO2S=:p!#HY&!~F4E!~F5>!~F/CQ=:O!~F;:!~F>!z_+j!z_:!'^n$=;!z_&K!z_>F!z_-E!z_@!&ip%!z_@!+5^2zQ=;!#:4A8O!ziRL!zi3<!zi/<!t$,;O2S=<!zlW!'_N22!'_N;2!'_N-=!$En0=!$En@HO2S=!$En/H!zo+C!zoO<!zo/?!zo>FO2S=!sL$!'_Q72F!zo5?!zo/DQ=!$En;2;!zo7Q!#:57B!#:5-8!#:5$@!#:5HB!#:5-8!#:5&A!vW$Q!sk&!wk/33Q=@p!#=T&BO2S=B!#Zf$!#:5%B!#:56=p+026!#:50!s:%Q=A!vH%!#N}3<t!}A,=>O!&hH%2M!}2>I!}2-H!}2@!0EQ%!}2@IO!}23!~v4!sI$!#9#9!+ZcP2O!}<3?!}</?!}<,!#[1%!}9S!'Y<22D!}9<!'Y9-=!,]B0=C!}9@KO!#9#/K!}6+F!}6O?!}6/!'Y6=2IO2S=Dp!#Eh&!}64!'Y642!'Y6-2GQ=D!}6<>!}6;!z54J!z5-I!z5@!&^D%!z5@!+%-2!z56!sI$!#8UA<O!#8UQ!'Rv22!'Rv-2@!t$,?O2S=E!zBW!'Ry22!'Ry;2!'Ry-=F!zB1F!zB@L!zB1L!zB+!'RsN2!'Rs-2!'Rs=2JO2S=Gp!#Eq&!zB4!'Rs42!'Rs-2HQ=G!zB<?!zB5Q!#8P7F!#8P-<!#8P$H!#8PHF!#8P-<!#8P&!{-$SQ!sk&O!#8P1Hp!#;m&BO2S=J!#Vu$!#8P%J!#8P6Ap+02:!#8P0!s:%Q=I!vF%!#K_3!|t1L!|t-K!|t@!0-1%!|t@MO!|tD!sI$!#8'9E!|jQ!'LW22!'LW-2!'LW+!w2&!|gT!'LW22H!|g<!'LT-=!1&j/Q=K!|g@O!|g1O!|g+!'LNN2!'LN-2!'LN=2MO2S=Lp!#=a%!|g5!'LN42!'LN-2KQ=L!|g<B!|g:!yg9!&Rl%!yg@!'sA2!yg6!sI$!#7]A!'E|R2!'E|22!'E|-2!'E|+2CO2S=M!ytW!'E|22!'E|;2!'E|-=N!yt1N!yt@P!yt1PO2S=O!yw&!'EyN2!'Ey-2!'Ey=2NO2S=Pp!#Df&!yw4!'Ey42!'Ey-2LQ=P!yw<!'Ey3Q!#7^7!'EY-2!'EY$=Q!#7^H!'EY-2!'EY&=R!}L$Q!sk&O!#7^1Qp!#:y&BO2S=S!#S7$!#7^%S!#7^6Ep+02>!#7^0!s:%Q=R!vD%!#q/4!|Q'=O!|ED!1f42!|E6!sI$!#7-9M!|;Q!'?<22!'?<-2!'?<+2!'?<X2!'?<22L!|8<!'?9-=!&^v/Q=T!|8@S!|81SO!#7-&!'?3N2!'?3-2!'?3=2QO2S=Up!#<p&!|54!'?342!'?3-2OQ=!%d[;2F!|57!y;4R!y;ER!y;=!xC+!'8RR2!'8R22!'8R-2!'8R+2GO2S=V!yHW!'8R22!'8R;2!'8R-=!/zM/Q=W!yH@T!yH1T!yH+!'8LN2!'8L-2!'8L=2RO2S=X!u%$!yH8!'8L42!'8L-2PQ=X!yH<!'8L1Q!#6U7!'8+-2!'8+$=Y!#6UH!'8+-2!'8+&=Z!vQ$Q!sk&O!#6U1Yp!#9n&BO2S=[!#Pe$!#6U%[!#6U6Ip+02!'8+0!s:&Q=Z!vB%!#kn4!{z0TO!{zDUO!{z<!zk%!{pM!'1^22!'1^-2!'1^+2!'1^X2!'1^22P!{m<!'1[-=!&7E/Q=\!{m@W!{m1W!{m+!'1UN2!'1U-2!'1U=2UO2S=]p!#@j&!{m4!'1U42!'1U-2SQ=!&mF;2J!{m5!xw=V!xw=!x#+!'&tR2!'&t22!'&t-2!'&t+2KO2S=^!y+W!'&t22!'&t;2!'&t-=!/D}/Q=_!y+@XO2S=`!y//X!y/+!'&qN2!'&q-2!'&q=2VO2S=a!u+$!y/8!'&q42!'&q-2TQ=a!y/<!'&q/Q!#5t7!'&Q-2!'&Q$=b!#5tH!'&Q-2!'&Q&=!-l2%=!-l27=!sR&!#5t&d!#NV$!#5t%d!#5t6Mp+02!'&Q0!s:&Q=c!v@%!#zd7!{a'=`!#5N;^!{KQ!&{w22!&{w-2!&{w+!#Jk$e!{KW!&{z22T!{K<!&{w-=!%hD0=!%hD?2[O!#5Q/[!{H+!&{qN2!&{q-2!&{q=2YO2S=gp!#?a&!{H4!&{q42!&{q-2WQ=!&oF;2N!{H4!#4x0!&tyR2!&ty22!&ty-2!&ty+2!'L$$!xPT!&tv22!&tv;2!&tv-=!0cX0=h!xP@\!xP1\!xP+!&tpN2!&tp-2!&tp=2ZO2S=i!u%$!xP8!sF$j!xS3!&ts-2XQ=!%mk;2!&ts,Q!#4s7!&tS-2!&tS$=k!#4sH!&tS-2!&tS&=l!#4s%k!#4s7kp!#80&BO2S=m!#LC$!#4s%m!#4s6Qp+02!&tS0!s:&Q=!xZ$!&tS7Q!#3K$!z{Mb!z{3R!z{/R!z{,!0FSU!wl$!z{3X!z{<!&mk-=!1eH0=n!z{@_!z{1_!z{+!&meN2!&me-2!&me=2]O2S=op!#>%%!z{5!&me42!&me-2[Q=o!zx<R!zx1!vm2!&eA22!&eA;2!&eA-=!-ts0=p!vm@`!vm1`!vm+!&e;N2!&e;-2!&e;=2^O2S=q!u%$!vm8!&e;42!&e;-2\Q=q!vm<!&e;'Q!~e8!&ds-2!&ds$=r!~eI!&ds-2!&ds&=s!~e&r!~e8rp!#5{&!~e$t!#Hq$!~e&t!~e7Up+02!&ds0!s:&Q=s!v<%!#@Z1!yG1[!yG3[!yG<!0-@-=u!yG1u!yG@b!yG1b!yG+]!yGO!&\f-2!&\f=2aO2S=vp!#:T&!yG4!&\f42!&\f-2_Q=v!yG<V!yG3!tr0!&R^-2!&R^=2bO2S=w!uz$!tr8!&R^42!&R^-2`Q=!$YU<!&R^%!{99!&R>-2!&R>$=!$YCI!&R>-2!&R>&=!$YC%=!$YC7=xp!~J'!{9$z!#BY$!{9&!$YC7Yp+02!&R>0!s:&Q=y!v:%!$n{4DQ=j!w@,]!w@>d!#x2$_!w=8d!w=5!&H%-2c!sp/!0;y$!wI9Z!wI-!sm$!&=/-2d!sm/fO2S={!sp<[O4!x9;!&<v-2!&<v$=|!x9I!&<v-2!&<v&=}!x9&|!x98!u>$!&<v'=~!#:E$!x9&~!x97]p!|@$!x90!s:%Q=}!ur%!x92!t2$a!vJ/g!vJ/i!w9>^!vG'!s^%h!s^/jO2S>0!sa<_!%KW'!w$2!&#C-2!&#C$>!&vCH2!&#C-2!&#C&>!vs$SQ>!&vC7>1p!#4c&BO2S>3!#47$!w$%>!&vC62ap!z'$!w$0!s:%Q>!{N$!&#C3!v;$j!v;/l!vs>bO4fi!%O$'2ep+02!%t[%2!%t[-1F!':a$2!-By+!sK%!%wx$!2ew%2GO2S>!wm$C!wp,!&-x,!sZ%!%m]$!|N+q!w_$@g01@5S>5!tY&hg01A2S>6f1O1O3g01B?S>7!39U$>8O3O1Q2fQ1?!~g$!sg&BaS>9!sg&iQ>6f2!sb&CoQ1?f0O2S>:O3i231bpB01!#;R$!#:9$i241apB112!}G<k!yE/a!yE%;!yEIk!yE/!0iB%S>!%&6$Q!sk&!yE3;!sR%!yE'=Q=!,yJ+>=!yE7fp!{T$!yE0!s:%Q><!wR$!$/N5wp+030!xF2!%b;$Q!x;332!vc%>!x>/!%eM$S>?!xA3Q!x<+kQ!x7'Q!x&8Q!w}+l!w}+Q>:O3!wl3!wg/1FQ>?!tq53!z-3o!z-8!tk,l!tkLm!tkG!yR9o!yR/e!yR%!$GLIo!yR/!0ME%S>!$GL%>!$GL7>@!sR%!yR'BQ>0!yR,!$GL7jp+02c!yR1!s:%Q>A!vv$!$5z6!yR$!yB:6!wO232!wOBo!wOK30!wOGg01DQ!uB%,2A!ta$7p+038p+02WO5!u8$!2zoR5Q2n!2zoBO1S>!%<c-37O2S>DO2g01EiS>E!#H[%iQ2!2uS&!v+'CQ2B!y#$S>FO1S>G!s<'!sW$j!sW$S>H!2vA$FJS>IQ2BQ2xQ>!$;r'2A!s3,O3!v/%g01FgS>J!s@'!#V,%!y3%K!~X'wQ2A!t8&k!t8&!'mj$S>M!sZ%>!,|A&!s}+GNS>NQ!sN&Q20!u6&2S>O!z,&2B!s},l!s}&!%ZB$S>QO2!}}$Q!sZ$!s}-H5S>RQ!sN&Q>F!u}'x!so&m!so&!+ng$S>T!vS$!se,[S>UQ!sD&!se-!tV'n!se&!-o:%>V!sb'!vi$!s<%S>W!sZ0o!sZ&!0oC&CQ>EQ!wF$f!~+$!#xq%!wy+!sA%!}b$ZQ28Q!wq,Z!wq/Z!wq2Q>J!s;'Q!wa2!sx%3O2S>!&]e$S>\!w^&\!w^0Q>NQ!sI&Q!wN2!sj%4O2S>!2QS$S>!/m3%>^!wK0Q>RQ!sI&!wF0!sg%5O2S>!&[[,!sZ'UQ!s<'!w;/!sZ%6O2S>!0/<%>`!w80!0/R&!sT-!|B$a!w2/!#I_/3FO2p+03AO2S>bQ2{!|R0{!|R&cO1S>d!s<&!sf1G!sf%!ux$e!wf'{!t\$e!#JY$!wf%!s3'!wf0!s;%!|T'{O2S>f!wq0!t:1H!t:%CO2S>g!sV&h!x$&h!t-&!x$-g!t++!u?%2S>i!x3'{!t+5I!t+%DO2S>j!t+&!%eq%>k!xB5!sI%Q>c!xB,!sv1J!sv%EO2S>l!sv&m!xT3l!sl3!td3!$GS$3FO2S>n!sl&oQ>n!xf0!s?'p!si8L!si%GO2S>q!sP&r!x{%!s>$!'={$!xd,G!xd&sO1S>t!s<%!wE$!xM'GQ2x!s7&!28_%A!s5/!xQ-!s=,!xS'!tT$u!xS/!wB$!s?&vO2S>w!x?$!-;K$O2S>x!xB+!sQ,!x3$G!xD&y!xD'G!su&!2R+$S>!,RQ%>z!x,3!sK,Q>s!x/+!w6$!'A%+!wm+!s>-!sT,!t7$!+L3$S>{!w-%!wZ,!sC/|!sV,M!s9&}!wE,!2'#&!wE+C!wE&~O1S?0!wE,S!wE'!ty'!+>H$!wE+!s5'!wE2!+>n&!wE%CO2S?1!wE3!+2J$S?!ss$0Q?2!sq&!w?0!+2o&0!tq&2S?3!w?'!uV'U!so&!%8L%?4!w?7!sK%Q>~!w?0!'|W$S?5!wB5V!sW3!t:$!1LL$!s0$!w?2!s@%S?6!sS,X!s9&7!w?,V!#9_0!s_&!#9W+!s7&B!w%-W!#9[4!s=,!#9]1!tD&BO2S?8!vv&!+E-&S?9!vy0X!#9Z6p+0!2hJ%S?:!vn&:!vn7Y!#9T3p+03!#;B$S?;!vn5Z!#9Q3p+03!#;/$!s0$!vn2!#;l%?<!sS,!#;o$S?=Q1Cf5g01IAS?>g01I[S??g01JAS?@!#AS&!v;$eS?AO1S?!1Bm$~!#dE%!v-&Cf=Q?>Q??Q!s\&!{@%?1eS?DO1S?E!vz+f!vl%f8!sK&S?FfE!sc1!#4D$>ueO1S?G!s`,@!s`%@!#3a&?HfM!s`1!#:O$>feS?!2Tc'Q!1|>$S?JQ20fH!sK&fUQ?A!sI/PO2S?KQ20!1{a%O2f]!sI$S?L!sL,XO2S?MQ20!11T%O2S?Ng01JbS?O!$Qr93!0/B$?PQ2aO2S?Q!$HY%!$&O&?PO1S?RQ1zQ!#SV%?S!s3$b!s3%Tg01KIS?UQ1!#iQ$VQ1z!3?%$KnS?VQ?QQ?Sg01LPS?W!sK$!s%%!#uL$Cg01M6S?X!s\$!s%$28g01MVS?YQ?PQ?RQ?!y_$?RO2Q2a!tW'!s<&!te-ZOBQ2b!tj'!sF-!tx&[O<p+01HO4Q?TQ!v/&!$5`13_!v+%\!$x463!&ou$?]!$n$$3n!s~%!#Bz%1zQ?\O1S?_!vX']O1S?`!tQ$!sV+1S?!w,$bO2S?cQ!vU4Q?VQ?\Q?_!ul'_O2Q?^Q?bQ!v\7Q!vW1Q?YQ?]Q?`!sd'`O2!tK,Q?a!s>'aO2OB!v-%QO4Q?c!v--!}]$nO2S?dQ!%@d/3oO2S?e!ue,dO1S?f!ue$!3j1$Q1z!sN%!v7$gO2S?h!uZ:dQ?f!t\'fO2Q?eQ?g!uZK!tb&!tE+!xZ&!s4%O2S?i!tU$!t],!x|+!tm+!uu'ZO4Q?hg01N9S?jp+040O1!#6g%!sU$40O1O2Q?j!z5%!s@'!z5+k!sA$!|d3!&],$?l!sX/?l!sp+`p+043O1!sw0!s;,!sL&b!sE0!{,&m!t>&!wn$44O2S?n!t40n!sf+!z~24!#W=$?o!sU0o!sU;!~x'p!sU0pO1O2g01N^S?qQ2:!#N0$?r!#>C&:O2S?s!sW&!#SB$!s?%<!#9P&S?t!s/'u!sN'!s\$vg01OFS?wg01ObS?x!t,%f1O3pB0000i252HapB0125S?yQ?vQ?w!si'<O2S?z!t$%pB1!sI${f1!#7%0!%hS$?|Q?seS?}O1S?~Q?t!z&,!s%&Og01PFS@0g01Q2S@1g01Q^S@2!#4`$RGS@3!s1%S0S@4!s1&QS@!3ch%2S@6g01SoS@7!sw$i!s%-kO1S@8O1S@9O1S@:O1S@;O2S@<O3S@=Q!sY&jO2S@>O3Q@1Q!tG$Q!sr/@;O1S@?O1S@@O2S@A!sD&@?O2S@BO3g01TXS@C!sb4j!tn%DQ@>O3S@Eg01UDS@FO!#[=%OQ@0!tB$>Q!sd'g01V0S@G!s1&YS@HQ1!$x8$S@I!so&J!t80@:O2S@K!s:19O2S@L!s4'8O2S@MO3S@NO3O3Q!tQ%!tO8Q!t+,<!s/'3!s+$6Q@LO3S@O!uX'kO2S@P!#sJ%!sy'XQ@0O1!#s_&1!s4$g01WBS@Q!sm$!s+3g01W`S@RQ1CO1f5g01X>S@SQ1Cf3O2S@TO4f5!sW'!sL'Q!sG%5O2S@UO4O4f2!sC'O4f1!sU5!tD/!sk24O2S@V!t4%!si'O4O4g01X\S@W!s9$g01Y:S@Xg01Y^S@Y!s;'ZIS@Zg01ZhS@[Q@[g01[HS@\g01[hS@]Q!sQ&Q@ZQ!sG$Q!sB$\LS@^!sB:]0S@_!v7%][S@`!w2$wO2S@ag01^>S@bg01^eS@c!sA$!{o,d!u'$_HS@eO7Q!t/9Q!t&$Q@dg01_hS@fQ!t0%!yx%gO4Q@eO7O7Q>7Q@[O1Q@X!sm9X!u5:`OS@h!sY9!t_@gg01a3S@iQ@a!tT'6S@j!tW,!se>g01aZS@k!sp%Q!v8&6O2S@lO3S@mQ@ig01b=S@n!sJ$!sP2!#cU$IO1S@!#:R$3Q@dO3!tV'8!v+D]!uhVaQ@b!tO'!3Y~$T!#:1$S@p!tH&!shBpQ@fQ!w{dQ!w'JQ!vZ&!u$%VO2S@q!yT';O2S@rO3Q@i!sM'mQ@p!va~!va$!|'%!#?t&!vn$q!vYIq!sS$!sf%NO2!va6]!tumg!t;$m!thIm!th-!4'+7!4-+2@sO2S@t!u9,!~XBQ!|r07O8!s$'g01b`!sa,\O2S@ug01cBS@vf0f2Q?>g01d4S@wg01dTS@xO2S@yQ2>Q!s9$e4f0f2O2Q@xO3dg01e!#4m%f1O3S@zO4S@{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!$Ad$:i2;4__x!#oZ$;i2<4__x4!s4$<i2=4__x5!s4$=!tU$!s%/!#O1&!|~$|Q20f!$$6'>Fg01f?S@}!#Au%@!#WZ&!#i3%`f3!#V=,!sq+5!#QO$!%Oh'!s]+28f6!#C%%8Q>]f7!sd5!44X%6O2Q1Ff6Q!,o#,!#ty$BQ>!';k%>_Q@!/&@$!t+$f6!#\Y$A0!#rP,!s+;129!s+$:!s+$;!s+$<!s+$=f0fbfhp+03hfafif@fgf?fnp+03dO:i2>7__arith!w]$>i2?7__sat98!s7$?i2@!s7&7!s7$@!s='A5cstr6!s5$Ai2B!s5$5!s5$Bi2C!s5$4!s5$Ci2D!s5$3!s5$Di2E!s5$2!s5$Ei2F!s5$1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I4LEN!sB%Ii2J3LV!s3%Ji2K2B!s2%Ki2L2H!s2%Li2M2H!tf%Mi2N3H1!s?%Ni2O3H1!s@%Oi2P3H2!s@%Pi2Q3H2!s@%Qi2R2!uN&Ri2S2q!uK%Si2T3H2!vD%Ti2U3H2!v@%Ui2V3H2!v8%V!sk'W3H2!s`%Wi2X2!v9&Xi2Y2q!v6%Yi2Z3H2!s3%Zi2[3H2!vA%[i2\3H2!v?%\!tr']3H19!s3$]i2^2!v|&^i2_2q!s^%_i2`3H1!tr%`i2a3H1!tr%ai2b3H1!tr%b!s+$Oi2c3H1!tf%ci2d2!wg&di2e2q!tK%ei2f3H1!t9%fi2g3H1!sL%gi2h3H1!sM%!yc%Ni2i2H!tq%ii2j2!xQ&ji2k2q!w2%ki2l2H!tp%li2m2H!to%mi2n2H!tn%n!s+$Mi2o2H!tm%oi2p2!y8&pi2q1q!s1$qi2r2H!tk%ri2s2H!tj%si2t2H!tK%!#4,$Li2u1H!s1$u!}D0!$#h$!/]l$1F!s5,!}R0Q2A!s@-2!#s#&O2SA1eQA1g01f\!#Om'9p+02op+034p+032fDf@Q!#\><9O2SA2O2SA3!#\A$A4!#\A1A3O1SA5!#SK,A6!#R@,A7!#V18A4QA6!#UxJA3QA5!#UL%A5!#\$1!#[p2[O<fXO4QA7!#[]:0O!uH$8!#[]7!#Pc$A!+%@%3!3Ju$A:!#Xv'A8O1SA;!ut'9O1SA<!#UH'!sV$1SA=O2SA>O2SA?!uv:8QA;!uI';O2QA:QA>!v/L9QA<!sd'<O2SA@!tN,QA=!sA'=!#Xi$faO4QA?!#[]2?O2SAA!#[]1@O2SAB!ue,AO1SAC!#[]4!%-=$ADO2SAE!uZ:AQAC!tY'CO2QABQAD!#[][i!tE$!tM,!#[M/!%/9$BO<fjO4QAEQ?jp+03A!#[E03AO!#[E-!#[59!&&R$AF!#Xy-AFO!#[5-3D!#[55!s;%!#[5,!#Z}03EO2SAG!s|0GO!#ZN:!#fp$AH!sU0HO1SAI!sX:!}b$JO2SAK!s[0KO!#['$h8SAL!t%$!#p4$!sH$!t9&!sU&2CO2SAM!s4'A!uK$!#rA/!#?8%!so%!$5f&!so'@!so,BO2SAN!so0!,&2&!so2!#4k$37!#4k'!u/%!s;'O2Q!sn-!s>&9!sS&SAO!sv2?rQ?uQ?yQ?{g01hiSAP!#|p'!sk%>j!tt,{O2SAQ!s?'p!u[8!-#F&!u['D!se,GO2SAR!u[0!3vD$!so2>E!#|h&Q!$%S'>qQ!$%:/q!#mi'r!$%21qQ2{!#^7$g01iZO2SA!2,M&!u-%r!#_~$>r!si&g01j@SATg01j\SAU!#}|1M!#qr$HO2SAV!td&Ep!#|n'SAWQ!#}c-IQ!#}c1I!#pE'v!tx,SAX!#u:%!sP$!tp$>xQATQAUp!#|2,E!x0&B!x]'!$15'!s>%CO1!#vY-!s</!$19'!s:1SAY!vO1!sE/Q!vI1AYO2SAZQ20QA!%'c'!tr$!s\&D!te+!v0$O!tr1p+03PQ!#xH1!+y0'!xo%!$6$%A[!#xK3P!t^6[!x%%A[!t[0p+03Q!tV/!#{O%!#}{-V!tV'CQ?5!tL+!#{b%A\!tL4VQ2C!tL3!$4;%A\!#vD&!tL+!#{_$f0Q?wQ?vfCf0f!$ge&4SA]Q?vQ?z!$=L$SA^fDQ?|O1Q?tp-0!s%+Q!#L}2!s%5!#aS$!#aM'BQ@E!#`v%SA_!sE&A_!#a$-!#`~&Q!#`y9!#_a'6!#_a%9O2SA`O4f;!#`L,2!sS24!si1!s_$;O2SAa!s]0!s2-SAbO4!#a>-!s`-7O2SAcf3!sA6:O2SAd!s{=e!s7%!sX-8O2SAf!#ao-SAgO4O4Q!#am%!#X;Pg01l6SA!#^|7f=O6!#U/A!#Z6$!tb$iQ!#`g+!z2$j!#[jc!#`bUAj!#Vi06SAk!#\XI!uB%TO2SAl!#\B,k!s}'!#`E'!#^w$7O1SAmO1SA!#xy$AoO3QAi!#\md!wS:>O6SAp!u:HIO2SAq!#`7~!#`75!vR4!#cq+HQ15Q!vJ%!0YR$3SAsQAqO3SAt!#`<c!#^\\!#`F&SAu!w<;?O6SAvO7!sF;@O6SAw!v|F!#b2D>C!#b,%!vS$35O2SAx!tp+y!t0`Al!t$$d!#aE&!sr^g01lZSAz!s}$x!#al<!$N31!4Sp%SA{!s,%|!#b+,A}O1SA~!y/$B0!#hq,]O2SB1!uz'B2!w+aa!{x$!t$$Am!#eV'SB3!s}a!{Y$B1!v$,A|O1SB4O2SB5O3Q@bQAl!t;+6!x6ai!#55/SB!z7aAq!su2!};Cg01m=SB9!vEV!~~$!yM&l!#8w&3O2SB:O3SB;O!#hxG!sl8@O2SB<O3SB=!#5E'SB>!#4gL!|%-SB?!#hl+!s$3Q@uQ!#he%@yQ@zO!#[8$!#[P$!#[b$8!#gZ$!#gR$!#gJ$!#gB$!#g:$i2v4__x6!s4$vi2w4__x7!s4$wi2x4__x!sh%xi2y4__x!sp%yi2z5__x10!s5$zi2{!s5$!#hp${i2|4__p!s4%|i2}4__p!#B}$}i2~4__p!#h~$~i304__p4pB0130!#B}QEf;!#h;%!#DM$>~Q!#h~'B@!#gA%5!#E_'f<O2SBA!#hI1f>Q20f!'Rf'!#i#&f4!#Go'f=O2SBBf8!#i%1!#^E%f<O2fAO2!4>w&>!t7$Q1Ff9!4s;%Q1Sf>QA~O2SBCf9!$,}&f>O2SBD!sl$8f;QB4O2!sa$!tO%?!#iJ$BEQBEQ!/5P'<Q1Sf?!$|d$3!s:2!-_C'Ff=f>!#j%E!s+S!#jY=!s+$v!s+$w!s+$x!s+$y!s+$!#HY${!s+$|!s+$}!s+$~pB1130f0!#aa13O!#aa-!v`$!s=+@s!#R?'?:O2SBF!#R?/!#JJ$SBGO2!#Lo%!s8%!s3&!%S>&!t4,!$_<+^!#Q/$XQBGQ?:!sa$p+03]!#QS-!sJ&Yf5f6f8f9fUfVfap+01Bp+022p+02:p+02>p+02!s:$FOL!}@$>i318__sat100pB2131i32!#mF%9!s7$2i332zh!s2$!#g]%!s+$g!s+$!#gO%!s+$i!s+$l!s+$m!s+$!#fw%!s+$o!s+$!#lu$s!s+$!#fH%!s+$u!s+$!#nZ%p!tF$p!t]&4!to'1!s8$4i35!s8'!sJ%5i36!s8'!tp$3!#o;%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#go$I!s+$J!s+$K!#PT%4!#W%0p+035!#W'-!s7&{!#R+,!s5'!#P[1!s=%Q!$Y:0p+036!#YJ$BH!}:%B!$FB&!sd'N!sK,Q!$Xr0p+037!sd&I!z@%BI!$KK6!sK%!$X]-p+038!#[%%!$KH28!sT3!t7$9!s<$!s0$!$KH1!s@%!sP,:!s6+!$]g3@!sh%;O2!vv1!sM2A!sM%<O2SBJ!#[:/BJ!w3,!s3,!#Wq-!s;&Q!$]C?!$Mb%=O2SBK!v`&L!wF&L!wF3Q!sI&Q!$]8?!$RM%>O2SBM!sy&!+<-%BN!w[3Q!sI&!$]8=!,mx$3?O2SBO!wp6Q!s<'!$]5<E!si%@O2SBP!sS%BP!x'-Q!s<'!sc%!$bA&!x#&bp+038!#\b99!#\b79!#\b+AO!#\P6!sG'!$ft2!sD%:!#]5&BQ!wR&!%ps&!wR,!sP1!$fx2!sD%;!sn+!%C1%BR!wG4!sP1!$f|/!sA%<!#8=-!w<,!sC2!$g$-!sA%=!s^+!s5'!w8/!sJ3!s_->!s;-AWQ!#aS/O2Q!$_~->z!#cE%z!#di/!#32%!#an&!$_`3!$^e$SB!,5/%BS!#326!$_22>|!#3$4L!sJ3}p+03M!~v2!$_6$!~v,!3bg$SBTQ!$[,'S!#`34TQ!$_01T!$Vn'!#6S4!$^5%!$^s-?4!v:%?4!#kK/!v:&!#aL&!$^[,A!+NN%A\!v,7!$]u2?6!v,5W!sJ37p+03X!v,2!$]|$!v,,Y!#>T%U!v,,!$]B$SBV!#dm/X!#dm2!$WC&Q?!#D,,SBW!v3&X!|q/BF!v'$:!|W3p!$]2,!$]p3!$]5%B!+l=%BX!v87!$]?2?<!v85[!sJ3=p+03\!v82\!{s-p!#@l$!s6&?BQ?CQ?EQ?FQ?GQ!$[Y$AO1SBYQ1EQ!$[;'!#rX$BZfUQ?IO1SB[!sE$!$[7&{!sE%\f]Q!$\$&!$[,'!#9D$!#}e<!$WZ$B]!#}b$B^!#}b1B]O1SB_Q!#}b+B!$WX$!#}b$Ba!#x68B^QB`!#w}JB]QB!$Wv&B!0]~$Q!#}b>p+01IO4QBa!#}e:!2Pk$Bb!#}e7!+@%$Bc!#wH%!$W3$Bd!ul%1zQBbO1SBe!uw'cO1SBf!#wx+oO1O1SBgO2SBhO2SBi!uy:bQBe!uL'eO2QBdQBh!v2LcQB!$XN&BfO2SBj!tN,QBg!sA'g!$WP+RO4QBi!#}h2oO2SBk!#}h040O2SBl!uh,kO1SBmQ!#}h2!$X%$SBnO2SBo!u]:kQBm!t\'mO2QBlQBn!#}h_40!tM,!#}h-!t]%!ue'[O4QBo!#}k$41!#}k041!#}kF!+,?$B!$Wf/Bp!#}k/44!#}k5!s;%!#}k;45O2SBq!s|0q!#}k:42!tS%r!sU0r!sU'?]!s>+?`O2!#zj-Q!$W@8C!$R~,!#pQ$=!s/'L!s/'M!$S%3PO3SBs!s7-DO3SBt!$Ro$O3SBu!sw-B!s/'O!sw4P!s`&v!s^'w!#r&,G!s+$!$Up$CO2SBx!sT&y!sB&Bx!$V%$Bz!$TI'O2SB{!uI&B{!#rUP!#pA,6O2SB|f6!#ps,4!s2-6!s21T!#q|-!sf$!tV$}f6!#s^:U!sk1!#qCG!s=9!#njJ!#n_>:O2!#nGi!#d|CbQ@!#c_+~!#_MD!#r~'{O2SC0!#nYc!#r~UC0!#r~1!w7IB1!w73C0Q@pO3Q@l!w/N!#f,D!#e1V!tk%!#dpI!sS&!#dW,C1!#dWL!vY/8SC2O8SC3!#dJ,{pB!#d>P!#d6$Q!#4w4!#b-'3!#b-+6O2f4!#aK0!$Lu'!$/S%c!#bp'!se&!#b5'{f7O2!$Ls/A!/AF+f5Q1Sf6!#`u0!s:'!#`u&!s<+!#D8'!#Et%C4!s5/!s++!#`LCf0fMfifLp+046p+043fhfR!$L0%2Xp+02`O;!ve$>p!#\+'!#\8-!#[N`!s+$!#]:$!#]^$!#^&$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sJ-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sz-]!s+$^!s+$_!s+$`!s+$a!s+$!$I#%!s+$c!s+$d!s+$e!s+$!#`-@j!s+$k!s+$!#`:@!$Tf$!$H$$!#`F;O9!#R_&!%ST+!+KS'34!%FL$3g01ma!%H|'35!%H|-!0KD$C5!#HR=!$DO$C6!#HR$C7!#HR1C6O1SC!&$,$!#HR$C9Q!#HR+C:!#Bx8C7QC9!#BgJC6QC8!#BK%C8!#HRDfYO4QC:!#HO:!$sP$C;!#HO7;!sC%!+;:%!$C}%C=!#Ee'C;O1SC>!ut'<O1SC?!#B\'!sV$1SC@O2SCAO2SCB!uv:;QC>!uI'>O2QC=QCA!v/L<QC?!sd'?O2!tK,QC@!s>'@!$DO%bO4QCB!#HI2!tp$C!$G31!u$$D!ub,CO1SCE!#HI3!$E,$SCFO2SCG!uW:CQCE!tY'EO2QCDQCF!$G3`A!tM,!$G3/A!#HI&fkO4QCG!$G3%B!#HF03B!#HFF?!xn%!$E^/CH!#HF/3E!$G36E!$G3@!vJ$I!s|0I!#HF:3!%15$CJO1SCK!sX-J!w>%LQ?jQA9!ss+A<O2!$CD%!/pH&F!$CD%CO2SCMQ!$Fb1E!#Z=/!#9e&!sg$!/cY&!sg'A!$Eg0!t2&!$FW4!$|>%GO2Q?sQAR!#u%$Q>4!sN'SCN!sQ'vQ?wQ!${h%G!${h+pB0125!${_/>4O2SCO!#:Q,5!$Gi+!#c9'CP!vB'!s>'!$Gl7!#ao&!u01SCQ!#L$/AP!$Es&SC!$Fj&>qO2Q!$G_'!#gU3N!#fj$IO2SCS!sa&T!t43U!w#&!%DD$SCV!w&,GO2QARQ>w!sX1WQ>EQ!sw&!#kt:O!tI%JO2SC!#]B'{Q2xQC!#YV'2A!s3'SC!$Dj1!s>$QASQ>feSCZ!$Ad-CY!#`Z$CY!sn'!$Dg%!tN0PO2SC[p!%Gv$SC\!t5&]eQC]!#_?%!#c[&!$H2,L!tx'GQ>|O2Q>{!#b<3L!$G}$Q>ueSC^!$Iv/{!#eW%{!$Hg&!$CM'!%D4%C_eQC_!#jg+E!#jg9F!#jg7F!#jg+!yQ+!s:'SC`!#jy6!sE%!t}$KeSCa!vf0`!vf&`!s|'!$HO-G!t#+beQCb!%F9+!t}/p!%E{-!#bg&S!ts,!s5,SCc!vh4SQ2BQ!tb2c!tb&c!tb0p!#fT$!sn$deQCd!t]&X!#gP4YQ!#gP1Y!#gP&BU!tP4Y!$HZ$Q?1eSCe!tW/BU!#n'%U!se'!tW+!3W[$SCfeQCf!$Hh$A]Q!$HK$}O1SCgQ?tf3!$I$%I!$I$-Q?vQCOpB1124fJ!sU$QCNQ!#I;4!s%6!#WF1!#Vr'!%/04!%-H$@O1SChO1SCiO1SCjO1SCkO1SClO1SCmO2SCnO3SCo!%+{/CkO2SCp!s:1hO2SCq!tH4MO3SCr!s=&Bt!#W+$Cs!#XM&!#Wj+Bz!sv01iQCmO1SCtO2SCu!uH9ClO2SCvO3SCw!t\1jO2SCx!s\:iO2SCyO3SC!tB'!u/,A!s/'KQ@L!tt'!t|,!'8<$C{!w1:4!s+$5Q19!#;2$|QCvO3!#ZD/BxQ@K!s:,!s^$C|Q@PO3QB!tc$}O3SC~!v:/!%0Q'Cn!s/'!wD+M!#[0$D0!tq0!$Nl2!v&,KQ@E!sO+!sM&C!#[E/!#[IAB|f<!$N\KAa!sS/SD1!s5/!$NR6!sr07QA`O4!$NZ1Ad!tN0!t,02!s7%!sN%f!%1^2SQ!5v+$SD3!si;!#\O~!#\OGHQ!$Kx%D4!#\WS!s=:!$JB^!$MN$q!tT~!tT3d!tT,As!$Kj,U!v4%5!#_`e!$KZ\!$?n'D6!u=EbQ!%&bKD5!$Cq0D!#`FE!$K;D!$HaD!$H+gAlQAj!$Gq$!$K6I!s%MA}O1!s$SSD8O2SD9!vk+:!u}D6!#b:e!#b~D!$Fr,!#g:[!$H+%z!}h'!w7%aO2SD;!%9[%SD<!#c3GD<Q@fg01o;SD=!sv$!#gf$:O2SD>Q1<!|y,7!$HB?!#bvY!s+$w!s+$!6-v$y!s+$z!s+${i375__x12pB013!#>R$!s%C!#c]'4Q28QBAf6!$$t,D?!$FM+2!#Ef'!#8^$@!sP1A!$Fw1D@f;!sF/!%]B$!$Fp&4O2SDCQ1Ff4!%0V0!%_J$SD!#W:%>!$c,$D!#Dm$Sf<QA~O2f7O2SDFQ27!su$8f:!#F-$!{'%G!s;+B!t5$H!si%I!t0&>!t0&JQDJ!#eE+;!$H1$!#eE/!s:'!#eE%SD!$5],1S!t]%1aO2f=O2SD!$:0%DLQ>4!#Q%2!s+b!$G\e37f!$+/&!34Q&!s3$!%ur%!#Lz'U!#MP&!#Lx'!s8,!$Fg+!&?z$3^!#KQ%!sx%SDM!s6&!s{%!s@$p+03c!sp,!sD$f9f<f?f[f\p!/8j%!%zn$<p+02@p+02Dp+02!s?$LO!#gM$>p!$DY'35p!$F]'3!$E=$!$E1$3!we2p+03X!#d',3N!#;V$N!wp&N!wp&!#fGF!$GOq!s+$4p!uD,6i38!$G=&!s>%8i39!s8'!sJ%!%1R$!#k#_!|v'!&1N/C!'b:$C5O3Q>EQ28Q28!v`,!+8K$SDO!#S=+>!+]$+p!&<~$!&+f,!&+P,!sn07!&36$!sk%>T!sc'm!sc&SD!$t#/QD!$s},!s3,!#T8-!s;&!$@+2!tE28!tE0W!tE'n!tE+!$@D$SDR!y+&!,k#&!t7'NQ!sI&!$@M2!t729!vF&S!vF-X!vF0o!tB+!#Sz%DU!#5<$DU!$A$3!sI&!&,?1!t?0:!uP/!&,^&30!wQ,!tF&30!tF+!1uH,!t9'UQ!s<'!&,k0!t90;!t981!t951!t9+!%r$%D!%sX-Q!s<'!t38<!v_&X!t63!sy'Y!t902!z40!$G,$!sV%3!sV&!$;:&!&3y/34!sD&[!z,1!$z?'2A!s3'SD!$y\0!s>'Q!&3g635!s~&!&-C%D^!yf&!2d,&!yf-!&-C&!&3W53!%Ez$SD!#6B$SD!,No%D`!y95!&-V3!vO'7!sj&!&-'$SDb!x`3a!x`7!|<&!s`$!#[m$SDdQDc!x/0c!x/1!{_&!wM2!&'X'!%+:'l!w3'{Q>!~P$A!&'7&!w$1!&'L'!$Ov,>!|F$0Q>o!sW&!vh,!%,K'!$OR,>!16p%>r!vP4!#fe%!$O-/!%+P&!v@1!%+f'!$Nm,!#eo&CS!sP+CTQ1CQCY!un'IQ2Bf8O2SDe!z:2!sA%9O2SDf!z71f!z7/!&te'!z4/f!z48!sx%:O2SD!0rd$SD!&18%Dh!z15g!z18!sj%!x`$!+Lp$SD!%2[%Dj!z-5i!z-5D!&Cx,!yv-@!yv5B!1F/%BB!yf/!s<'!sJ%!t]%>!yc0p!%+Y$!#gw2R!vc'!%1'&R!#gB&!#?i$!s5'!#bw1R!$N]4!#d|'GO2SDk!va&!27N$O2SDl!vd+!sN,!$Nm5!-s'$SDm!v^&m!$HT6T!$NI1!u1%U!$N9%!$H^2U!sT3!t7$!4<e$!s0$!vh-!s@,!sP,!-ea&!ve'\!#fT4]Q!#fT1]!#em&!$IS'!&/06!s=%Q!&-}4!3tN$SDn!ve&!2J3$O2SDo!ve0!3tv%!&-u4!3eA$SDp!ve&p!ve7!3ef%!&-u1`!sa&q!vh5`!sW3!t:$a!s<$!s0$!vh2!s@%Q1CQDM!v^,`!~21!sO&!#kk0!#6q&r!va+!s8's!vd4a!~67p!#Gv$!sY$t!vd&t!~-3!sK,!$Ov5!#7b&u!va&u!va7c!~&4p+03d!~+6!s>-!&-e1!#5:$!s0$!v^2e!~4-p+03!#4p$SDvQ!$P56QBYQBZQB[QB\Q?LQ?Nfe!$PG$D!23T&!2cK%20!3Jc%O2SDx!$-B<43!sI%y!$-B$Dz!$-B1DyO1SD{Q!$-B+D|Q!$-B+D}!$$q8DzQD|!$$`JDyQD{!$$D%D{O!$OnGSO4QD}!uN&Bc!$--644!uQ%!0ih%4!#jT$E0!uU%Bf!uX'~O1SE1!$$<'!sN$1SE2O2SE3O2SE4!$Lp9cQBfQBjQE0QE3!ucL~QE!$'%&E1O2!tC,QE2!s>'2!$L]+\O4QE4!$,y149O2SE5!$OD1:O2SE!%_y$Q1zQE5O1SE7Q!$OD3:!v#%8O2SE9!uR9E5QE7!t\'7O2QE6QE8!$OD`:!tM,!$OD/:O!$OD,eO4QE9!$OD%;!$OD1;!$,|E48!xd$E:!$+~-E:!$,|/4>O!$OD5!s;$!$OD<?O2SE!t`/QE;O1SE<!$OG9<!tV%=!sX0=!$-V:!}>&E>!sU0!6Xo$!$OcG!s%2!#sG0!#t95!#td'BO3SE?!#qw,!s/%!$PC&CrQ!$Ov,E!,D&$!t#+!#vV+!sv'CpO3SEA!#rx3!sv-@PO3SE!tF$C!#s^&!%}l$!t~+v!s]'<Q@NO3SED!#wt8!$Pi$I!#tT$EE!se'!#wx&!#yQ'!uW,<!uq-KO3SEF!uO%G!#w,1!s$%!#w03!#vd&Cx!#vx5A!s:6!u]$H!s=4<!#wK5LO3SEI!sK-!&$<%!vB9!w&+EFQEBO!#{58!v1,!v$'!vy0!sf'!#z'0!ux-SEJ!uy&!s/+!wk,y!sp'MQ@EO3SEK!y18!#yD+!y:+xO3SE!$W='!$VM,Bs!wT%M!uj9!#|w'!sz+!{@+!#|J+!$WM'=Q@O!uJ'SEN!vAC!tm,uO3SE!td'!#{\'!t#0K!s{%PO!yL9!#{6K@Uf;QAb!#{153!s62;QA`!#ztE;QAc!%Ip-!s=,f!sb$!s?'Ae!#|;'B|!%JX-!#zC_!#w/V!&$l4!%Cq$SEQ!#xmi!#|%h!+yQ%!$YW~!$YW0!%JT'!$@&$ER!#q/GER!&&E~!&&E@36O2SESQ!&&:1!xO'D5O3SETQER!&-'~!&-'4!&/L$SEU!v_IU!v_~!v_=!#{4$!#w#-d!#v2&~O2SEVO3SEWQETO3QESO3!w'3mQEU!$\~p!sjE!%CSVd!$]HM!sS&!$]H,EX!vsJmQ@iQEW!v-+!#yR~!#yR0Q!#B|C!#xx0Di!$]p/!#y]0>IQ2Cf;O2!#y:-!#OQ+:!#OQ$!${M&!&'J/!#bL&8QDgf<!sd7!&Gl$f;!sd6Q!#h>&f!#nL%D@O2!sW%!&+G&`f=!s{-!u&%:!#y%$EYQEY!#y%+9Q1Sf:!%I%$EZ!#y+'!s='@O2SE[!$_N+QDf!s@&~!t/,!s+V!#x[af0fGfNfifpfjp+043fMfFp+04@p+04=fqfLfSf@fof?fvp+02bp!'&R&jO!#sp$!$`I~!$`I?i3:3H3!%@I$:i3;2!&-O$3;i3<2q!#u{$<i3=3H!#xl%=i3>3H!#vs%>i3?3H!#vz%?!sk'@3H2!%A2$!uA%!$aP~!$aP~!$aPa!zb&!#q0,!|:&DO!$a0%!,1n$E\!#x@3O2QDOO3e!si&33Q!sK,DOO3SE]eQE]g01o^!'/d&p+03;!#xj-!$bA,m!t7%^!sB,WO2SE_p+02e!$bV=!#QQ%`!#[:$Ea!#[:1E`O1SE!#Yj$!#[:$EcQ!#[:+Ed!#V29aQEc!#UyJE`QEb!#V_&b!#[:Df[O4QEd!$bV:!#SD%e!$bV7!,1a$Ef!$\<%B!u<%g!#Xw+eO1SEh!ut'fO1SEi!#Un'!sV$1SEjO2SEkO2SEl!uv:eQEh!uI'hO2QEgQEk!v/LfQEi!sd'i!#[^&3BO1QEj!s>'j!$_r%dO4QEl!$bV2BO2SEm!$bV1CO2SEn!ub,mO1SEo!#[[33C!v4%pO2SEq!uW:mQEo!tY'oO2QEnQEp!$bV`C!tM,!$bV/C!#[[&fmO4QEq!$bV%D!$bV1D!#[XE3!+z6$E!%&I/ErO1SEs!$bY-G!#[[5!s;%SEt!$b\<HO2SEu!t&0u!#[+:3!+gW$Ev!sU0v!sU<!}_&w!sU0w!sU$!$^0$!$bL$!sC%!t-&!$bo2!15y$!$5|0!$cX+BO2QCM!$be2E!#je/!sZ&CPQ!$`^1CRQCUQCVQCWf3!$V9$Ex!%wa$Q!#A5;!%wO1!&Ym'KQ@>!#SP'!#SH+!%wLK4QAfO4f8!$Od=8!#RZ&c!sM/SEy!#S\6U!sJ1z!#T?'B|!s@/!%v>\!$Ia^!$K?'!&XZ$E{!#LHH{!$In2!%nY9:O6SE|O7SE}!#IzB!%mta!&QP$!#Le1D;O3QE{O3SE~!uO'!t3`l!%qj0F0!su`Ai!#TM/35!wJ$F1!tyg!%o&%!%0&'F!$M<~!$M<+@lQB5O3SF!%n2$i!uA4]!w<[!x0,!zYA~!xv,!#RW'1WO2SF4!$I`=!#O+o|!#4f?!$Gz,2O2Q1Ff2!$Gw%f!,%D%>C!&R/&9!#MR%3!$F4$!'[7%Ff3f!&CD$f7!s/&!#LV$A~O2!&SU%!#O;&!$H#$7!%h7$!2QY'!7]%'9!t#%:O2SF5!sU%F5!s?&!'GN%!#MG~!#MG'|!%g64A!$k=&F!%Oy%+03@QC[!$FT-P!$pi%p+03N!s^,p+03Kp+03OfGfHp!'HC'fSfsp!-W5'O!#MT$>i3A!%eh$!&P{$3Ai3B!s7&!#LO$Bi3C!s7&!#Ll$Ci3D!s7&!y>$3D!s_'E!s=&!#LN$Ei3F!s7%!#MY%Fi3G!s7&!#M'$!#N[$!$DO`!4:4$\!#I_0E^O4!s;-QE^QE_!']U'!s>'lp+03<!$BY-!#J4,!$`0$F7!so/lQF7!sR,!-7b-!x%&SQDS!sf&!#^k$F!0PcH39!tI/!25Q&F9O2Q1SQF!0Pc7F!'G:$!#M'%SF:!$uL-!'dK+0QF!0Po634!#Li$!'P|-!s:&QF9p+03=!'P|2!u|'np+03>!$C^-!$Ky,!%JC$!vR-o!$Bt-!sO-!#xt$!s?+!vk$g0214SF;!vp1X!sX&2!vp%<!vp,SF=!vs?<!t>/!sd&>O2SF?O2SF@!vy$<!$'e&FA!v|1<!s[%2SF!$8A$SF!%44-37O2SFDO2SFE!w,'!4Bc$SFF!w02!}4$0O3SFG!w3/!s=%QF?p+03@O5SFHO2SFIO2SFJO2SFKO2Q>EQ!$Du%SFL!$=4+D!'L>0D!'L>-D!'L>2SFMQ>J!s>'SFN!$1x/D!&>r%D!'L/0SFOQ>N!$E0'FP!$1o/D!'/|%D!'Kx0SFQQ>R!$D^&SFR!$<j0!'Kt3SFSQ>U!s?'SFT!$<p/!$C|&D!$5D'SFUQDb!uw$dQ!%lp'!x[%!#f_$Q>YO!$O>2!sI+D!sI&ZO2SFV!v`0FV!v`-!s3+!$5V,!s;'!%h&3!t''E!t'&[O2SF!%_Q%FX!vz%FX!vz0Q>NQ!sI&!%h13!su'!+l@%>]O2SF!xp'!4_W%FZ!$@z3F!'=`4!sr,G!sr&_O2SF[!wK3Q>UQF!%_12!tY/H!se&`O2SF!%_4%F!%_L-QF!%_J-!s_,!6}b%>!'dp&!wy&!%'q&F]!$H?+C\!wU'!%+I$\!%+I-\!$HG1SF^Q>J!s>'SF_!%qE@Q!#;m$LO2SF`!sY&a!w_&a!$Hq/SFb!wb$!sL'c!%qK@R!t#%MO2SFd!sY&!'6>%Fe!|#2f!wl$!sL'g!%qQ=S!s|%NO2SF!'QQ$SFi!|C0j!wy$!sB'k!%qZ=T!sr%OO2SF!'PW%FmQFl!sr,n!x-$!sB'o!sl8U!sl%PO2SFp!sP&qQ!$Ja-!7&+'Fr!$Ja2@O2SFs!|{1s!|{/s!|{2SFt!|~$!s>%SFu!$Jg8AO2SF!,Z0$SFw!x=&w!|v0SFx!x=$!sL'y!$Jm8!sB$!-j1$SF{!x-&{!x-2|!x-$!sL'}!|w0!sm%CO2SF~!|l3SG!|o%!s?%SG1!|r0!s`%DO2SG!|1&G!u~,G3Q2xQ!s?&SG4!sZ0E!w8'G5Q!%lP-GO2SG6!$KA/!%64'G!%lP+!$KA-X!$KA1SG7!%lZ+!sv$8!$KG5Y!sB&!&1S%G9!sl&!sj':!%lu+!sN$;!$KJ5!/m;$SG!,9$%G<!w;1G=!%l{+!sN$>!$KP2[!$KP2SG?!%m3+!sZ$@!$KV2\!$KV'!#4r'SGA!%mC+!s\$B!sV,]!s9&C!w-,!$gf%GD!$Kb/cQ!$Kb1c!$Kb0c!$Kb1SGE!w-&!s@%SGF!$Kh5d!sB&G!w-&!#\w0SGH!w-&!sN'I!$Kk5e!sB&!6SJ%GJ!w-2K!w-&!sN'L!$Kq2!4W`$SGM!w10N!w1&!sD'O!$Kw2g!$Kw'g!s\,P!sz&!sC%SGQ!sV,h!s9&R!w1,!$HX%GS!$L5/gQ!$L51g!#3X+!s5/!tD,T!w1&!$Vy%GU!$L55!$W,$SGV!w1&V!#3T0GW!w1&!sN'X!$L;5!$W=%GY!w1&Y!w12Z!w1&!sN'[!$LA2j!#3H4\!w-&!sA%SG]!$LG2!+F2$!s0$!s\,^!sw&!sC%SG_!sV,!,ze$SG`Q!$LMHQDwQ!$L,?!-5k$Ga!#oq$Gb!#oq1GaO1SG!#od$!#oq$GdQ!#oq+Ge!#jH8GbQGd!#j7JGaQGc!#is%GcO!$L,GYO4SGfQGe!#ow94!&s_$Gg!$LG7!%V6$Gh!$F7%!&s_$Gi!uo%1zQGgO1SGj!uz'hO1SGk!#j2'!sV$1SGlO2SGmO2SGn!u|:gQG!#ny&GjO2QGiQGm!v5LhQGk!sd'kO2!tK,QGl!s>'l!$Ip+bO4SGoQGn!v1&E;!$LM1@O2SG!$X<%E<!#oh34!%VN$GqO2SGr!#oh9;QE!&uC&E<O2QGpQGq!$LE`@!tM,!$LE/!&sM'p!-CZ$SGsQGr!$LH%!&sS14!%UL$Gt!$LKB!&sV$GuO1SGv!sh+QGu!sf%w!$LQ+D!xS%x!sK,!s>-O2SGy!$LW:EO2SGzO1SG{!t0-z!s\%|!$L'7!#R#$G}O1SG~!s[-}!s[$H0!s[8!}q%H1O1SH2!s[,H!tn%H3!$LfQ!$Hw1!%t[,EKO!$K{8!$L|5AO3Q!$ET4EN!$Dg>!$L\-!$D@;!tm'E@!$MT?qO3SH4!s='AQ!$M8;!$HK&E?QE!5gQ$!$It>!$GU&ELQ!$LX;!%vaHUf9!s70Aff9!#qi,!s2-!s4%T!$F-A9QB|!#rI-!s{%`!s{A!sh04!sx4Ac!$FE~!$FE,!%p`$!&bgN!#q;9!$Ew^!$GM$!$Ej-SH5!tWD!#m#8!%wqI!$AR~!$AR/!#s_-B1QEVO3!$A8$!$J\;KO2SH6O!%wDt!sj,C2!$?/|Q!#59=!$>u1f!$>uC9!$>u:2O2Q20f!$4D'!$>7'!#n\$5!$>1%fO!$>}&4!$>$38!#d6$H7QH7!$>$+7Q1Sf8!%8'0!s:'!%8'&H8!s?,!%vM1!s+D!$=iU!$=]%jfq!$=V&!s'$Cfi!$=V&p+02h!#k]'0O!$:}$!%vu~!%vuC3:!s+$;!s+$<!s+$=!s+$!%7D$?!sJ-!$<{~!$<{~!$<{hF=eQF;QFAQFKg021OSH9Q1CQF!{5%Ff0!{:%!#aO%=!$Mc$H:!#kb%!-;8%!{l$i3H1zpB013H!#K7+Er!#Jx$H;!#Jx-EsQ!#Jp+H!'<b$!#Jp$H=!#EP8H;QH<!$8ZKrQEs!#E}&s!#JpDf`O4SH>QH=!$;f:!$j3$H?Q2XQAH!$52,2SH!'6%&zQH?O1SHAQ28QAIQEtO2SHBO2SHC!uK:?QHA!tv&HAO2QH@QHB!u\KAHQAI!sd&AI!#J?&3GO1QEt!ut't!$8T%iO4SHDQHC!$;;2GO2SHE!$;;1HO2SHF!uN,EO1SHG!#JQ33!,#j$H!sU$I!uZ:EQHG!uZ'GO2QHFQHH!$;;`H!tM,!$;;/H!#JQ&frO4SHJQHI!$;>%I!$;>1I!u/%K!$;AB!%aH$HLO1SHM!#H2,!+tf$HN!$;D+LO1O1SHO!#JN1!s>%O2SHP!$;G:MO2SHQO1SHR!t0-Q!s\%S!$:v7!267$HTO1SHU!s[-!+bS$HV!s[8!$=]$HWO1SHX!s[-!5:W$HY!$:s%!83$$SHZ!sI%!t=&SH[!$;_2L!$;_5SH\!sm&!&MT$SH]!sm,H!%wV4J!#ZG/!sj'^!%vG+?!$&+&H_!u%'!s>'!st/F6!sj3`!%v82!#m2&Ha!sZ'`!%v8-Fi!sh3b!u@&!+79%Hc!u@,LO2SHdQ!'>o'B!%vQ2HeQEx!#N0,!#J:$!#J61B}f1!#Hh+!#H9+!#CW>D<!$8>2!%V+'EVO3SHfQ@dO3Q@g!#CD'!#B?F!tv'F!#@P%0!$0-$!#~#$!s:+!#8J$gf!#8B+!#?9-f0!wb&F!#3K$PO!'S+$!#<a$A!s+$B!s+$Cp!$,S,!s+$E!s+$Fp!$,2iQF@f6O6QF;QFEQFJQ!#:s$DX!u[&28!+3M%SH!+cS-!#85$!#:a%!sY%!$#v'WO2SHi!sf+QH!$[z$f0!sW,>QH=Q!#6c$!#4&2!#3p0HMQHNQHOQ!~s1HRQHSQHUQHVQHXQHYQHZQH\QH]QH^QH_Q!{;2HaQHbQHcQ!z+0!z%3SQ1C!wx$!yvH!#J3$Hf!yW$SHj!$9L,lQ!$9A,!ykA!vE-!4ys&!yj$W!yJ,f0!y:%!'Y4$!y:~!y:=Df7O6QFBf5!yA&FQFI!yA020QHhQ39!xR~!&,t%38!&,t$!#3V$3!+>;%1w!tK&!#3[$k!s/%!&,|/38!&,|?39O2SHl!#Iw,5!#5,+CO2SHmQHd!#8%2N!#8%7n!#8p+!|I$oQH[!#7w2L!#7w7p!#7w+!$:}'Hq!#7w/A!#7w&AZ!sb1r!#7o3!#|-%H!vL'Fh!&/%1!#{2%!tT3t!u6&!&gW%Hu!#7w+N!&-e$!u@/P!#um/!sj'vQ>E!t-'SHw!&-z:V!#lC$QO2SHxQ!$%W-Hx!tj&Q2A!s3'SHy!#oX,HzQ>J!sA%QCZO3SH{!#oV+Hy!y0%Hy!sm&SH|!&-|7W!tP%RO!&ui$SH}eSH~QH}!&'N+GO2SI0!#yh/!&'Q'!#yh&!%Dt$O2QDk!tq-I1!&'G+GQC^O3SI2QDl!&'2/!t,$3eSI4QI3!&-p+L!xo'I5!&-s2M!&-s7M!&-s5!s:'SI!%fY-I7!&-v+!sH%QCaO3SI8!v_,I6!v_%I!'/,&SI9!&-u/N!t%+:eSI;QI:!vP&!$1B%I<!#u#/!$76,?;O2QBX!t_/=!vF&Z!tZ,>!tZ,B!$3+%B!+C]'I?!va,!$7#%I@eSIAQI@!tU&!%EN%IB!#za/`!#W\'QDqO!#vL&!%E?%IC!tb/D!tb&`Q2CQCeO3SI!+GO+QIC!v>&!&<]$O2SIF!tb,!%EE$SIGeSIHQIG!&-{,Q!&-t0K!&-t2HlpB1124fL!&-t$Hk!'4kB!&&c6C|Q@BO!%2E4LO3QC}!#fF0!+3b+AQ!&%x$!&%v9@L!'Qd+!'QXW!&#q&Ac!&\|0!$YD/8!#fKD!$YW'f!$Y3/II!+3y18Q@V!&$Y~!&$Y%!&Yq4!%'V-!0-H$SIJO3SIK!&#-~!&#-4!'Kx=`O2O3SILQAl!&#4{AuQE|!$[E<;O6!$YhbaQ@f!$VF6!$WH[B1!%}^'!%|''!#f2M!tGWA!&]L0!t<D!'EqaB1QB:!#Ew,!s^O!%{T-!zAIHjQ@fQ!%|I$D>Q14Q37O1!z0-!$Y_~!s+$}!#6>A!#iH'!%{V'!'\q$IM!#h]/!#j41e!&`u2!$M2%Bf7!$Y#$f!+Ir'!'C9&28!'E-%QD8O2Q!#iI$H8Q20Q28!#i3%~!#PA%!#FN,!s+P!$YQU!s+$}!$YW4\!%xu&1!'Ag/\O!'Ag%!#A/$i!uH%!$5\'!sW$!sO'p!$61$A!sO-Dv!s3$!sT$f9f<fbp+02!-8T$p+02Kp+02Op+02SO!#Kx$!#Lb$!$Y$$!$Yx$!%xw6!vc'!#>9%!vf0!%x]~!%x]Kp!u6,!%xEe!#NM-GQFHg021m!#FS$!,#/330Q1OQ!8}8,p+031QHiO4Q1Y!$^x%p+01E!#O;%!$_$,AO2SI!&G^$F!#X'%!+pD%!s@$O!#OV$fdQ>DftO6p+02mp+02lg023E!t7'Q1Y!#_H-7O2SIP!#av-!s8$Q!tW$!t:$EQ!,16/3=!$bM'g024]!|{%p+03B!#Y[$0f1Q!-]|%IRQ2=g0257f1O1!s2%6RQAJ!sP%=g027gQA2f1!ss$9>!s2&!s$%!%$\=!#Cl%S!#ko$IT!$7i1ISO1SIUQ!#kw+IVQ!#kw+IW!#fv8ITQIV!#feJISQIU!#fI%IUO!#kwDbO4QIW!uK&A9!%$E7D!uN%!1e1%!#fq%I!$=5%A<!uU'XO1SIZ!#f/+IO1O1SI[O2SI\O2SI]!uW9!+'?$A@QIYQI\!u`LXQIZ!u`'ZO2!tC,QI[!s>'[!&a%,I]!#kx2IO2SI^!#kx1JO2SI_!#kx'I^O1SI`Q!#kx3!%FI$I!xX$b!x$:^QI!+bG&I`O2QI_QIa!#kx`J!tM,!#kx/J!#kx'tO4QIb!#YE%K!#ku1!1zv$!#krAH!x^%c!$~'-Ic!s`+!w-$N!%$26N!%\g?3OO2SId!s|0dO!%#X:!8ql$Ie!sU0!55G$CKQCLQHmQHnQHoQHpQHqQ!#X,1HsQHtQHuQHvQHwQHzQH{QH|Q!#Th$I0QI1Q!#Sp$!#S\$I5QI7QI8QI9Q!#Qb$I<QI=QI>QI?Q!#PE$IBQIDQIEQIFQ!#Ns8!'\4K!s%%!&PK1!%Ww&Cq!%#h-SIf!%WW3!%[]'p!$8b%SIg!$746!&U:'tO1SIhO2SIi!$6?&O!$79'SIj!#P+5Ii!#P+'!%[='!%Zs/M!$6}+!u9'!%W%+J!su0!&T`+!9Ew&O2SIk!&Y$/IhO1SI!/Cv$!#QM0!'0@%:O2SIm!sZ&IlO2SInO!%\k0Ik!%]#/!sd$Im!&U`%!sH+!&Vo1!$94,!w/,!vn%Ij!#Rc6!so'!tM-!vu+!$=E+!t=+!&W,,LQCrO3SIo!tL6!tJ&If!%YkN!#RS/6QAdO4f=!#R>,2!sO8=!s6'SQ1Cf=O2!sZ/!'2x$!#SD$`!s?1!&VFC!s6%D3!%Y}0f3!t`-=Q!'}AI!#Sx`!'z]D^!zE%!&UU~!&UU5!#U`4@gQIJ!%[fS!%%=V!+Y2$d!#O>HdQ@f!#O>+!%%2/!#UYp!tUAgQ@bQD5!u&'!'y}$w!&Tef!%0JblQ@bQ!%0:K!%/ef!&ShD!u$@F!'w,1Ip!taD!#X#e!'6X-!$C19?!zIG!#Yb'!&S+<O!%X\~{pB0137i3I5__x13!s5$I!#VDM!s%2!$@u6=!$@u1!&R}0BB!$A:4f;f3!#LM$3Q1Sf4!,Pk/!#Vo'=O2f@!'s7$QD!s]$5f>O2!'s5$!s/%QBCf7O2Q!'ry'<!#W/,1FQDHf=O!&Sx&@!$Ai$IqQIq!$Ai+?Q1Sf!4%S1!s:'!3SI,1Ff>!$oT$0f?!t-$!#WnW!#X:x!&Rc5!s+$I!#XX@Y!#XX8YO!#XX%GM!$iF+!#XN+Y!#K8$X!#st-!0>w03h!#SQ$b!#Xq%!6@M%Du!s3$!sw$fVp+03gf6f9fUf_f`p+03Pfkp!2HG%!&S%8p+02PO!#Wg$!#Y5$!&Rt5!t-%!&LS$fR!wq&!#Xy~!#XyO!#XmaIReO3i3J2H!~J$3J!}{$0g02:\QIPQ!#Vk%O3O8O<Q!$Bj/!%4n+3!'5$$f0!,gH+!-jP-!$#d$!#X]+!}H'8!s6$g02<3SIrO2SI!4qd$!sE'f0!#^r%EO!+]#+!s;'1wO!,z\%!$001!#Y|%!tl4!$Dc-!%1D,3!#HS$!6fS%IO!tL&IsQIt!tZ-QIt!t[6!s<+!t\6F;!tP,0!vc$QF>O4SI!$uW'SQI!1Bj'3@O2SIv!v90@Q1GQA{O1SIwO2QF>O2SIx!ta,F>!#v<%y!&`N$Iz!tg,!sB&!#4P%{O2SI|O2SI}O2f1QF;QIvQI}fd!s1$xQI|!$35~!$35D>E!$&e'I~!$%;+F!&Ll,FoO2QFm!#yp,J!%/u$l!$$g'J!$uJ,Fm!}g$QFm!$$g&J!'+}&!$&M&J3eSJ4QJ3!#{P%!$'$$SJ5!$$Q/QQ!$$Q1Q!$$Q&!#4;$!s5%SJ!#~w-J!${>&Q!$$^'J!#~r,J!#~r%J6!sq&SJ9!#{Z+!$&$%J:eSJ;QJ:!$$y+J!$#1&J<!$$y2K!$$y7K!$$y5!s:'SJ!%l],SJ>!$$y+K!$$y,J?!u,-=!u,&!/4m&SJ@!$$y/!$&i'JAeSJBQJAQBVQ!'kw/!s|&CQ?!uh-!$%@%JDeSJEQJD!wV&!&GR$SJF!$$$/^Q!${c1!&G8$O2QDn!uG/G!tD&^!$#}'JHQDo!tD,!$%/%JIeSJJQJI!#Wm6Q!#@I;!#~01!#RN'MQ!',F$!#W[$JK!sP&JK!#~GCEzf2Q@V!#PlA6QII!#~G13Q!%X@$!#PZ~!#PZ1IK!$c$1JL!#G$B!%Vyf!#J]f!#Iff!%zTK!%T;&!%R^$Iw!#Zs$!%SL,!#I/~!%R_@!#HH0IMf5!#wN9!+:5%3!%R|&9!#G1$>C!%S-&1Sf9!%RR$!#HS$Q1w!sK'28f5!%RR$8O2!%y:/8Q!%y0,8Q!%x~%!sY%8!vH$QF5!#x%~!#x%-!#FI4W!#4y'!%-$$!#3r%!%/B%JN!#@m-fO2SJOp+03`QGG!sM%!sl+p+03ap+03ef6f]f^p+01Jp!+9a&!+9\$p+02N!%Re&p!#E]5!#>P&a!v7%!#@X']!#@X-!70E$JP!#Es~!#Es~!#Es4F;QIzQI{!#@&~!#@&DI~QJ0QJ1QJ2Q!#>m$J5QJ7QJ8QJ9Q!#=9$J<QJ>QJ?QJ@Q!#;?-!#;/$!#:s$JFQJGQ!#9{$!#9gU!s%/!$:$9CpO3Q!'<{$!#jB'!&@<&!$zs+!#j5'LQ!'qV&!#i37!$ym+!&A13!#kj+!&BV'!&IO&EFQ!#fV-!#f\8@!&IO3!&D+'H4!#l:%O!${H6!&F5+!tG4!&EU+<!&Cn,!tL-!+fjYD!'<c1!#=;F!#g%,9!#g%;!'>9/D2!${#H!#<VD!s=;!$:iUIL!'<<~!'<<?!&>b+4O3Q!'<7}D6QApO7Q!':c~!':cP!'8P~!'8PZ!#@sDD<!$=f4O!#b|~!#b|=!#A3D!s%/D?QDAQ!'5}'DCf?O2QDD!#a\$!'5C$DGQDIQ!'4h$DK!#T-%DL!#aS+!#@6U!#@Nl!#`=92|!-6Y%!#@`'@sO2QJNQDr!#P2+!#@x&QJMQ!#@T+QDsp+03dp+03e!#@\1f6f9f<!#@[4>!#@`0!s?$NO!#=i$!#@e;QJP!vd,!#@G~!#@G~!#@G3LQFMQFNQFOQFPQFQQFRQFSQFTQ!%ao?1a!%ao'CO!&sv+!sI,D!sI&ZO2SJQ!#Rh-QJQ!#Rf&2A!s3,!#IH'>J!s;'!%OA1!t',!:0D%>[O2SJ!,}i$SJS!#UJ%!,}0&!su'NQ!sI&!%OL1!su,!/NN%>]O2SJ!,}4%J!'1-%J!'1-4!sI&!%OW-!sr,G!sr&_O2SJ!8[G,!se'UQJ!,|O4!se,H!se&`O2SJ!+E]%J!'0-/!s<'!s_2!9_v%!%ao$!sF&F]QF^QF_QFbQFcQFfQFgQFjQFkQFnQ!%]P$!%]+$FrQFtQFuQFxQFyQF|QF}QG0QG1QG3Q!%Y>$!%Y+$G6QG7QG8QG:QG;QG=QG>QG?QG@QGAQ!%U[$!%UN$GDQGEQGFQGHQGIQGKQGLQGNQGOQGPQ!%Qz$!%Qm$GSQGTQGUQGWQGXQGZQG[QG\QG]QG^Q!%ND$!%N7Ef]Q?DO!+D;0!#Yf%wQDxQ!%K}$!%Hx$!%FQ2!%F?0GvQGwQGxQ!%EB0G{QG|QG~QH0QH2Q!%CoM!#Dz&!+9L$!+8r:1GQ2!7x\$JXQ@DO3!sD&JX!$2~-!#]f$Y!#ZM&Y!#D\JV!#Cs'!#CT%cf7!#Ck,7!#D,/7!$YiD7!+8S$2!sj1!#E47!s6,B|!%@oJ!%>H~@fQ!,'0d!#\|K!%>H0!&3%$!%>H5AjQ!%>==!+3xf!#?x$Q!za8!+4%67!+4%=!|g%!s\'!${/%4!#43-8QIM!+4%/!+38Z!#?+$f0!%;R&!%;P/!%;N/30O<!v,$!%;I~!%;I~!%;I~!%;I~!%;IXI{e!~l+1EQ!#sv$!#sa3Ir!#sY%!s>&Iy!#u1$I!%u7$2O2e!$Pz%!%$K'H!s~+O4i3K2_HpB013Ki3L3STV!s3$L!:Oz$n200100001012!s/$0!,W+$4i3M3AR!#BU$Mi3N2E!wV$3Ni3O2C!$|B$Oi3P2R!$|f$PQ1!-XR533!$Vy$1bp!,W,&SJ!8|6E!sa%!&-`,!7]$%SJ!/3P$QJ!8|<7JZ!sR%!%oP%J\!+7m-!1{`'20QJ\!-X^6np+02g!-X^0!s:%QJ[p+037!&-`-ei3Q2W!&3o$Qi3R3_H0!vz$R!w5%!w$+1!w$5012ui3S3LO!sY%S!sS?2!sS$T3SZ!sS%Ti3U2C!s2%U!x6?!t4%V3LVS!sS$V!sSEW3VS!yE%W!sS'1!sS<X3NFA!sS$X!sS+!uc<Y3INC!sS$Y!v8EZ2B!,$>$Z!sRE[2B!$4M$[!sRE\2B!#~6$\!sRE]3LOW!sS$]!sSE^2L!|g%^!sRE_2C!y9%_!sRE`3LEN!sS$`!sSEa3SP!y,%a!sSEb3FR!y,%b!sSEc3STK!sS$c!sSEd2MI!sR$d!sREe2A!v&%e!sREf2F!y'%f!z+Eg2F!y'%g!s~Eh2F!y'%h!sREi2F1!sR$i!sREj2S5!sR$j!sREk2S!uR%k!sREl2S!uR%l!sREm2S!uR%m!sREn2S!uR%n!sR=i3o4HW16!sN$oi3p4D!z_'p!t0Eq3DL!$dQ$q!sSEr4DPO!z`%r!sTEs2CL!sR$s!sREt3AC!#49$t!sSEu4DRNG!sT$u!sTEv4DAT!#5j$v!sTEw2H!tV%w!sREx3AP!|e%x!sSEy3MO!}f%y!sSEz3GZF!sS$z!sSE{2!x]&{!sR'!};=|2F!~;%|!s~E}2A!s2$3}!sRE~2E!sR%~!zg>402PVpB0140i412LP!s2$1i424ST9!{#$42i433MI!{\$43i442WM!s2$4i452MU!s2$5i462H!zG$46i472HW!s2$7i482m!sb%8i491!t0%9i4:1!sT%:i4;4rest!s4$;i4<2dp!s2$<i4=4file!s4$=i4>1r!s1$>i4?2Σ!s2$?i4@1m!s1$@i4A1s!s1$Ai4B3vsh!s3$Bi4C1f!s1$Ci4D3s!,=g$4Di4E4rsav!s4$Ei4F2t!tH%Fi4G3us!s3%Gi4H2lo!s2$Hi4I3Σ!vw$4Ii4J3m!w8%4Ji4K4s0!u=&Ki4L1c!s1$Li4M2f!te%Mi4N1i!s1$No").
Qed.

(** The probe store's page as one writable stack range (cases 3 and 8: one probe at sp1 - 4192). *)
Lemma probe1_stk : forall (m1 : mem) lo sp1 (jp : list byte), lo <= sp1 - 4192 ->
  stk bsegs m1 lo (sp1 - 4192) -> rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] -> stk bsegs m1 lo (sp1 - 96).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#%wcp%1p'2g002HS10g002kS11g003IS12Q!s%1g003nS13O1O1O1S14!s,%5O1S16O1S17O1g004SQ10Q11Q!sG'8O1pB1000g006FS19Q19g000OS1:Q18!s[$9nS1;f2g00>?S1<f1g00:JS1=!tR5:hS1>Q1>Q15!tX%!s$,S1?O2S1@O2g00C3S1Ag00@NS1Bf4f3Q1<f2Q!sI%CO4g02=IQ1Bf5Q1<f3!s?$g00<_S1Dg02>]S1Eg02@0g00G5Q17g00S9S1FO2O1S1GQ1DQ!sH$ACS1Hg00JHS1IQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00Jg!$\'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1Jf2O2g00>\S1KQ1EO1O3O3O4g02BVQ1Bf6Q1<f4!%`q%L!%`/$Q!%`8&Q1HQ1Jf3O2Q!sd-S1Mf0O5Q1A!sg&Lg00Z;S1N!s1%ThS1Og02D2Q1M!tW$2!t?$EIg00[OS1PQ19Q1<f5Q!%c33Q1>Q!%d]&!u<,QO2S1RQ1N!s\&!t{$SQ1O!$-o<J!v&5TO1S1UO2S1VO3S1WQ!tW&!t#%S!t[72Q16!sm3XO2S1YO3g01KI!sg$9!sp%O1Q19f0i201xpB0120!s>-Q19g02F4!s9%f1f0O3O1i211y!sR$1!sX'RQ1Rg01IAS1Z!tm%O2Q1VQ1Yg01LP!t?'!s%/N!tF$!sg'!s19N!sS'Z!tX&R!tc+G5Q1N!t`$2O4O2i221m!s]$2i231n!s1$3!v?$S!se%Q1SO2Q1UQ1Xg02GYg0000S1[!ta-O!s%$!tY9[!sl'Of0O1O2!s>'TQ1X!sA'XO2O<OBO<!s4$Kg01PFS1\O1Q1:Q1\O1g01X>S1]!vk$O2g01X\S1^!w5$g01\LS1_g01Y^S1`!s;'ZIS1ag01ZhS1bQ1bg01[HS1cg01]0S1d!v,$1lZS1e!s1%^eS1f!tP$3O2S1gg01][S1h!s9$!zS$i!xv$a3g01b=!s=$e!s+$gQ!sL&!zi$jO3!s6'XO2!}6%1_HS1kO7g01b`Q!ts&Q1cO2S1lg01cBf0f2Q1Zg01d4S1mg01dTS1nO2!yZ$mg01e4f0f2O2Q1nO3dg01e`!t3$Ff1O3O4S1oi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!zK%7!sr$!}c'0!uh$!}:&0!uO$!uD&pB1127f0f6O1i287__arith!sx$8O4Q1Wg02!x}$!sd&6!v5&pQ1UO2!s>$AQ1Bf!t6$7!sC&qf0O4i291z!t[$9f1!sa&!w>$rf0O6!s]&8Q1pQ1rO4g02H>!so$f8Q1q!st&QO2f4f0!zX'KQ!y]2WB!s>$!y`$2O2f!s:$!wU%O4Q!yi,Y:!wl,aQ!yW$Q1cQ1_!s=9d!xv%g01^>S1s!y/'!ye%2!#5;$2S1tQ1jO3S1uO4Q1kO7S1vg01B?Q1b!tD$[h!t,9v!tGBuQ!tB,tQ1iO3!t/&O7O8Q1lQ1o!y&%!xv%!xm%!xe%i2:4__x!}N%:!vV';f0Q!%s,%9SQ1;f1Q1CO2Q1;Q1C!%s-%QO2O2O2!%ti$!y,%!s+$:f0f8f9f6O3!y+&8i2;2SF!s4$;i2<1H!s1$<!s7'=3FR!zD%=i2>3ST!s3%>i2?2LP!s2$?i2@2jp!s2$@i2A3sp!sK%Ai2B2lo!s2$Bi2C2m!s>%Co").
Qed.

(** The poison's premises at the probe's memory [m1], for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_poison_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z) (m1 : mem)
    (jp : list byte),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 256 ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp1 - 4192) ->
  rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  intros until jp. intros HW HS MU WM MI1 ST1 FR1.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  assert (RB : 32 <= vla_R S <= 256) by (unfold vla_R; Z.div_mod_to_equations; lia).
  exact (vla_poison_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S (sp1 - 4192) m1 HW
           ltac:(lia) MU WM MI1 (probe1_stk m1 lo sp1 jp ltac:(lia) ST1 FR1) ltac:(lia) ltac:(lia)).
Qed.

Lemma stk_eq3 : forall (m : mem) lo hi hi', stk bsegs m lo hi -> hi = hi' -> stk bsegs m lo hi'.
Proof. intros m lo hi hi' H E. subst hi'. exact H. Qed.

Lemma stk_eq3b : forall (m : mem) lo lo' hi hi', stk bsegs m lo hi -> lo = lo' -> hi = hi' -> stk bsegs m lo' hi'.
Proof. intros m lo lo' hi hi' H E1 E2. subst lo' hi'. exact H. Qed.

Lemma size_map_C8_3 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.

(** The harness's cells lie in the stack from the mode cell's VLA [sp1 - 96] to the entry's sp. *)
Lemma hcells_stk3 : forall (m : mem) (usp sp1 f file : Z) (live8 : bool) (rsav : list word),
  hcellsP m usp sp1 f file live8 rsav -> sp1 + 136 <= usp - 104 -> stk bsegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f file live8 rsav HC SU.
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & _) & (vb & HV & _) & (jb & H2) & H3 & H4 & _ & _ & _ & (jv & H8) & _).
  pose proof (stk_of_rw_cells bsegs m _ _ H8) as K0.
  pose proof (stk_of_rw_cells bsegs m _ _ H1) as K1.
  pose proof (stk_of_rw_cells bsegs m _ _ HV) as KV.
  pose proof (stk_of_rw_cells bsegs m _ _ H2) as K2.
  pose proof (stk_of_rw_cells bsegs m _ _ H3) as K3.
  rewrite size_map_C8_3, H4 in K3.
  cbn [cells_size csize Nat.add] in K0, K1, KV, K2.
  rewrite ?Nat.add_0_r, ?Z2Nat.id in K2 by lia.
  assert (E0 : stk bsegs m (sp1 - 96) sp1) by (eapply stk_eq3; [exact K0 | lia]).
  assert (E1 : stk bsegs m sp1 (sp1 + 128)) by (eapply stk_eq3; [exact K1 | lia]).
  assert (EV : stk bsegs m (sp1 + 128) (sp1 + 136)) by (eapply stk_eq3; [exact KV | lia]).
  assert (E2 : stk bsegs m (sp1 + 136) (usp - 104)) by (eapply stk_eq3; [exact K2 | lia]).
  assert (E3 : stk bsegs m (usp - 104) usp) by (eapply stk_eq3; [exact K3 | lia]).
  apply (stk_merge bsegs m _ sp1 _ E0); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 128) _ E1); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 136) _ EV); [| lia].
  exact (stk_merge bsegs m _ (usp - 104) _ E2 E3 ltac:(lia)).
Qed.

(** The world at the callee's entry, from the world at the case, the probe stores ([m1]: only [P, sp1 - 96) changed,
    still writable stack), the poison ([Σ1], [m2]) and the store of the VLA's base [V] in the last-VLA cell ([m3]):
    env at the VLA's sp, the frame across, the handle, the harness's cells with the new base, the VLA's bytes, the
    runtime, and every byte of client memory kept but the probes' and the cell's. *)
Lemma vla_world_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  stk bsegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk bsegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono bsegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF2, RP2.
  destruct RAF2 as (AR2 & MI2 & WM2 & ST2).
  (* every byte of client memory at Σ and V, but the probes' and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3 x = m x).
  { intros x Hc Hp Hs. rewrite (MU3 x) by (cbn [outside]; split; [exact Hs | exact I]).
    rewrite (RP2 x Hc). apply MU1. cbn [outside]. split; [exact Hp | exact I]. }
  assert (WM03 : wmono bsegs m m3) by exact (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ WM1 WM2) WM3).
  (* the fake frame, its shadow and musl's errno lie below lo *)
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 32 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (AGF : forall x : word, f <= bv_unsigned x < f + 248 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; left. exists f, 2%nat.
    split; [exact INF | rewrite fs_size_2; lia]. }
  assert (AGS : forall x : word, shad f <= bv_unsigned x < shad f + 32 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; right. exists f, 2%nat.
    split; [exact INF | rewrite fs_size_2, FS1; lia]. }
  assert (AGE : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3 x = m x).
  { intros x Hx. apply AG; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia].
    right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (AGT : forall x : word, sp1 - 96 <= bv_unsigned x < sp1 + 128 \/ sp1 + 136 <= bv_unsigned x < 2 ^ 47 ->
                  m3 x = m x).
  { intros x Hx. apply AG; [left; unfold USTACK_TOP; first [clear - EUS EUU EV EVu HS Hx LO0 LOW PV RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | lia | lia]. }
  (* the harness's cells, the last-VLA cell now V *)
  assert (HC3 : hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav).
  { destruct HC as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ V (conj CELL3 _)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    - apply (rw_cells_agree_nw bsegs m m3 sp1 _ H1). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - unfold vb_okP, FUZZ_STACK_GZ. split; [subst V; unfold vla_R in *; Z.div_mod_to_equations; lia | lia].
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 + 136) _ H2). intros x Hx. apply AGT.
      cbn [cells_size csize Nat.add] in Hx. rewrite ?Nat.add_0_r, ?Z2Nat.id in Hx by lia. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (usp - 104) _ H3). intros x Hx. apply AGT.
      rewrite size_map_C8_3, H4 in Hx. first [clear - CE EUS EUU EV EVu HS Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia].
    - apply (rw_cells_agree_nw bsegs m m3 f _ H5). intros x Hx. apply AGF. unfold hw_hd in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 32) _ H6). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - rewrite FS in H7 |- *. apply (rw_cells_agree_nw bsegs m m3 (shad f) _ H7). intros x Hx. apply AGS. unfold hw_sh in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 - 96) _ H8). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 64) _ H9w). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia. - apply (rw_cells_agree_nw bsegs m m3 (f + 128) _ H9). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 D_defs.ERRNO_A _ H10). intros x Hx. apply AGE.
      cbn [cells_size csize Nat.add] in Hx. lia. }
  (* the VLA's bytes: from the probes' stack, kept by the poison (stack above V) and the cell's store *)
  assert (VLA3 : exists jv, rw_cells bsegs m3 V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_split bsegs m1 P V (sp1 - 96) STP ltac:(lia)) as [_ SVV].
    destruct (stk_carve bsegs m1 V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVV ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. apply (rw_cells_agree_nw bsegs m1 m3 V _ FV). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    rewrite (MU3 x) by (cbn [outside]; split; [lia | exact I]). apply RP2. left. unfold USTACK_TOP. lia. }
  (* the stack below V (the poison's own frame) and the runtime after the cell's store *)
  assert (STK3 : stk bsegs m3 lo V).
  { apply (stk_transport_disjoint bsegs _ m2 m3 lo V ST2 MU3 WM3). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (AR3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m2 m3 [(sp1 + 128, sp1 + 136)] lo AR2); [rewrite SP1, SP0; exact LOW | exact MU3 | exact WM3 |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (AP : apois_R (sp1 - 128 - vla_R S) S = sp1 - 128) by (unfold apois_R; Z.div_mod_to_equations; lia).
  assert (CE1 : rt_ceil RT Σ1 = V).
  { rewrite (apois_ceil RT Σ Σ1 (sp1 - 128 - vla_R S) S VS1); [lia | Z.div_mod_to_equations; lia | lia | rewrite AP, CE; lia
      | rewrite CE; Z.div_mod_to_equations; lia]. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all three changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 2%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk bsegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f file _ rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk bsegs m3 lo usp).
  { destruct VLA3 as (jv & VL). pose proof (stk_of_rw_cells bsegs m3 _ _ VL) as SV. cbn [cells_size csize Nat.add] in SV.
    rewrite Nat.add_0_r, Z2Nat.id in SV by lia.
    apply (stk_merge bsegs m3 _ V _ STK3); [| lia].
    apply (stk_merge bsegs m3 _ (sp1 - 96) _); [eapply stk_eq3; [exact SV | lia] | exact (hcells_stk3 m3 usp sp1 f file _ rsav HC3 ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3 a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | first [clear - C0 CE1 EUS EUU EV EVu HS Ha LO0 LOW PV RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]] | first [clear - AP CE EUS EUU EV EVu HS Ha LO0 LOW LP PV RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - AP CE EUS EUU EV EVu HS Ha LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3 (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03 MI3
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3 (owned r) (wz V) tp lo).
  { apply (L_push c s m3 m3 (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MI3]. }
  assert (INF1 : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3 f 2%nat AR3 INF1) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 2%nat)) s m3 (owned r) (wz V) tp lo).
  { apply (P3 c (f, 2%nat) s m3 (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3 file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3 file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HC3 (conj VLA3
            (conj AR3 (conj STK3 (conj CE1 (conj AG WM03))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG]'s world after the VLA's data is filled (cases 1, 2, 11/3-4: patch 03's memset, the memcpy of
    the input, the NUL): from [m3] to [m3f] only the data [A, A + S) of the client's memory at V changes, and the
    runtime's state [Σ1] and its stack facts hold at [m3f]. *)
Lemma vla_world_preF : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 m3f : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  stk bsegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  (* the fill *)
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 128 - vla_R S <= bv_unsigned x < sp1 - 128 - vla_R S + S) -> m3f x = m3 x) ->
  wmono bsegs m3 m3f -> mem_inv bsegs m3f -> ART RT Σ1 m3f -> stk bsegs m3f lo (sp1 - 160 - vla_R S) ->
  stk bsegs m3f (sp1 - 160 - vla_R S) (sp1 - 96) ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3f (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3f (wz usp) []
  /\ gzf s m3f file r
  /\ hcellsP m3f usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3f (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3f /\ stk bsegs m3f lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3f x = m x)
  /\ wmono bsegs m m3f.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3 FL WMf MIf ARf STf SVf.
  destruct (vla_world_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S P m1 m2 m3 Σ1 HS HW MU1
              WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (_ & _ & _ & HC3 & _ & _ & _ & CE1 & AG3 & WM03).
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* every byte of client memory at Σ and V, but the probes', the data's and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3f x = m x).
  { intros x Hc Hp Hs. rewrite (FL x Hc) by lia. exact (AG3 x Hc Hp Hs). }
  assert (WM03f : wmono bsegs m m3f) by exact (wmono_trans bsegs _ _ _ WM03 WMf).
  (* the harness's cells: client memory at V, apart from the data *)
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 32 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (FK : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 \/ f <= bv_unsigned x < f + 248
                 \/ shad f <= bv_unsigned x < shad f + 32
                 \/ D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3f x = m3 x).
  { intros x Hx. apply FL; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; first [clear - EUS EUU EV EVu HS Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]].
    destruct Hx as [Hx | [Hx | [Hx | Hx]]].
    - left. unfold USTACK_TOP. lia.
    - right; right; right; left. exists f, 2%nat. split; [exact INF | rewrite fs_size_2; lia].
    - right; right; right; right. exists f, 2%nat. split; [exact INF | rewrite fs_size_2, FS1; lia].
    - right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (CELLf : rw_cells bsegs m3f (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3 m3f _ _ CELL3). intros x Hx. apply FK. left.
    cbn [cells_size csize Nat.add] in Hx. lia. }
  assert (HCf : hcellsP m3f usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav).
  { destruct HC3 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m3 m3f _ _ H1) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ HV)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H2) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H3)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H5) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m3 m3f _ _ H7))
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H8) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H9w) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H9)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H10) ].
    all: intros x Hx; apply FK; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia; first [clear - Hx S1 S5; lia | clear - E3 EB EUS EUU EV EVu F1 F2 F3 F4 FS FS1 HS Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SHL W0; lia | lia]. }
  (* the VLA's bytes and the stack *)
  assert (VLAf : exists jv, rw_cells bsegs m3f V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_carve bsegs m3f V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVf ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. exact FV. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all the changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 2%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk bsegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f file _ rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk bsegs m3f lo usp).
  { apply (stk_merge bsegs m3f _ V _ STf); [| lia].
    apply (stk_merge bsegs m3f _ (sp1 - 96) _ SVf); [exact (hcells_stk3 m3f usp sp1 f file _ rsav HCf ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3f a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | first [clear - C0 CE1 EUS EUU EV EVu HS Ha LO0 LOW PV RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]] | first [clear - EUS EUU EV EVu HS Ha LO0 LOW LP PV RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - EUS EUU EV EVu HS Ha LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3f (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03f MIf
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3f (owned r) (wz V) tp lo).
  { apply (L_push c s m3f m3f (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MIf]. }
  assert (INF1 : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3f f 2%nat ARf INF1) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 2%nat)) s m3f (owned r) (wz V) tp lo).
  { apply (P3 c (f, 2%nat) s m3f (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3f file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3f file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03f].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HCf (conj VLAf
            (conj ARf (conj STf (conj CE1 (conj AG WM03f))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z)
    (m1 m2 m3 : mem) (jp : list byte) (Σ1 : rts RT),
  1 <= S <= 256 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk bsegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono bsegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#3Wnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002HS13g002kS14g003IS15Q!s%1g003nS16O1O1O1S17O1S18O1S19O1S1:O1S1;O1S1<g004SS1=Q13Q14Q17!sW%>O1S1?pB1!ta$@g0055S1Ap,2RTO1g006FS1BQ1BQ1<Q11Q1<O1Q!s7&1Q!se%C!u$$Q1@Q!s_+Q1=g006dp,3ptrp,2DSp,2ISO3!se0B!s4&@!s%'CQ!tJ/9SS1Dg009nS1Eg00:JS1FQ16O1f5O2Q1Ef5Q1F!v''!uc$GO1S1HO1S1IO2O2g0087S1J!tp$!t[3!w4&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!ud$p,5cr_ofp,4hpotfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7O[g00;MS1Kg00<_S1Lg00=?S1M!w&%O2S1Ng00=_S1O!s9%g00>?S1PfA!vX-!yc,:hS1QQ1QQ19!yi%!s$,S1RO2Q!s`9!sX$!zC$S1S!sY/TO2O4g00>\S1UQ1NO1S1VO3f=f6O3g00?<S1Wg00@NS1Xf>f7O3g02=IS1YQ1Xf8Q1PfCQ!tH%Lg02>]S1Zg02@0S1[g00G5S1\Q1;g00S9S1]O2O1S1^Q1LQ!sN$ACS1_g00JHS1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00JgS1a!$\-$bO1S1cO1S1dO1S1e!$]'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$qS1f!%ew$UQ1ZO1O3O3O4g00[OS1gQ1Cg0158S1!%d&$f5O2g016LS1iQ1>g02ITQ1PQ1PfDQ1FQ!%fQ$jO2g00DCS1kf:O1O2f:g018[S1l!sl%?O2O3Q!sz'!s4$O3Q1gQ11Q1NO1g00hES1m!sF%6O2Q!s2'@!s`%!sP%!%dh$0O2S1nO1S1og00ajS1p!sR%7O2Q!s2'A!s^+Bg00_?S1q!s?%8O2Q!s2'BO2O3g02J!t;&9g01<_S1rQ1;Q1\!s+$!ub$H!%e+95!%e/%!v~1sO2Q1kf>O1O2O2O2fLf=f<O6g02LC!uP+D!t|-!s2$!tD4IQ!sq'?!sq+>f=O5Q1KQ1LQ1NQ!%g`,Z;S1tfJQ1jO2Q!s0%F!t|17!tq,uO1S1vO2O4Q1VO3!s}$3Q1WQ1Xf?f>O3g00AaS1w!s7$O2Q!%fq$@Q1tfM!t1&LQ1ZQ1[!u%0M!u%+C!u%&1!z#-4f=Q!%l]~!%l]wXfWfVfUfTfSfRfQfPfOfNfMfLfK!%ly-O[Q1Dg00E\S1x!uY1!uO/!te$!tT92RTfT!t;%!vR$M!sg%Q1B!%jW$y!w0%fRO2S1zfQfSO@!tB%G[S1{!sg'UO3Q1D!ur'!sv$LfUfKQ1zg00HlS1|O7Q1DQ!tu^J!vR,fW!zC'0fNQ1bO4S1}O2S1~fLfKg00KFS20!x]5!w{5fIO6!yc+fOQ1TO2S21O2S22!ud/L]S23Q1X!y^:!yYj!xN$HfIOB!tD%N2S24!t<3fIO4!sE%OKS25!sE=PcS26fKfR!yS$Hg00R?S27g00R\S28Q1]g00SWS29Q1BfFO2S2:O2Q!s@'ThS2;fY!|a%fP!x-$g00UHS2<Q1XfKfGg00V[S2=fFO1!tD'WoS2>!%wx&DQ1EQ1]f0O2S2?g00XPS2@f0Q!%w3$i201xpB0120S2AfF!y\$Q2@Q1]Q2:O2S2Bg00XlS2CQ1XfLfHQ!t{%GO2S2DO4!%zE$!z9$!|}&Q1~fLQ22fGQ2:O5!sv+fGO2!t^'t!sC%2fS!s:%2@Q2:g00ZX!#4m&6O1O1!s3$Q!s%-!#6u'S2EO1S2!vQ$!s~%g00[5S2H!#8L$fOQ1PfR!u\%3!s:2!t0%u!sn%!sG$!th&!#9-%[iS2JfO!sO$9O1S2KO2Q1]!v:%!sK$Q2J!so&8O1S2L!sF/!uU$Sg00\IS2MO2fR!un/RQ2LO2g00]gS2N!ut+1]fNO2S2O!t10N!t1$:O1S2P!t14N!uS$S2QQ1P!#:z'!|K$Rg00`SS2SO2S2T!t2&HQ1EQ2Q!#:q6!s%8!w:+5!wI1!s%42E!vg%U!#;Y32V!s93!s$5S2WO2!uH$!tfJ!to5!s%J!se2H!tP,XO1S2YO1!s$aS2ZfNO2!x[&!#7?%JfK!wz&w!}h$!zi'C3S2[!}z%SQ2!}q%!xf$o!#>\'J!#<\%nQ1}!s;+!xN$\!#A~$!y?'!xj'JO2Q2R!s@$g00cAS2]g00c[S2^Q12fX!z5$d;S2_Q1`Q1aO1fY!t~+EQ1tQ1Pg00dRS2`!t<-aQ!s5'JO2O2!#;g&IO1O2Q1tg00eiS2bg00gJS2c!#4#&t!#4r$giS2dQ12Q1B!#<Q&fXO4O5!tH'2]Q2^Q1N!#AX'!t4$Q2_!s=2!tZ$eO2S2fg00iZS2g!#5q&!u7&2T!#3U']!sf'nQ2\!un$k8S2h!s0$lSS2i!s['g00mkS2jQ2a!v#/2;Q2fO1g00oFS2kO2g010cS2l!t-&Bg0129S2m!ud&!s/+1Dg012SS2n!#C--f1f0O4S2o!#<L+fZO1!~+'f1!x[%!~5$J!#6_%!~:$pO2S2qQ1t!sh$2S2r!#D?$i211npB0121O2i221p!s3$2O2!#76'!te$H!t/&Of0O2Q!#8F$tfO!#8K%!uh-g012jS2s!#5L%!&+i'2tO2!}QW!~YIuO2S2v!tj/Q2vQ2K!tk%!w<$3JS2wg013cS2x!x{+VO2S2y!{|+!s5$zQ1PfQQ1TO2f1O4O1!v%%pB1120!|<'C!#KU'!w8$iQ1>fM!s-%g016iS2{g018>S2|Q1PQ!#L8&!z;$}fO!v'&7O1S2~!#Fe$h!sH+O3!}N&g01:0S30fMO1!wG&RQ2}!uF$;LS31!#>p6!uj'!s$k!tG$!#Cr\A!#Cr,X!#Cr+OQ1bO4O2fMfCQ!#CgIJ!#Cg,Q1PfP!#JL'FO1O2S32O2fRfTO@!#F@-XfMfMfLfC!#F~%!~9$V!#FB$!#D7~!#D7&MfCfIfJOB!t?$6fCfSfPfOfIQ27!#C$$Q2D!#C3&Q2;!~/$2O2fQ!tr&m!z+$C!#MZ%D!us&Q!us+G!us%3!#Mi&_g02MXS34Q1t!sF&Q2PO2O!~Y$!#Mf-i232jv!~P$!#@H&!#9e%AfC!#CH%[Q1XfCfTQ32!#9S+B!{7+AO2Q32!#4/%<Q!|i-LO!#QW+LO2Q33!#QZ$f0O2S35O4Q2w!#3=&PfR!&7o%!sH$!uF$6!~'$Q36!sE&TO2S37!zR$1!sa-tfS!#P_%!sa$2O2S38!sa&8!sE&v!{2&1!u3$?fGf3O1fPf3O1O3!~<+!s+/!~H$W!#F$$CO3!{|5f0!{{_VfYfXfWQ!#NS'TO2fSfU!zx$!wK+WfX!#NK0ZfYfOfXfN!s\&UO2Q!#NMeM!}Y-Z!}Y,Q!#NM$39O2S3:fOfN!}_KL!}_+37O2S3;fTfV!uR%!}$~!}$+OfNfKfL!}$&!#N44L!{/%!#N/5!s@'6fNfUfRfQfK!}\-p!}\/\!}\&S!}\&<Q1XfNfJQ2=fI!#MZ%Q!#MU$2AfI!#L~/pO2S3<Q!#Ly$OfK!#=@%JO2S3=!#Ly73:fOQ3;fJQ2p!#Ly-J!#<i'2qfVO!#I|&2pQ!#L<%Q!#L7'RQ1PfU!#L70!s:&!#L&3!#K]$!#Ku8UQ!#Km5VQ2MO2!zO%!s:'!sO&!#Kc0Q!t42QQ!#KX5Q!#KX$3>!#KX-WO2S3?Q2SO2S3@!uS,EQ3>Q!#Is&2ZfQO!#Ga1MfN!#Ga-!t]'[!ww%VQ37!#G\6MO!#G\&39!s;+!tR$A!#G\8MO2Q3?!xV&!#Eb$2f[!#EX$!#GM&\O!#GM1!#G9'!t$$B!s5+MO!#GH,L!#GH%Q2bQ!#G>0Q!#G93[!#G9?!s}$!#G94WO2O2S3CQ2g!{>'!ts&3@!yl+!#G1,3AO2Q2hO2Q!#G#+Q2jQ3B!uT/2;Q3CO1Q2kO2Q!#Fp&3<Q!#Fk6Q!#Ff$!#FW/]!#FW/!wV$!y4$M!|=&L!uC%!#FH%!#FC&!#F>@R!#F>/!#U,$S3D!w]12sfRQ2tO2Q2uO2S3E!#E//3E!#E/,Q2w!#;:-YO2S3F!yE+!s5$GQ1PfT!#D}K!u^$iQ1>fP!s-%Q2{Q!#Ds0!yB$HfRO2Q!#Dk1W!#Dk,Q30fP!#Df'UQ3HO2Q!#Da5L!#Day!}4&XfY!#:c0[fZfPfYfO!#:c%!yv$!#:cdN!#:c,[!#:c+R!#:c%!xV$JfPfO!#:cJM!#b,-S!#?f%KO2S3LfUfW!#:m~!#:m0PfOfLfM!#:m;M!#:m;!s@'6fOfVfSfRfL!#:m+3=!#:m-]!#:m%T!#:m-OfKQ2=fJ!#:m3J!#:m-3=O2S3M!#:m%PfL!}V&!vJ$N!#:m8JfPQ3LfKQ3=!#:m-K!}=-!sC%2fW!#4-%@Q3=!#:t4SQ1PfV!#:t0!s:&!#:t7S!#:t9V!#:t6W!#:t$V!td/V!#:t6RO2S3!#_Y0R!#:w33D!#:m-XO2S3P!#:m%Q!uL,!sN$!#:m,R!|_3NfO!#:m-O!sa&[!ww%WQ3K!#:m6!t}$!#:m$I!s;+!tR$R!#:m8NO2Q3P!#:m1\!#:m0]O!#:m:!t$$S!s5+NO!#:m,M!#:mM\!#:m?!#^d$!#:m3!tK$!}e$UQ2g!{A'!wL'Q!yh+!#:p-R!#:p9S!uW/2;Q3U!#:p3M!#:pK^!#:p/!wY$!yj$N!|@&MO2S3VO2S3W!#:vQS!#:v/S!#Z64Q2sfS!#:s-X!#:s0X!#:s<ZO2S3Y!yK+!s5$Z!#D{%!#:sI!ua$iQ1>fQ!#:s:!w{$[fS!#:s4X!#:s1Q!#:s'VQ3[!#:s8M!#:sr!t@$!#:<\E!#:<,\!#:<+S!#XT&QfG!#:6JN!#XT1T!#U_'J!#U_$\O2fVfX!#XT0\fQfQfPfG!#<d%!{j$!#XT~!#XT1QfGfMfN!#XT'GfWfTfSfM!#:/,N!#:/-^!#:/%U!#XT7H!us&U!us+K!us%]!#XT'Q!#XO'K!#XO;!#XI6EfG!#5L%[Q1XfGfXQ3\!#XI6EO2Q3\!~/&!#XI/PO!#XI+PO2Q3]Q!#X?3V!#X?$!#X50V!#?M%^!z3$!#X50W!#X5$!#X'0W!#X'4Kf3O1fT!#X'GPfG!#X':!v+&Zf[O3S3_!yb/^f]fSf\fR!yb&YO!#CHgQ!|2-^!|2,U!#CH%`O2S3afSfR!|8KP!#W,+^O2S3bfXfZ!#C>~!#C>0SfRfOfP!#C>;P!#C>;!s@'6fRfYfVfUfO!|5-V!|5/`!|5&W!#C>-RfNQ2=fM!#C>3M!#C>/VO2S3c!#C>%SfO!#9|%NO2S3d!#C>8afSQ3bfNQ3V!#C>%!#A+$EQ3WfZ!#<F%@Q3V!#C04VQ1PfY!#C00!s:&!#C07V!#C09Y!#C06Z!#C0$Y!#;8,!sO'!#C00U!t42U!#V~6!#Xt$S3e!#C7-[O2S3f!#C7%g!uS,EQ3e!#C7-UO!#C71QfR!#C7-!#}\%!#3d$RfZQ3^!#C76QO!#C7'`!s;+!tR$h!#C78QO2Q3f!#C71_!#C70`O!#C7:!t$$i!s5+QO!#C7,P!#C7M_!#C7?!#Z:$!#C73[O2O2S3jQ2g!{7'!ts&3g!yl+!#C4-h!#C49i!uT/2;Q3j!#C43c!#C4Ka!#C4/!wV$!y4$Q!|6&P!uC%!#C-OV!#C-/!#K~$S3kO!#C12V!#C1-l!#C10l!#C1<]O2S3m!yE+!s5$nQ1PfX!#C1K!u^$iQ1>fT!#C1:!yB$ofV!#C14[!#C11T!#C1'YQ3o!#C18P!#C1u!#:I'_f^fTf]fS!#:I%!yc$!#:IdR!#:I,_!#:I+V!#:I%pO2S3qfTfS!#:IJQ!#Vk-W!#>D%rO2S3sfYf[!#:S~!#:S0TfSfPfQ!#:S;Q!#:S;!s@'6fSfZfWfVfP!#:S,d!#:S-a!#:S%X!#:S-SfOQ2=fN!#:S3N!#:S/dO2S3t!#:S%TfP!}C&OO2S3u!#:S8qfTQ3sfOQ3d!#Vk-O!}&-!sC%!#f-$!sG%3d!#:a4WQ1PfZ!#:a0!s:&!#:a7W!#:a9Z!#:a6[!#:a$Z!td/Z!#:a6VO2S3v!sw0V!#Vk4k!#:Z-\O2S3w!#:Z%x!uL,!sN$!#:Z,VO!#:Z1RfS!#:Z-!$/=&[!ww%[Q3r!#:Z6!'0a$Q1nQ3p!s;+!tR$y!#:Z8RO2Q3w!#:Z1`!#:Z0aO!#:Z:!t$$z!s5+RO!#:Z,Q!#:ZM`!#:Z?!#Z#$!#:Z3!tK${O2S3|Q2g!{A'!wL'x!yh+!#:]-y!#:]9z!uW/2;Q3|!#:]3t!#:]Kb!#:]/!wY$!yj$R!|@&QO2S3}O2S3~!#:cQW!#:c/W!#Vk8W!#:`,40!#:`/40!#:`<^O2S41!yK+!s5$2!#Dh%!#:`I!ua$iQ1>fU!#:`:\O2S43fW!#:`4\!#:`1U!#:`'ZQ43!#:`8Q!#:`p!t>$!#::\I!#::,`!#::+W!#Vi&UfK!#:4JR!#Vi1X!#St'NO1O2S44O2fZf\!#Vi0`fUfUfTfK!#<b%!{h$!#Vi~!#Vi1UfKfQfR!#Vi'Kf[fXfWfQ!#:,,u!#:,-b!#:,%Y!#Vi7L!us&Y!us+O!us%5!#Vi5O!#ViOI!$Bs&!$Ba&\Q44!#Vi6IO2Q44!~,&<Q2xQ2eQ2\Q45!#VW4Z!#VW6Z!#?9$46!yy$!#VW0[!#VW6[!#VW4Of3O1fX!#VWGTfK!#VW8!y<+af`fVf_fU!y<&\O!#BxgU!{d-b!{d,Y!#Bx$47O2S48fWfV!{jKT!{j+46O2S49f\f^!#Bn~!#Bn0WfVfSfT!#Bn;T!#Bn;!s@'6fVf]fZfYfS!{g-}!{g/d!{g&[!#Bn-VfRQ2=fQ!#Bn3Q!#Bn/}O2S4:!#Bn%WfS!#9T%RO2S4;!#Bn748fWQ49fRQ3}!#Bn$3!#VC'~f^!#;v%@Q3}!#B`4ZQ1Pf]!#B`0!s:&!#B`7Z!#B`9]!#B`6^!#B`$]!#:h,!sO'!#B`0Y!t42Y!#VC6!#X9$S4<!#Bg-_O2S4=!#Bg$4>!uS,EQ4<!#Bg-!$L~+!#31%UfV!#Bg-!$&s&[!wp%^Q46!#Bg6UO!#Bg&47!s;+!tR$?!#Bg8UO2Q4=!#Bg1c!#Bg0dO!#Bg:!t$$@!s5+UO!#Bg,T!#BgMc!#Bg?!#YW$!#Bg3_O2O2S4AQ2g!{7'!ts&4>!yl+!#Bd,4?!#Bd84@!uT/2;Q4A!#Bd24:!#BdKe!#Bd/!wV$!y4$U!|6&T!uC%!#B^OZ!#B^/!#KV$S4BO!#Ba2Z!#Ba-C!#Ba0C!#Ba<aO2S4D!yE+!s5$EQ1Pf\!#BaK!u^$iQ1>fX!#Ba:!yB$FfZ!#Ba4_!#Ba1X!#Ba']Q4F!#Ba8T!#Ba~!#BaSV!#9{,c!#9{+Z!#9{%GO2S4HfXfW!#9{JU!#Uu-[!#=b%!xd$Jf]f_!#:,~!#:,0XfWfTfU!#:,;U!#:,;!s@'6fWf^f[fZfT!#:,+4;!#:,-e!#:,%\!#:,-WfSQ2=fR!#:,3R!#:,-4;O2S4K!#:,%XfT!|u&SO2S4L!#:,8HfXQ4JfSQ4;!#Uu-!#~8-!sC%!#d}$!sG%4;!#:;4[Q1Pf^!#:;0!s:&!#:;7[!#:;9^!#:;6_!#:;$^!td/^!#:;6ZO2S4M!sw0Z!#:>34B!#:4-`O2S4N!#:4%O!uL,!sN$!#:4,ZO!#:41VfW!#:4-!$&7&[!ww%_Q4I!#:4-2z!#:'&G!#3d'!tI$P!#:'8VO2Q4N!#:'1d!#:'0eO!#:':!t$$Q!s5+VO!#:',U!#:'Md!#:'72y!#9z6!tB$RO2S4SQ2g!{/'!w:'O!yV+!#9}-P!#9}9Q!uN/2;Q4S!#9}3K!#9}Kf!#9}/VO!#9}&V!|-&UO2S4TO2S4U!#:'Q[!#:'/[!#Uc8[!#:$-!#iz/Q4V!#:$<bO2S4W!yB+!s5$X!#D0%!t{$Y!#:'F!ud$iQ1>fY!#:':!w~$Z!$H<$!#:'0`!#:'1Y!#:''^Q4Z!#:'8U!#:'n!t<$!$TJhd!#:%+[!#Ud&Y!$@_LV!#Ud1\!#Ro'R!#Ro$[O2f^f`!#Ud0dfYfYfX!$C5'!{i$!#Ud~!#Ud1YfOfUfV!#Ud'Of_f\f[fU!#9t,L!#9t-f!#9t%]!#Ud7P!us&]!us+S!us%\!#Ud5S!#UdOM!$=/&!$<z&`Q4[!#Ud6MO2Q4[!~-&<Q2xQ3TQ3RQ4\!#Ud4^!#Ud6^!|M&]!yy$!#Ud0_!#Ud6_!#Ud4Sf3O1f\!#UdGXfO!$^BtX!{@-e!{@,\!{@'ZfY!{@KW!#U:+YO2f_fa!#B0~!#B00[fZfWfX!#B0;X!#B0;!s@'6fZfaf^f]fW!{:-T!{:/h!{:&_!#B0-ZfVQ2=fU!#B03U!#B0/!y@$^!#B0%[fW!#9$%VO2S4_!#B06!w^-f!w^,]!#F{%`O2f!%6s&4]O2fVQ4T!#U]%!#o;$EQ4Ufb!#;p%@Q4T!#BH4^Q1Pfa!#BH0!s:&!#BH7^!#BH9a!#BH6b!#BH$!$w--!sO'!#BH0]!t42]!#U]6!#WS$S4a!#BO-cO2S4b!#BO%c!uS,EQ4a!#BO-!$GG+!#3&%YfZ!#BO-!$%R&[!x>%bQ4]!#BO-3G!#BO&!$+q+!tI$d!#BO8YO2Q4b!#BO1g!#BO0hO!#BO:!t$$e!s5+YO!#BO,X!#BOMg!#BO73F!#BO6cO2O2S4fQ2g!{K'!tj&4c!yZ+!#BL-d!#BL9e!uK/2;Q4f!#BL3^!#BLKi!#BL/YO!#BL&Y!|J&XO!#UKT^!#BF/!#K+$S4gO!#BI2^!#BI-h!#BI0h!#BI<eO2S4i!y<+!s5$jQ1Pf`!#UKK!u^$iQ1>f\!#BF:!y9$kf^!#BF4c!#BF1\!#BF'aQ4k!#BF8X!#BFr!#8>~!#8>&\f[fXfY!#8>;Y!#8>;!s@'6f[fbf_f^fX!#8>,_!#8>-i!#8>%`!#8>-[fWQ2=fV!#8>3V!#8>/_O2S4l!#8>%\fX!zr&WO2S4m!#8>Ag!#8>+^!#8>%nO2f\!#Wc+_!#?a%oO2fWQ4_!#Sx-W!{1-!sC%!#bZ$!sG%4_!#8V4_Q1Pfb!#8V0!s:&!#8V7_!#8V9b!#8V6c!#8V$b!td/b!#8V6^O2S4p!sw0^!#Sx4g!#8O-dO2S4q!#8O%r!uL,!sN$!#8O,^!zY'3_!sn$w!x7$!sV&[!xD%cQ4o!#8D/Z!#8D&n!~-+!t>$s!#8D8ZO2Q4q!#8D1h!#8D0iO!#8D:!t$$t!s5+ZO!#8D,Y!#8DMh!#8D8Y!#8D6!tB$uO2S4vQ2g!{T'!w/'r!yK+!#8G-s!#8G9t!uN/2;Q4v!#8G3l!#8GKj!#8G/ZO!#8G&Z!|S&YO2S4wO2S4x!#8MQ_!#8M/_!#Sm8_!#8J-y!#8J0y!#8J<fO2S4z!yB+!s5${!#B@%!#8JI!ua$iQ1>f]!#8J:!w{$|!$E$$!#8J0d!#8J1]!#8J'bQ4|!#8J8Y!#8Jl!t:$!$Q,hh!#5V+_!#KN&]!$=\LZ!#Sh1`!#Ps'V!#Ps$}O2fbfd!#Sh0hf]f]f\!$@2'!{d$!#Sh~!#Sh1]fSfYfZ!#Sh'Sfcf`f_fY!#:<,m!#:<-j!#:<%a!#Sh7!%`/&a!us+W!us%~!#Sh5W!#ShOQ!$:+&!$9w&dQ4}!#Sh6QO2Q4}!~%&!#Sh${Q3yQ4~!#Sh4b!#Sh6b!#;,$50!yy$!#Sh0c!#Sh6c!#Sh4Wf3O1f`!#ShG\fS!#Sh9!xp~!xp+^f]fZf[!#@b;\!#@b;!s@'6f^fefbfaf[!yL-w!yL/l!yL&c!#@b-^fZQ2=fY!#@b3Y!#@b/wO2S51!#@b%_f[!#75%ZO2S52!#@bAj!~2,a!#@b$53O2f_!}`&50O2fZQ4w!#@X$!#k@%EQ4xff!#9}%@Q4w!#@J4bQ1Pfe!#@J0!s:&!#@J7b!#@J9e!#@J6f!#@J$!#LD-!sO'!#@J0a!t42a!#Qz6!#Sp$S54!#@Q-gO2S55!#@Q$56!uS,EQ54!#@Q-!$BV+!}<&]f^!t'&w!x1$!sa&!}I$^ffQ50!#@\/n!#@\%53!#:@'!tI$7!#@\8]O2Q55!#@\1k!#@\0lO!#@\:!t$$8!s5+]O!#@\,\!#@\Mk!#@\8m!#@\6gO2O2S59Q2g!{K'!tj&56!yZ+!#@Y,57!#@Y858!uK/2;Q59!#@Y251!#@YKm!#@Y/]O!#@Y&]!|J&!%3Q$!#@SPb!#@S/!#I-$S5:O!#@V2b!#@V,5;!#@V/5;!#@V<iO2S5<!y<+!s5$=Q1Pfd!#@VK!u^$iQ1>f`!#@V:!y9$>fb!#@V4g!#@V1`!#@V'eQ5>!#@V8\!#@Vp!#6{5]!#6{;!s@'6f_fffcfbf\!#6{+52!#6{-m!#6{%d!#6{-_f[Q2=fZ!#6{3Z!#6{-5!{D$?!#6{%`f\!yW&[O2S5@!#6{Ak!#6{+b!#6{%AO2f`!#P_+c!#<X%BO2f[Q52!#P_-[!yn-!sC%!#]e$!sG%52!#7;4cQ1Pff!#7;0!s:&!#7;7c!#7;9f!#7;6g!#7;$f!td/f!#7;6bO2S5C!sw0b!#7>35:!#74-hO2S5D!#74%E!uL,!sN$!#74,bO!#741^f_!#74-!#z@&[!xO%gQ5B!#74-4!$8^&5A!|v+!tI$F!#748^O2Q5D!#741l!#740mO!#74:!t$$G!s5+^O!#74,]!#74Ml!#74741!#746!tB$HO2S5IQ2g!{_'!w:'E!yV+!#77-F!#779!%m?-Q2;Q5I!#773?!#77Kn!#77/^O!#77&^!|^&]O2S5JO2S5K!#7=Qc!#7=/c!#Pj8c!#7:-L!#7:0L!#7:<jO2S5M!yB+!s5$N!#A0%!#7:I!ua$iQ1>fa!#7::!w{$O!$?O$!#7:0h!#7:1a!#7:'fQ5O!#7:8]!#7:j!t8$!$KRhl!#5_+c!#Ph&a!$8OL^!#Ph1d!#Ms'ZO1O2S5PO2fffh!#Ph0lfafaf`fW!#Ph%!{b$!#Ph~!#Ph1afWf]f^!#Ph'Wfgfdfcf]!#:E,@!#:E-n!#:E%e!#Ph7X!us&e!us+[!us%Q!#Ph5[!#PhOU!$4w&!$4j&hQ5P!#Ph6UO2Q5!%:u%!#Ph$4RQ4PQ5Q!#Ph4f!#Ph6f!#;6%R!yy$!#Ph0g!#Ph6g!#Ph4[f3O1fd!#PhG`fW!#Ph:!#?R4_!#?R;`!#?R'bfifffef_!x3-J!x3/p!x3&g!#?R-bf^Q2=f]!#?R3]!#?R/JO2S5S!#?R%cf_!#5r%^O2S5T!#?RAn!|q,e!#?R%UO2fc!#OO&RO2f^Q5J!#OO%!#fo$EQ5Kfj!#8b%@Q5J!#?:4fQ1Pfi!#?:0!s:&!#?:7f!#?:9i!#?:6j!#?:$!$zW-!sO'!#?:0e!t42e!#OO6!#QE$S5V!#?A-kO2S5W!#?A%X!uS,EQ5V!#?A-!$<9+!{{&afb!#?A-!#w5&!|0$bfjQ5R!#?A/E!#?A&U!#8}'!tI$Y!#?A8aO2Q5W!#?A1o!#?A0pO!#?A:!t$$Z!s5+aO!#?A,`!#?AMo!#?A8D!#?A6kO2O2S5[Q2g!{K'!tj&5X!yZ+!#?>-Y!#?>9!$rB-Q2;Q5[!#?>3S!#?>Kq!#?>/aO!#?>&a!|J&!%'z$!#?8Pf!#?8/!#Gv$S5!%\l12sff!#?;-]!#?;0]!#?;<mO2S5^!y<+!s5$_Q1Pfh!#?;K!u^$iQ1>fd!#?;:!y9$`ff!#?;4k!#?;1d!#?;'iQ5`!#?;8`!#?;n!#6_5a!#6_'cfjfgfff`!#6_,!$2+/q!#6_%h!#6_-cf_Q2=f^!#6_3^!#6_/TO2S5a!#6_%df`!y;&_O2S5b!#6_Ao!#6_+f!#6_%cO2fd!#O3+g!#:{%dO2f_Q5T!#O3-_!yR-!sC%!#Zv$!#6w%!$2D5gQ1Pfj!#6w0!s:&!#6w7g!#6w9j!#6w6k!#6w$j!td/j!#6w6fO2S5e!sw0f!#O34\!#6p-lO2S5!%89%5!%89/5\!#6p-fO!#6p1bfc!#6p-!#u^&[!xO%kQ5d!#6p/X!#6p&c!|Z+!tI$!%809bO2Q5!%802p!#6p0qO!#6p:!t$$!%80+bO!#6p,a!#6pMp!#6p8W!#6p6!tB$jO2S5kQ2g!{_'!w:'g!yV+!#6s-!%8&95!%8&25k!#6s3a!#6sKr!#6s/bO!#6s&b!|^&aO2S5!u4$m!#6yQg!#6y/g!#O38g!#6v-n!#6v0n!#6v<nO2S5!$gD+!s5$p!#@l%!#6vI!ua$iQ1>fe!#6v:!um$q!$9-$!#6v0l!#6v1e!#6v'jQ5q!#6v8a!#6vh!t6$!#O1\Y!#5],p!#5]+g!#O1&ef[!#O1Jb!#O11h!#L<'^!#L<$rO2fjfl!#O10pfefefd!$Aq&!{`%!#O1~!#O11ef[fafb!#O1'[fkfhfgfa!#:C,b!#:C-r!#:C%i!#O17!#6,$!z7$!us&_!us%s!#O15_!#O1OYf!$M1%!$0-&lQ5r!#O16YO2Q5r!}}&!#O1$uQ4sQ5s!#O14j!#O16j!#;4%t!yy$!#O10k!#O16k!#O14_f3O1fh!#O1Gdf[!#O1:!#?64c!#?6'ffmfjfifc!wq-l!wq/t!wq&k!#?6-ffbQ2=fa!#?63a!#?6/!~K$u!#?6%gfc!#5V%bO2S5v!#?6Ar!|W,i!#?6%wO2fg!#No&tO2fbQ5l!#?+$!#e#%EQ5mfn!#8F%@Q5l!#>v4jQ1Pfm!#>v0!s:&!#>v7j!#>v9m!#>v6n!#>v$m!#78,!sO'!#>v0i!t42i!#No6!#Pe$S5x!#>}-oO2S5y!#>}%z!uS,EQ5x!#>}-!$7;+!{a&eff!#>}-!#t&&!{n$ffnQ5t!#>}/j!#>}&w!#8a'!tI${!#>}8eO2Q5y!#>}1s!#>}0tO!#>}:!t$$|!s5+eO!#>},d!#>}Ms!#>}8i!#>}6oO2O2S5}Q2g!{K'!tj&5z!yZ+!#>z-{!#>z9|!uK/2;Q5}!#>z3u!#>zKu!#>z/eO!#>z&e!|J&dO2S5~O!#NrRj!#>w/!#G]$S60O!#>z2j!#>z,61!#>z/61!#>z<qO2S6!%bu+!s5$3Q1Pfl!#>zK!ua$iQ1>fh!#>z:oO2S64fj!#>z4o!#>z1h!#>z'mQ64!#>z8d!#>zl26fgfnfkfjfd!#6F,v!#6F-u!#6F%l!#6F-gfcQ2=fb!#6F3b!#6F/vO2S65!#6F%hfd!xz&cO2S66!#6FAs!#6F+j!#6F$67O2fh!#NV+k!#:H$68O2fcQ5v!#NV-c!y6-!sC%!#Y}$!#6^%v!#6^4kQ1Pfn!#6^0!s:&!#6^7k!#6^9n!#6^6o!#6^$n!td/n!#6^6jO2S69!sw0j!#6a360!#6W-pO2S6:!#6W$6;!uL,!sN$!#6W,jO!#6W1ffg!#6W-!#O9&[!xO%oQ68!#6W/{!#6W%6!%0C+!tI$<!#6W8fO2Q6:!#6W1t!#6W0uO!#6W:!t$$=!s5+fO!#6W,e!#6WMt!#6W8z!#6W6!tB$>O2S6?Q2g!{_'!w:';!yV+!#6Z,6<!#6Z86=!uN/2;Q6?!#6Z265!#6ZKv!#6Z/fO!#6Z&f!|^&eO2S6@O2S6A!#6]Qk!#6]/k!#NV8k!#6Z-B!#6Z0B!#6Z<rO2S6C!yB+!s5$D!#@S%!#6ZI!ua$iQ1>fi!#6Z:!w{$E!$5b$!#6Z0p!#6Z1i!#6Z'nQ6E!#6Z8e!#6Zf!t4$!#NT\]!#5[,t!#5[+k!#NT&if_!#NTJf!#NT1l!#K_'bO1O2S6FO2fnfp!#NT0tfififh!$>K&!{^%!#NT~!#NT1if_feff!#NT'_foflfkfe!#:A+66!#:A-v!#:A%m!#NT7`!us&m!us+c!us%G!#NT5c!#NTO]!$,}&!$,p&pQ6F!#NT6]O2Q6!&qu%!#NT$5HQ5FQ6G!#NT4n!#NT6n!#;2%H!yy$!#NT0o!#NT6o!#NT4cf3O1fl!#NTGhf_!#NT:6fifpfmflff!#>r,~!wW/w!wW&n!#>r-jffQ2=fe!#>r3e!#>r-!#4v$I!#>r%kfg!#5:%fO2S6J!#>rAv!|=,m!#>r%KO2fk!{k&6HO2ffQ6@!#N:%!#d-$EQ6Af!$]D&@Q6@!#>Z4nQ1Pfq!#>Z0!s:&!#>Z7n!#>Z9q!#>Z6r!#>Z$q!#6t,!sO'!#>Z0m!t42m!#N:6!#P0$S6L!#>a-sO2S6M!#>a%N!uS,EQ6L!#>a-!$4c+!{G&ifj!#>a-!#rm&!{T$jfrQ6H!#>a-5=!#>a&K!#8E'!tI$O!#>a8iO2Q6M!#>a1w!#>a0xO!#>a:!t$$!s5,iO!#>a,h!#>aMw!#>a75<!#>a6sO2O2S6QQ2gfx!#>^0N!yZ+!#>^-O!#>^9P!uK/2;Q6Q!#>^3I!#>^Ky!#>^/!t7$!xz$i!|J&!$u4$!#>XP!#eV/!#G>%S6RO!#>[2n!#>[-!&;w/Q6S!#>[<!sU$T!y<+!s5$UQ1Pfp!#>[K!u^$iQ1>fl!#>[:!y9$Vfn!#>[4s!#>[1l!#>['qQ6V!#>[8h!#>[j!#5f$kfgQ2=ff!#5f3f!#5f/JO2S6W!#5f%lfh!xB&gO2S6X!#5fAw!#5f+n!#5f%YO2fl!#MZ+o!#9N%ZO2fgQ6J!#MZ-g!xY-!sC%!#Xh$!#5~%!$,'5oQ1Pfr!#5~0!s:&!#5~7o!#5~9r!#5~6s!#5~$r!td/r!#5~6nO2S6[!sw0n!#MZ4R!#5w-tO2S6\!#5w%]!uL,!sN$!#5w,nO!#5w1jfk!#5w-!#qq&[!xO%sQ6Z!#5w/N!#5w&!&D$+!tI$^!#5w8jO2Q6\!#5w1x!#5w0yO!#5w:!t$$_!s5+jO!#5w,i!#5wMx!#5w8M!#5w6!tB$`O2S6aQ2gfy!#5z0]!yV+!#5z-^!#5z9!#|J-Q2;Q6a!#5z3W!#5zKz!#5z/jO!#5z&j!|^&iO2S6bO2S6c!#6$Qo!#6$/o!#MZ8o!#5}-d!#5}0d!#5}<vO2S6e!yB+!s5$f!#?s%!#5}I!ua$iQ1>fm!#5}:!w{$g!$3m$!#5}0t!#5}1m!#5}'rQ6g!#5}8i!#5}d!t2$!#MX\a!#5Y,x!#5Y+o!#MX&mfc!#MXJj!#MX1p!#Jc'f!#Jc$hO2frft!#MX0xfmfmfl!$<T&!{\%!#MX~!#MX1mfcfifj!#MX'cfsfpfofi!#MX,XO!#I#,z!#I#%q!#MX7d!us&q!us+g!us%i!#MX5g!#MXOa!$+J&!$+=&tQ6h!#MX6aO2Q6h!}y&!#MX$jQ5hQ6i!#MX4r!#MX6r!#;0%j!yy$!#MX0s!#MX6s!#MX4gf3O1fp!#MXGlfc!#MX:<Q1XfmfiQ2=fh!#>=3i!#>=/bO2S6k!#>=%ofk!#4]%jO2S6l!#>=Az!{b,q!#>=%mO2fo!#L}&jO2fjQ6b!#>3$!#bU%EQ6cfv!#7M%@Q6b!#=}4rQ1Pfu!#=}0!s:&!#=}7r!#=}9u!#=}6v!#=}$u!#6?,!sO'!#=}0q!t42q!#L}6!#Ns$S6n!#>+-wO2S6o!#>+%p!uS,EQ6n!#>+-!$2U+!zl&mfn!#>+-!#p{&!zy$nfvQ6j!#>+/_!#>+&!&>{+!tI$q!#>+8mO2Q6o!#>+1{!#>+0|O!#>+:!t$$r!s5+mO!#>+,l!#>+M{!#>+8^!#>+6wO2O2S6sQ2gf|!#>%0p!yZ+!#>%-q!#>%9!#C[-Q2;Q6s!#>%3k!#>%K}!#>%/mO!#>%&m!|J&!$p7$!#={Pr!#={/!#Fa$S6!#xg12sfr!#=~-u!#=~0u!#=~<yO2S6v!y<+!s5$wQ1Pft!#=~K!u^$iQ1>fp!#=~:!y9$xfr!#=~4w!#=~1p!#=~'uQ6x!#=~8l!#=~h!#5N'j!#5N/lO2S6y!#5N%pfl!x&&kO2S6z!#5NA{!#5N+r!#5N%{O2fp!#Le+s!#8[%|O2fkQ6l!#Le-k!xA-!sC%!#W;$!#5f%!$&y5sQ1Pfv!#5f0!s:&!#5f7s!#5f9v!#5f6w!#5f$v!td/v!#5f6rO2S6}!sw0r!#Le4t!#5_-xO2S6~!#5_$70!uL,!sN$!#5_,rO!#5_1nfo!#5_-!#p$&[!#:C$wQ6|!#5_/p!#5_&{!{I+xO2S71!#5_8nO2Q6~!#5_1|!#5_0}O!#5_:!t$$2!s5+nO!#5_,m!#5_M|!#5_8o!#5_6!tB$3O2S74Q2gf}!#5b/70!yV+!#5b,71!#5b87!#3Y0;Q74!#5b3y!#5bK~!#5b/nO!#5b&n!|^&mO2S75O2S76!#5hQs!#5h/s!#Le8s!#5e,77!#5e/77!#5e<zO2S78!yB+!s5$9!#?[%!#5eI!ua$iQ1>fq!#5e:!w{$:!$1c$!#5e0x!#5e1q!#5e'vQ7:!#5e8m!#5eb!t0$!#Lc\e!#5W,|!#5W+s!#Lc&qfg!#LcJn!#Lc1t!#In'jO1O2S7;O2fvfx!#Lc0|fqfqfp!$:H&!{Z%!#Lc~!#Lc1qfgfmfn!#Lc'gfwftfsfm!#Lc,zO!#Lc,~!#Lc%u!#Lc7h!us&u!us+k!us%<!#Lc5k!#LcOe!$&W&!$&J&xQ7;!#Lc6eO2Q7;!}w&<Q2xQ6>Q6<Q7<!#Lc4v!#Lc6v!#;-$7=!yy$!#Lc0w!#Lc6w!#Lc4kf3O1ft!#LcGpfg!#Lc:!#=}&l!#=}-!#4%$>!#=}%sfo!#4E%nO2S7?!#=}A~!{L,u!#=}$7@O2fs!zz&7=O2fnQ75!#LM%!#aH$EQ76f!$>}&@Q75!#=e4vQ1Pfy!#=e0!s:&!#=e7v!#=e9y!#=e6z!#=e$y!#6#,!sO'!#=e0u!t42u!#LM6!#NC$S7A!#=l-{O2S7B!#=l%C!uS,EQ7A!#=l-!$0L+!zV&qfr!#=l-!#o6&!zc$rfzQ7=!#=l-6!'R:$nQ7@!#7P'!tI$D!#=l8qO2Q7B!#=l0p+01@!#=o/p+01AO!#=r:!t-$E!s5+qO!#=r,p!#=rL!tE%!#=u662!#=u6{O2O2S7FQ2g!tn%!#=u/C!yf+!#=u-D!#=u9E!uQ/2;Q7F!#=u27>!#=uJp+01B!#=x/qO!#=x&q!|Y&pO2S7GO!#L_R!'`F/!#F[%S7HO!#=x2v!#=x-I!#=x0I!#=x<}O2S7J!yN+!s5$KQ1Pfx!#=xK!ua$iQ1>ft!#=x:!yE$Lfv!#=x4{!#=x1t!#=x'yQ7L!#=x8p!#=xf!#5N%?O2S7!'=4&tfp!ws&oO2S7N!#5N@!z{$!#5Q+v!#5Q%OO2ft!#LP+w!#8H%PO2foQ7?!#LP-o!x2-!sC%!#Vf$!#5i%?!#5i4wQ1Pfz!#5i0!s:&!#5i7w!#5i9z!#5i6{!#5i$!&`6-!sO'!#5i0vO2S7Q!sw0v!#5l37H!#5b-|O2S7R!#5b%S!uL,!sN$!#5b,vO!#5b1rfs!#5b-!#nv&[!#:F${Q7P!#5b/D!#5b&O!{:+!tI$T!#5b8rO2Q7R!#5b4A!#5b3!&EW1!#5b,!t-$U!s5+!~<$!#5b&q!#5bPA!#5b8C!#5b6!tE$VO2S7W!#5e%B!#5e0S!yb+!#5e-T!#5e9!'WC-Q2;Q7W!#5e3M!#5eNC!#5e/rO!#5e&r!|p&qO2S7XO2S7Y!#5hQw!#5h/w!#L_8w!#5e-!&Jq/Q7Z!#5e<~O2S7[!yQ+!s5$\!#?m%!#5eI!ua$iQ1>fu!#5e:!x%$]!$00$!#5e0|!#5e1u!#5e'zQ7]!#5e8q!#5e`!t-$!#L]\i!#5g0A!#5g+w!#L`&ufk!#L`Jr!#L`1x!#Ik'n!#Ik$^O2fzf|!#L`/!tF$fufuft!$8q&!{a%!#Lc~!#Lc1ufkfqfr!#Lc'kf{fxfwfq!#Lc+7NO!#Lc+!|1'2O2fy!#Lf7l!uy&y!uy+o!uy%_!#Lf5o!#LfOi!$%c&!$%V&|Q7^!#Lf6iO2Q7!%X^&!#Lf$`Q6^Q7_!#Lf4z!#Lf6z!#;D%`!z&$!#Lf0{!#Lf6{!#Lf4of3O1fx!#LfGtfk!#Lf:!#>-$GO2!#>'%vfrQ7X!#=yDC!{8,y!#=y%aO2fw!#LL&`O2!sp%!#LL$!#a/$EQ7Yf~!#6}%@Q7X!#=a4zQ1Pf}!#=a0!s:&!#=a7z!#=a9}!#=a6~!#=a$}!#5l,!sO'!#=a0yO2S7b!sw0y!#LO6!#NE$S7c!#=k,!#JS%S7d!#=n%e!uY,EQ7c!#=n-!$/D+!zB&ufv!#=n-!#nc&!zO$vf~Q7`!#=n/U!#=n&a!#7C&!tL+f!#=q8uO2Q7d!#=q4D!#=q3EO!#=q9!t1+g!#=t'uO!#=t,t!#=tPD!#=t8T!#=t5!tH&O2S7h!#=t%E!#=t0e!yu+!#=t-f!#=t9!$8Q-Q2;Q7h!#=t2!|-&XO2!#=|NF!#=|/uO!#=|&u!#=|%tO2S7iO!#LcRz!#=y/!#Fn$S7jO!#=|2z!#=|-!$XR/Q7k!#=|;!#Ab$2S7l!yb/!s8$mQ1Pf|!#>&K!ug$iQ1>fx!#>&9!yY+nfzO!#>,2!xT'!#>0-x!#>0'}Q7n!#>08t!#>0c!#5B9D!#5B+z!#5B%oO2fx!#L=+{!#7w%pO2fs!xS&rO2S7q!#LG-s!wn-fsQ7qO!#V`'!#5g%q!#5g4{Q1Pf~!#5g0!s:&!#5g7{!#5g9~!#5g5!tL$!#5j$~!tj/~!#5j6z!t72z!#LJ4j!#5]1AO2S7r!#5]%s!uO,!sQ$!#5],zO!#5]1vfw!#5]-!#n^&[!s3$!u+%7p!#5`/f!#5`&o!z|/!tO$t!#5`8vO2Q7r!#5`4E!#5`3FO!#5`=!t1$u!#5`'vO!#5`,u!#5`PE!#5`8e!#5`9!tH$vO2S7w!#5c%F!#5c0s!yt/!#5f-t!#5f9!$-T-Q2;Q7w!#5f9q!#5fPG!#5f/vO!#5f&v!|9&uO2S7xO2S7y!#5iQ{!#5i/{!#Ld8{!#5f-!#6C/Q7z!#5f?CO2S7{!yh/!s8$|!#@3%!~R$}!#5iF!uj$iQ1>fy!#5i=!x@$~!$/{$!#5i3A!#5i1y!#5i'~Q7~!#5i8u!#5i^!t+$!#Lq\m!#6C0E!#6C+{!#Lq&yfo!#LqJv!#Lq1|!#Iv'rO1O2S80O2f~!vF%!#Lt2Efyfyfx!$8h&!{|+!#Lw~!#Lw1yfofufv!#Lw'o!tS$f|f{fu!#Lz+!{t%s!wC$!#M%-G!#M%%}!#M%7p!v1&}!v1+s!v1%1!#M%5s!#M%Om!$&#&!$%r%!v~$Q80!#M+6mO2Q80!~F&<Q2xQ73Q71Q81!#M+4~!#M+6~!|_%8!z=%!#M+/!vL$!#M/5!s>&!#M22sf3O1f|!#M2Gxfo!#M28!#>K9F!{-,|!{-'z!#Ld&}O2fuQ7i!#>4$!#aC%EQ7y!#3A%Q!#=~%x!#=~4~Q1Pp+01B!#>%0!s=,!#>+7~!#>+8!sX&!#>/7CQ2M!#?_$!+0H-!sX-!#>50}!t@2}!#Lv6!#No$S83!#>?1DO2S84!#>?$85!uh,EQ83!#>?-!$/U+!z7&yfz!#>?-!#o$&!zD$z!u<%82!#>?/w!#>?%!wd+}!wd$!#7b-!t\$6!#>L8yO2Q84!#>L4H!#>L3IO!#>L=!t1$7!#>L'yO!#>L,x!#>LPH!#>L8v!#>L9DO2O2S88!#>I%I!#>I/85!z?/!#>I,86!#>I887!uZ/2;Q88!#>I9x!#>IPJ!#>I/yO!#>I&y!#5S%!$j/$!#>CP~!#>C/!#GR$S89O!#>F2~!#>F,8:!#>F/8:!#>F?FO2S8;!yb/!s8$<!}S&A!#M1K!ug$iQ1>f|!#>F=!y\$=f~!#>F7D!#>F1|!#>F&p!}y$8=!#>I8x!#>Ib!~m%w!vr-fw!w{&vO2S8>O!#VG'!sT%8>!#5<3p!#7V$!vS$C!#5?/!s@1!#5B6!sH%!#5E;C!#5E9D!#5E'C!u1-!sX-!#5E0~!tC1f~!#5E389!#5;1EO2S8!+DS%8!+DS/89!#5;-~O!#5;1zf{!#5;-!#nV&[!s3$!u2%!v/%@!yv$!#5E-79!#5E2~!#5E3!tf$!+Dg9zO2Q8?!#5E4I!#5E3JO!#5E=!t1$!+Dp+zO!#5E,y!#5EPI!#5E778!#5E9!tH$CO2S8D!#5H%J!#5H0@p!zK-!#5H-!+Dv98!+Dv28D!#5H88>!#5HPK!#5H/zO!#5H&z!|K&yO2S8!uE$F!#5NP!y0$!#4t-!yA&!#Lq5!s@%!#5T,G!#5T0G!#5T?GO2S8H!yq/!s8$I!#@@+!#5TI!us$iQ1>f}!#5T=!v&$!~M%!#5W7E!#5W1}!#5W-CQ8J!#5W8y!#5W\!t,$!#Lx\q!#Dp0I!}k+!ww&!#Ds$}fs!#L{Jz!#L{0p!#9y$!#Is%v!#Is$K!#5K%!vP%!#M%2If}f}f|!$9D&p!|:'!#M%~!#M%1}fsfyfz!#M%'!zc$D!uB$!v6$fy!#M/2wO!#M/2K!~R%!zD$!#M27t!v@,B!v@+w!v@%L!#M55w!#M5Oq!$&d&!$&W%!w2$Q8K!#M56qO2Q8!+vN&!#M5$VQ7TQ8L!#M53!{-%!#M84!s>&TO2S8M!zX$!#M;3D!#M;9D!#M;4wf3!$:-%!#M>G|fs!#sJ9!#p7%EQ8Fp!~z%Q!#>?%E!#>?7C!uA&F!#>?3!s@,!#>?:C!#>?<F!#>?9G!#>?'F!#5k,!sX-!#>?/p!#M-,!#Mc0P!t'7!#Nl$S8N!#>R1HO2S8O!#>R%P!uz,EQ8N!#>R,p!$/i/!yl&}f~!#>U-!#o7&!yy$~!uH%8M!#>K/K!#>K1!th&!#>N1!tb$Q!#>N8}O2Q8O!#>N4L!#>N3MO!#>N=!t1$R!#>N'}O!#>N,|!#>NPL!#>N8J!#>N9HO2O2S8S!#>K%M!#>K0!yl$G!sr,!#>K'Q!#>K9R!uZ/2;Q8S!#>K9E!#>KPN!#>K/}O!#>K&}!#59%|!u=%T!#>HTC!#>H2!#H-$S8UO!#>K5C!#>K-!'B;08V!#>K?JO2S8W!yn/!s8$X!}q&E!#>KK!us$iQ1>p!#:]$!#>N;!yk$Yp!#I8%!#>N4H!#>N0!su$!#>Q-FQ8Y!#>Q8|!#>Qa!x%${!x%&zO2S8ZO!#V4'!#5Z%Z!#5Z7!#IP&G!#5Z3!s@,!#5Z:D!#5Z<G!#5Z9H!#5Z'G!u1-!sX-!#5Z3C!tF5C!#Ly4U!#5M1!z/$[!#5M%\!um,!sQ$!#5M0CO!#5M1~p+01@!#5P,p!#n|,[!s6'!uD%!vA%D!#M,4\!#5`5C!#5`3!tu$]!#5`8~O2Q8[!#5`4M!#5`3NO!#5`=!t1$^!#5`'~O!#5`,}!#5`PM!#5`8[!#5`9!tH$_O2S8`!#5c%N!#5c0\p!z`-!#5c-]!#5c9!'V>-Q2;Q8`!#5c9Z!#5cPO!#5c/~O!#5c&~!|`&}O2S8aO2!#5cTD!#5c2D!#M,;D!#5`-!&c3/Q8b!#5`?KO2S8c!yn/!s8$d!#@m+!#5`I!up$!#5`&B!#5`=!xI$!vY$D!#5`7I!#5`4B!#5`-GQ8e!#5`8}!#5`Z!t'$!#M1\u!#M10M!}o0D!#M1%!u>$fw!#M4J~!#M44E!#Ir'z!#Ir$f!#5d%!vT%!#M42M!t@$!s'+A!$:5&p!|G'!#M=~!#M=0!ur&f}f~!#M@'w!tV$!uN$!vE$f}!#M@2{O!#M@2O!#M@+F!#M@7x!vL,F!vL+{!vL%g!#M@5{!#M@Ou!$'W&!$'J,IQ8f!#M@6uO2Q8!%zs&!#M@$vQ7tQ8g!#M@7G!#M@9G!#M@%h!zg$!#M@3H!#M@9H!#M@4{!#M@&E!#M@F!yH&!#MC91EQ8!#Al&Q!#>a%a!#>a7G!u>&J!#>a3!s@,!#>a:G!#>a<J!#>a9K!#>a'!,'f+!s@%J!#>a9F!tF5F!#M=9!#OQ$S8i!#>n1LO2S8j!#>n%k!uz,EQ8i!#>n1!$0S+{!se+!#PC$!#>q1!#oL&!#>q&C!uT%8h!#>g/m!#>g5F!#>g3!tn$l!#>g7p!#P7%8j!#>j4P!#>j3!,+O+!#>j5!t4$m!s8/BO!#>m+p!#FN$O!#>pMP!#>p8l!#>p9LO2O2S8n!#>m%Q!#>m0k!v^$!sr,!#>m'l!#>m9!&/M-Q2;Q8n!#>m9a!#>mPR!#>m-!wE'!yy+B!#5Q$!vL%2S8o!#>vVG!#>v2!#Hn$S8!&VS1!#>y$G!#>y-q!#>y0q!#>y?NO2S8r!z$/!s8$s!~7&I!#>yJ!u|+!#>|&E!#>|=!y}$!uL%!#>|7L!#>|4E!#>|-JQ8t!#>|7!w:%!#?#]2@!#:V%~O2S8u!#5e7!#Ik&K!#5e3!s@,!#5e:H!#5e<K!#5e9L!#5e'K!xg-!sX-!#5e3G!tF5G!#MH4p!#5X1MO2S8v!#5X%w!um,!sQ$!#5X0GO!#5X4Cp+01D!#5X1!#o\&!#5X&D!uG%!vD%H!#MK4|!#5b5G!#5b3!tx$x!#5b;CO2Q8v!#5b4Q!#5b3!%dT1!#5b0!t4$y!s8/CO!#5b0B!#5bPQ!#5b8{!#5b9!tN$zO2S8{!#5e%R!#5e0wp!#^U%!#5e2x!#5e9!${R-Q2;Q8{!#5e9u!#5ePS!#5e2CO!#5e,C!#5e+BO2S8|!#5eVH!#5e2H!#M];H!#5b-}!#5b0}!#5b?OO2S8~!z$/OO2S90!#A5+!#5bL!uy$!#5b&F!#5b=MO2S9!vT$H!#5b7M!#5b4F!#5b-KQ91!#5b;B!#5bX!t+$!#Ma\y!#Ma0Q!~,0H!#Ma,Ff{!#MaI!vq%!#Md3!,};+~O1O2S9!#Jw%K!vX%!#Md2Q!tC$!s'+Ef{!#Md+!|W$!#Md~!#Md4F!$&:$!#Dj%!#Mj&!s:$L!uT$p!#Mt&B!#Mm1p!#]#$O!#Mp0S!#Mp+J!#Mp7|!vX,J!vX'!sq%!v[$3!#Ms4!sD&!#MvMy!$+y&!$+l,MQ9!,XM7yO2Q92!#3B%<Q2xQ8CQ8AQ93!#Mv7K!#Mv9K!#Mv$9!{R%!#Mv3L!#Mv9L!#Mv3!ud$!#My&I!#MyJEf{!$hb<8o!#?&7K!u1&N!#?&3!s@,!#?&:K!#?&<N!#?&9O!#?&'N!#6/,!sX-!#?&3J!tF5J!#Mi9!#O}$S95!#?71PO2S96!#?7$97!uz,EQ95!#?71!$1Q+!#?7+!#wi%!#?70!vi'!#?7&G!uT%9!+V6,oQ8<!#?,5J!#?,3!tn$8!#?,;FO2Q96!#?,4T!#?,3!#o>1!#?,0!t4$9!s8/FO!#?,0E!#?,PT!#?,78;!#?,9PO2O2S9:!#?&%U!#?&/97!v^$!sr,!#?&&98!#?&899!u`/2;Q9:!#?&9|!#?&PV!#?&2FO!#?&,F!#5M+!$l;$!#?#SK!#?#2!#I4$S9;O!#?&5K!#?&,9<!#?&/9<!#?&?RO2S9=!y}/!s8$>!~4&M!#?&N!uy$!#?&&I!#?&=!yz$?p!#JA%!#?&4P!#?&4I!#?&-NQ9?!#?&;E!#?&\!#5H-!#Il&O!#5H3!s@,!#5H:L!#5H<O!#5H9P!#5H'!+u?-!sX-!#5H3K!tF5K!#5H39;!#5;1QO2S9@!#5;%AO!#5;-;!#5;1KO!#5;4Gp+01H!#5;1!#ox&!#5;&H!uG%!vD%L!#ML38I!#5E5K!#5E3!tx$B!#5E;GO2Q9@!#5E4U!#5E3!+u}+!#5E5!t4$C!s8/GO!#5E0F!#5EPU!#5E8H!#5E9!tN$DO2S9E!#5H%V!#5H0Ap!#^U%!#5H2B!#5H9!$H;-Q2;Q9E!#5H8!#4P'!#yF$!#5RMW!#5R2GO!#5R,G!t$,FO2S9F!#5UVL!#5U2L!#MV;L!#5R-!$B<09!$B<@!{j$!$B</!s8$I!#@z+!#5RL!uy$!#5R&J!#5R=!x_$!#3+$!#5R7Q!#5R4J!#5R-OQ9J!#5R;F!#5RV!t&$!#MT\}!#MT0U!~50L!#MT,!uk$@!#MWMG!#MW4M!#I}-C!#I}$!$BN%O!v\%!#MZ2U!tI+!s'$I!tS%!#M]'!|h$!#M]~!#M]4!u~%p!#Da+!#M`%!s=+!u`%p!#Mm&F!#Mc5!,i:$!#Mc-W!#Mc+N!#Mc6p!$2J$P!{C,!vg,D!vg%L!#Mf8D!#MfO}p!$,c+!$,S0QQ9!$B~7}O2Q9!$B~/8_Q8]Q9!$B~8O!#Ml9!-I:%9!$B~9P!#Ml9P!#Ml7D!#Ml&M!#MlJ!yo%!#Mo:!#??,N!t~&Q!#??3!s@,!#??:O!#??<R!#??9S!#??'!$<H-!sX-!#??3N!tF5N!#Ma9!-D;%9!$Bc2!wO$!$Bc%9!$Bc/9!$Bc2!-@J2p!|0'K!#?L1!#pW&!yj'K!uT%9!$Bo/8X!#?B5N!#?B3!tn$Q!#?B;JO2Q9!$Br5X!#?B3!-@X3!#?0-!t4$R!s8/!-@Y-p!#FT$O!#?BM!-@P88W!#?B9TO2O2S9!$Bx&!-@E09!z%$!-@H59!$Bx99!$Bx29!$Bx9!#>0$!#?5LZ!#?52!-?|'!s3$!#5K+I!u5$!#?2SO!#?22!#II$S9TO!#?55O!#?5-U!#?50U!#?5?VO2S9V!y}/!s8$W!~N,!#?5L!->e'p!#;;$!#?5;!yz$!{v$O!#?57T!#?54M!#?5-RQ9X!#?5;I!#?5[!#3B,P!#4b<S!#4b9T!#4b'!+lE-!sX-!#4b3O!tF5O!#L{4T!#4U1UO2S9Y!#4U%!+N\&!#4U$T!#4U1OO!#4U4Kp+01L!#4U1!#oG&!#4U&L!uG%!xr%P!#L{4d!#4_5O!#4_3!tx$[!#4_;KO2Q9Y!#4_4Y!#4_3!+m'+!#4_5!t4$\!s8/!{U$!#4_,J!#4_PY!#4_8c!#4_9!tN$]O2S9^!#4b%Z!#4b0!wQ$TO!#4b4[!#4b9\O!#4b1^!#L{A!#xy$!#4lM[!#4l2!{S$!zn'K!t$,JO2S9_!#4oVP!#4o2P!#L{;P!#4l-`!#4l0`!#4l?!{T$p!s51!zr$R!#4fN!us$!#4f&N!#4f=!xY$ap!#HP%!#4f4U!#4f4N!#4f-SQ9a!#4f;J!#4fT!t$$!#Ls[p+01B!#Lv0Y!~00P!#Lv,Np!$F{$!#LvKK!#Lv4Q!#I5-!-II$9b!#61%!v]%!#Lv2Y!tI+!s'$M!tS%!#Lv'!|c$!#Lv~!#Lv4!u~%p!#Cv+!#Lv,!s=$!vu$Qp!#M$&J!#Lv5!%s>$!#Lv-[!#Lv+R!#Lv:E!vg,R!vg/H!vg%c!#Lv8H!#LvNp!#v#&!'|}&!$,%/UQ9b!#Ly5p!$3[%9!'fH&!#L|$zQ8xQ9c!#L|7S!#L|9!-41%9d!{E$!#L|3T!#L|9T!#L|7H!#L|&Q!#L|J!yu%!$Bh:!#K}0!#>\:V!#>\9W!#>\'!-0y-!sX-!#>\3!#F8&!tF1!#L@7!-={%9e!#>i1XO2S9!'[k%9!'[k/9e!#>i1!-1:2p!{R'O!#>i1!-1C-p!#Wh&WQ9!'[}/8s!#>_5R!#>_3!tn$h!#>_;NO2Q9f!#>_4\!#>_3!-1\;!t4+i!s8/!-1b-p!#E3$O!#>_M!-1h88r!#>_9XO2O2S9j!#>\%!-1b09!s:$WO!#>\4h!#>\9iO!#>\1j!#L@9_!#>RP^!#>R2!zO$!yy'N!#4m+!-H0%!#>ORS!#>O2!-1y$S9!,mq3!sC%!#>R,!,mt09l!#>R?ZO!#>R/!s5$Pp!#`s$!#>RL!us$!#>R&Q!#>R=!yt$mp!#Im%!#>R4X!#>R4Q!#>R-VQ9m!#>R;M!#>RY!#3:,W!#4?9X!#4?'WO!#4?0W!#4?9S!t'5S!#Ku4k!#421YO2S9n!#42%!&LI&!#42$k!#421SO!#424Op+01P!#421!#Z;&!#42&!xM$!$mi&T!#Ku390!#4<5S!#4<3!tx$p!#4<;OO2Q9n!#4<4]!#4<3!+e$'!#4<6!t4$q!s8/OO!#4<0N!#4<P]!#4<8~!#4<9YO2O2S9r!#4<%^!#4<0op!#[x%!#4<2p!#4<9!'07-Q2;Q9r!#KrA!#wG$!#4FM_!#4F2OO!#4F,O!t$,NO2S9s!#4IVT!#4I2T!#Kr;T!#4F-t!#4F0t!#4F?[O!#4F/!s5$!zo$V!#4FN!us$!#4F&R!#4F=!y~$up!#GL%!#4F4Y!#4F4R!#4F-WQ9u!#4F;N!#4FR!s~$!#Kp_F!#Kp0]!~'0T!#Kp,Rp!$E6$!#KpKO!#Kp4U!#H/-!-<e$9v!#6+%!v[%!#Kp2]!tI+!s'$Q!tS%!#Kp'!|a$!#Kp~!#Kp4!u~%p!#CN+!#Kp,!s=$Xp!#sp&!#;8$!#Kp5!-\n%!#Kp,_!#Kp+V!#Kp:I!vg,V!vg/L!vg%w!#Kp8L!#KpRFp!$']+!$'M0YQ9v!#Kp9FO2Q9!%{;&<Q2xQ9DQ9BQ9w!#Kp7W!#Kp9!-%6%9x!{E$!#Kp3X!#Kp9X!#Kp7L!#Kp&U!#KpJ!yu%!#KpEY!#><9[!#><'!+2G-!s6$!#><9!#K}&!#LZ0!#KU7!-2R%9y!#>I1\O2S9z!#>I%!%KE&!#>I$y!#>I1!,}|2p!{7'S!#>I1!,~,-p!#VG&[Q9x!#>?/>!#>?5V!#>?3!tn$|!#>?;RO2Q9z!#>?4`!#>?3!,~F;!t4+}!s8/!,~L-p!#DN$O!#>?M!,~R89=!#>?9\O2O2S9~!#>?%!,~L09{p!#::&!#>?1|!#>?9!&-\-Q2;Q9~!#KU9s!#>5Pb!#>52RO!#>5,R!#4R+!-<_%!#>2RW!#>22!,~c$S:!'iE3!sC%!#>5+:!'iH0:1!#>5?^O!#>5/!s5$Pp!#_R$!#>5L!us$!#>5&U!#>5=\O2S:!#IM'!#>54\!#>54U!#>5-ZQ:2!#>5;Q!#>5W!wz'\!#3z'[!s@2[!#3z9!#K`&!#L=0!#3z1:0!#3m1]O2S:3!#3m$:4O!#3m,:0!#3m1WO!#3m4!u`$T!#3m1!#l,&!#3m&!vj%Q!#K@'!#K82!$>+6W!#3w3!tx$5!#3w;SO2Q:3!#3w4a!#3w3bO!#3w=!t4$6!s8/SO!#3w0R!#3wPa!#3w8!$>+:]O2O2S:7!#3w%b!#3w/:4p!#Zp%!#3w1:5!#3w8:6O!#3w0:7!#K8A!#u\$!#4%Mc!#4%2SO!#4%,S!t$,RO2S:8!#4+VX!#4+2X!#K8;X!#4%-9!#4%09!#4%?_O!#4%/!s5$!zo$Z!#4%N!us$!#4%&V!#4%=!y~$:p!#Fl%!#4%4]!#4%4V!#4%-[Q::!#4%;R!#4%P!s|$!#K6_J!#K60a!~%0X!#K6,Vp!$Bn$!#K6KS!#K64Y!#GM-!-12$:;!#6&%!vY%!#K62a!tI+!s'$U!tS%!#K6'!|_$!#K6~!#K64!u~%p!#C/+!#K6,!s=$\p!#r0&X!sL$!#K65P!x&$!#K6-c!#K6+Z!#K6:M!vg,Z!vg/P!vg%<!#K68P!#K6RJp!$%p+!$%`0]Q:;!#K69JO2Q:!&s{/9]Q9[Q:<!#K67[!#K69!,vO%:!&t%5p!#:$$!#K67\!#K67P!#K6&Y!#K6J!yu%!%3j<!t<%^!#=w'!-,v-!s@&!#=w7!#KC&!#=w,Z!#Js9!-#&%:>!#>+1`O2S:!%ou%:!%ou/:>!#>+1!,rz2p!zt'W!#>+1!#kU&!xS'Wp+01_Q:!&qh/9W!#=z5Z!#=z3!tn$A!#=z;VO2Q:!%p$5d!#=z3!,sM;!t4+B!s8/!,sS-p!#Cl$O!#=zM!,sY89V!#=z9`O2O2S:C!#=z%!,s\0:@p!#9u&!#=z1!%p'9:!%p'2:C!#=z8!#<k$!#=pLf!#=p2!,sm'!s3$!#47+!-17%!#=mR[!#=m2[!#=m;!,sv-:!%J_/Q:D!#=m?bO!#=m/!s5$Pp!#^R$!#=mL!,sy'p!#9v$!#=m;!yq$!uT%!#=m7`!#=m4Y!#=m-^Q:E!#=m;!,t6Qg01Ei!#Oi+FO2!#|x$2w!#3J&KQ1]O3S:F!#5G%B!#C<+FO2S:G!/Yw$FJS:HQ2KQ2|Q:!$Y#&Q2J!s3,!#5m&g01Fg!s='!#E1&KO2S:I!xA']Q2J!t5&T!t5&J!sJ&!sZ&:!$rm$!yP'g01GNQ!sK&Q2@!u,&!{?'2K!sw,U!sw&!$e4$S:!/=z%:M!sW$!sw-H5Q!sK&Q:F!v+'|!{@,!sl$N!$$G+!s_,[Q!s>'!s_,!tM'W!s_&!$NB%:O!s_'!vW$!$NX&!sW-X!w\-1Bf5g01IAS:Pg01I[g01JA!v_'O2Q:I!+Se%2?!{c%!s>&!}|&BQ1Lg01PFS:Qg01Q2S:Rg01Q^S:SQ1Bg01SoS:T!sO$eO2S:UQ!s?'RGS:V!sJ&0!s-&!/_O%2S:WQ!s\&cO2S:XO3!s6'!#6l$O2S:!+m$$:RQ:Yg01TXS:Z!t'%Q:Y!sT'aO2S:[O3g01UDS:\!zb%Q1LQ:Q!sa$[Q!s\'g01V!tV&VY!zg%O2Q:[O3!s|'!u2&!t&'dO2Q:X!|g&!t%%Q1UQ:QO!'C,%1!s2$g01WBS:]!s`$!s+,g01X>S:^Q1Bf3O2S:_f3g01W`S:`Q1BO1O4f2Q!s2,1!s2,g01X\S:a!s5$g01Y:S:bg01Y^S:c!s;'ZIS:dg01ZhS:eQ:eg01[HS:fg01[hS:gQ!sQ&Q:dQ!sG$Q!sB$\LS:h!sB:]0S:i!u1%][S:j!u|$]O2S:kg01^>S:lg01^eS:!#84$7O2S:n!t~$_HS:oO7Q!t&9Q!s}$Q:ng01_hQ!t$%!|[%pO4Q:oO7O7g01B?S:qQ:eO1Q:b!so9b!u2:`O!sV9!t^@pg01a3S:rQ:k!tV'6Q!tQ+!sb>g01b=S:s!sm$!v+%5!{B+t!uX'FO2O3Q:rQ!sO$g01aZ!tF%!sZ'6O2S:uO3S:vQ:nO3!tS'8Q!u~Cg!ueV!x?%F!tv+wQ:lQ:t!tC&!scBt!sS$!si%IO2S:x!s^&S:yO7!t~,!tgWp!t&$v!tWIv!sS$!tL'O7O8O8O8g01b`!s],fO2S:zg01cBf0f2Q:Pg01d4S:{g01dTS:|O2Q1gQ!s6$e4f0f2O2Q:|O3dg01e`!{a%f1O3O4S:}i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#@I$8i294__x3!s4$9Q!#6f+!#:g%!tW$2@f2!#7H'Fg01f!2{#%!#<?'f3!#84$1tQ:HQ2Kf2O2f4!#;z+!sv'!2yc%3O2Q1Ef3!#AB%!#Cn&K!sc&3O2S:!%ee%:!&aq%2!#KZ97!s+$8!s+$9f0f!#S%$f3f1f8!#?6$6i2:7__arith!v/$:i2;2H0!s2$;i2<2r!s2%<i2=1q!s1$=i2>2H3!s2$>i2?2H2!s2$?i2@2H1!s2$@!sg'A1H!s1$A!u>,!#P_$!#_+%E!s5,!uB&S;0eQ;0g02BV!#Jp%R!#C9+RO2S;!&RZ'^!#Qc+1fp!#~/&!#QR'3S;!ui$IO5!#Ke+RQ;1Q1tQ;1Q2;g02D2Q;2O1O1!2y4$2EI!x$'!tB$!-0%%;3!#Je$!s9&!tU$4Q2;Q1!1E3:f!/s\3;5O1S;6O2S;7O3S;8!t7&!t&%;4Q1FQ2XO1S;9O2S;:O3g01KI!z4'g!|?%1Bf0!zP$0!s9-Q1Bg02F4!s9%f1f0O3O1i2B1y!sR$B!sX&;3Q;3Q:P!tE%O2Q;7Q;:g01LP!{F-!s%+t!t<0!s19t!sS&!s{$g02FR!t^+G5Q2rO4O2i2C1m!sW$C!#J<$Q;4Q;4!tW'4O2Q;6Q;9g02GYQ10!tQ,2;!w'$!tI90!sg&2;f0O!#K8&0Q;5Q;9!t&'9O2O<OBO<!sw$!#>R$!#>N&Q!#>2$1O2S;;Q!#=\%!#9CBlZS;!ss$:u!#6c&T!#93/Q!sE3!yC$=O3S;>!s9&!td$!#99&Q:zQ:}!#4^$!#4R$!#4I$!#4A$Q!xi'Q1Pf0!t:$!zH%f0!#XL$!sr%!~N%f0p!$#\$!~&%O4Q;8g02!#Sz%!z~'_!ta&?Q;6!#Eg%!|''U!sI&`!sI&@f0O4i2D1z!t\$Df1!sj,!{}$Af0O6!#lX,Q;?Q;A!|W$N8p+01jp+01ip+01hp+01gp+0!}a%ep+01dp+01cp+01bp!#`6&`!t-$p+01^p!$+Z&\p!#`k&Zp!#^V/Wp+01VQ;@p!$&}/!#q7$!xa7!xW/!#=Gm!#=7$u!#<W&;B!sVBu!#;a1!#=+B!swJ!#>v'5!02x6!s%$!04}4!#4K$CO2!#=?,!zSF!#:T/0!#:T$0!#:T0!sD'!#89$f1Q!t4$2!#:A-!zq%!x5$QO!#9?$:p!$?q&!$W-$f!~n-!#JM%Z!#Iv0bO2!s7'V!s+$WQ:YO3Q:[!#J0'S;D!sc&;D!#J:6!#J/-!#IV&f2Q:_!#Ig0!ySD!wk@sQ!~w0!0-<3!07R0S;E!#3_$l!#E[&SO2S;F!#3>'!#EO?g01m=!trVtQ:r!#4q%;FQ:x!#4V,!s^O!#G}$I!#5>,!u$/!{1E!#6C%tQ;=!#H;,!zWC!s+$8!s+$!#C7-EQ1tf0Q;EO2!#C;$!&eo&2Q1P!#BI&3!s:1!$|O+E!sM+R!#BK5!#BE3p!#5-&ap+01ef6fBO!ts%:p-!{1+!#:$2!z6%^!tO$O2!z1P!#PO:l6!s?7f4O6Q!#J#0!wT?;>!wT,!#:w2s!z]%t!#L|/!weEi2E4__p!#HB$E!v2-Df!#3,%!#3K&EQ1Pf1!#;-$1P!s3&s!x3%!#3M0!wI-E!#k+$!#E@'W!#E@$!s2'!w`$f4O4!#3r+Kp!%1r/Hp!%?m&!%Xb$p!$_z&Cp+01BO[i2F2SF!sf$!s+%A!s2%i2G2RB!s2$Gi2H4_H1!uo%Hi2I2S!#p9$I!0;8$n201100001012!s/$0!#@f$Ai2J4_H15!s4$J!sTEK4_H1!t&%K!sTEL2S!w?%L!sREM4_H1!#Lm$M!sTEN4_H1!#Bb$N!sTEO4_H1!tX%O!sTEP4_H1!s4%P!sTEQ3_H9!s3$Q!sSER3_H!#38$R!sSES3_H!{+%S!sSET3_H!xn%T!sSEU3_H!xa%U!sSEV3_H!x`%V!sSEW3_H!x3%W!sSEX3_H!x2%X!sS'1!sS<Y3_H!x1%Y!t$EZ3_H!s3%Z!sSE[2_H!s2$[!sR?2!sR$\5CELL!uX%\i2]3MI!s3%]i2^3WM!s3%^i2_3MU!s3%_i2`3RP!u_%`i2a4RAF!s4%ai2b3SP!uM%bi2c4FR!|@&ci2d3LV!s3%di2e3V!s@&ei2f3FR!s3%fi2g3WM!s3%gi2h3MU!s3%hi2i2HW!s2$ii2j2HS!s2$ji2k3Σ!sK%ki2l2j!0Fu$li2m2m!u&%mi2n2m!ts%ni2o2m!sV%oi2p1!sn%pi2q4rest!s4$qi2r2d!so%ri2s4file!s4$si2t1r!s1$ti2u2Σ!s2$u!s+$Ci2v1s!s1$vi2w3vsh!s3$wi2x1f!s1$xi2y3s!#7g%yi2z4rsa!0=M$zi2{2t!tC%{i2|3us!s3%|i2}2lo!s2$}i2~3Σ!x\%~i303m!xi%30i314s0!u8%31i321c!s1$2i332f!te$33i341i!s1$4o").
Qed.

(** The world at the join after the case: from the world at the case, [vla_world_pre]'s facts at the callee's entry
    ([m3], [Σ1]), the callee's post ([m4], [Σ2]; its footprint the [sz] bytes at the VLA's data [A]) and the unpoison's
    ([m5], [Σ3]).  The call and the unpoison keep the harness's cells (above the VLA's sp, the fake frame, errno),
    the input (a client chunk) and the stack above the VLA; the unpoison gives the runtime's stack shadow back. *)
Lemma vla_world_postG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_preG's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr bsegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP ZPR HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 RAF4 FRS2 CR2 SP2 VS2 LV2
    GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  (* hcellsP's flag for the cell at sp1 + 8: true before (the input holds the operation's bytes) and after (one more
     operation done) *)
  assert (EF0 : (0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true)
    by (apply Bool.orb_true_iff; right; apply Z.ltb_lt; lia).
  rewrite EF0 in HC3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts vS ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; first [clear - CE1 EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; first [clear - CE EA EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF4, RAF5, RP5.
  destruct RAF4 as (AR4 & MI4 & ST4).
  destruct RAF5 as (AR5 & MI5 & WM5 & ST5).
  assert (ZA : zlen (pin ++ rest) = zlen pin + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pin) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INF2 : In (f, 2%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; exact INF).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 96)) [(A, A + sz)]).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  assert (OX : forall x, sp1 - 96 <= x \/ x < A -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [first [clear - EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | exact I]. }
  (* the harness's cells across the callee (hcells_afterA) and across the unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f file true rsav).
  { apply (hcells_afterA m3 m4 usp sp1 f file true rsav HC3); [| | | | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply OX; first [clear - CE EA EUS EUU EV EVu F3 HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_2; lia | apply OX; unfold shad, SHB in Hx; Z.div_mod_to_equations; lia].
    - intros x Hx. exact (L_ckeep _ s s' m3 m4 (wz V) _ D_defs.ERRNO_A 4 x FRM4 (ERRC _ s _) Hx
                            (OX (bv_unsigned x) ltac:(unfold D_defs.ERRNO_A, D_defs.TP_A in *; first [clear - CE EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]))). }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f file true rsav).
  { destruct HC4 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9w) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; clear - Hx EV RB1 HS S1 S5; lia
               | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; clear - Hx; lia]
               | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; clear - Hx; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | left; unfold USTACK_TOP; lia | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; lia] | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; lia] ]. }
  assert (OX2 : forall x, x < A \/ A + sz <= x -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [lia | exact I]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk bsegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; first [clear - EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; first [clear - CE1 EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | apply OX2; lia]. }
    pose proof (rw_cells_agree_nw bsegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw bsegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         first [clear - CE CE1 EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr bsegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw bsegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVu HS HSZ Hx LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as RB5.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells bsegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge bsegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge bsegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); first [clear - CE CE1 EA EUS EV EVu HS HSZ LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | lia]. }
  (* env: law_A_keep across the unpoison, at the pushed client and the VLA's sp; then the pop to sp1 - 96 *)
  assert (KEEP5 : forall a : word,
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             outside (fp_of addr (owned r')) (bv_unsigned a) -> m5 a = m4 a).
  { intros a H0 _ _. rewrite EVu in H0. exact (AG5 a H0). }
  destruct (LAWK Σ2 Σ2 _ s' m4 (owned r') (wz V) tp lo s' m4 m5 (owned r') (wz V) EN4 AR4 (Z.le_refl _) EN4 AR4 KEEP5
              WM5 MI5 ltac:(rewrite EVu; exact ST5)) as [ENV5 FRU5].
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof EN4 as (ENV4 & TP4 & OWN4 & ICL4 & IFR4 & LEN4).
  assert (ENV5' : env (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { apply (L_pop _ s' m5 (owned r') (wz (sp1 - 96)) (wz V) tp lo s m (owned r) ENV5 ENV); rewrite ?EUS, ?EVu;
      [lia | exact ST55]. }
  assert (EN5 : envA Σ3 (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { refine (conj ENV5' (conj TP4 (conj _ (conj _ (conj _ _))))).
    - rewrite LV3. exact OWN4.
    - rewrite LV3. exact ICL4.
    - rewrite FRS3. exact IFR4.
    - rewrite LV3. exact LEN4. }
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) [(A, A + sz)] ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 2%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; first [clear - C0 CE1 EA EUS EUU EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]) (fun x H => H)) E0).
    intros iv x Hin Hx _. destruct Hin as [<- | []]. cbn [fst snd] in Hx. split; [unfold USTACK_TOP; first [clear - EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] |].
    rewrite EUU. intros Hc.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); first [clear - EA EV H HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 2%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; first [clear - C0 CE1 EA EUS EUU EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m5 (wz usp) ERRNO_IV FR
                (L_trans c s s s' m m3 m5 (wz usp) ERRNO_IV FR3e (L_trans c s s' s' m3 m4 m5 (wz usp) ERRNO_IV FRG FRU)))
    as FR'.
  (* the handle after: its blocks are live chunks of Σ2, which the unpoison keeps *)
  assert (GZF5 : gzf s' m5 file r').
  { destruct r' as [g|]; [| exact GZF4].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s' s' m4 m5 file g GZF4
             (proj1 (API4 g eq_refl))).
    intros x Hx. split; [| apply WM5].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ2)) by (rewrite Forall_forall in OWN4; exact (OWN4 (p, n) Hpn)).
    apply AG5. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  (* the input left: the client's own chunk *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pin) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pin + zlen rest)); [exact CL | lia | lia | lia]).
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pin
                                            /\ dp + zlen pin + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pin <= bv_unsigned x < dp + zlen pin + zlen rest -> m5 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    assert (INL2 : In (p, n) (rt_live RT Σ2)) by (apply ICL4; rewrite P1; exact IN).
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [clear - DLEN DLO DPOS EA EUS EUU EV EVu HS HSZ Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0 ZA ZP ZPR ZR; lia | apply OX2; first [clear - DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]| lia]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | first [clear - EA EUS EUU EV EVu HS HSZ Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]. }
  pose proof (L_cfr _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) FRM4h CLs) as CL'.
  assert (DA' : bytes_at bsegs m5 (dp + zlen pin) (gz_bytes rest)
                /\ (0 < zlen rest -> acc bsegs m5 (dp + zlen pin) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ3)) by (rewrite LV3; apply ICL4; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ3 m m5 (dp + zlen pin) rest p n DATA KP AR5 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m5 (dp + zlen pin) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  (* the runtime's stack shadow back whole *)
  assert (AP : apois_R A vS = sp1 - 128) by (subst A; unfold apois_R; Z.div_mod_to_equations; lia).
  assert (VSH5 : rt_vsh RT Σ3 = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { destruct (vsh_head vsh (zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0) LVS) as (b & v & Ebv & NZ).
    rewrite <- VSH in Ebv.
    rewrite VS3, (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1, VS2, VS1, CE, Ebv.
    rewrite (aunpois_restore A vS (sp1 - 96) V b v); [rewrite <- Ebv; exact VSH | | lia | rewrite AP; lia | | lia
      | exact NZ].
    - subst A. Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  assert (HC5' : hcellsP m5 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav)
    by (rewrite EF1; exact HC5).
  refine (conj E0 (conj A0 (conj FR' (conj EN5 (conj GZF5 (conj MOK4 (conj API4 (conj HC5'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR5 (conj MI5 (conj _ (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj VSH5 (conj LVS (conj C0 SZ4))))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - exact (stk_merge bsegs m5 _ V _ ST5 ST55 ltac:(first [clear - AP CE CE1 DLO EA EUS EV EVu HS HSZ LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** [vla_world_postG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_post : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_pre's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr bsegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ ZPR HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) ZPR HW).
Qed.

(** [vla_world_postG] for a callee whose footprint is the [sz] bytes at the VLA's data and musl's errno
    ([ERRNO_IV]), and whose post gives errno's cell back: zlib 1.4's read side.  The harness's cells across the callee by HarnessKitEB's [hcells_afterEA] (errno's cell
    from the callee's post); the frame since the entry drops the buffer by [FDROP] and keeps errno. *)
Lemma vla_world_postGE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_preG's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post: its footprint the buffer and errno, errno's cell back *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
  (exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr bsegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP ZPR HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 HE4 RAF4 FRS2 CR2 SP2 VS2
    LV2 GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  (* hcellsP's flag for the cell at sp1 + 8: true before (the input holds the operation's bytes) and after (one more
     operation done) *)
  assert (EF0 : (0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true)
    by (apply Bool.orb_true_iff; right; apply Z.ltb_lt; lia).
  rewrite EF0 in HC3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts vS ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  (* errno lies in the image's statics: apart from the fake frame and the live chunks *)
  pose proof errno_below as EB0. pose proof errno_above as EA0.
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRGr & _).
  rewrite fs_size_2 in FRGr.
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; first [clear - CE1 EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; first [clear - CE EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF4, RAF5, RP5.
  destruct RAF4 as (AR4 & MI4 & ST4).
  destruct RAF5 as (AR5 & MI5 & WM5 & ST5).
  assert (ZA : zlen (pin ++ rest) = zlen pin + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pin) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INF2 : In (f, 2%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; exact INF).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* errno lies below the VLA's sp *)
  assert (EVe : D_defs.ERRNO_A + 4 <= V) by (unfold D_defs.ERRNO_A, D_defs.TP_A in *; first [clear - CE1 EA EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  (* an address is outside the callee's footprint when it is outside the buffer and outside errno's cell *)
  assert (OXE : forall x, x < A \/ A + sz <= x -> x < D_defs.ERRNO_A \/ D_defs.ERRNO_A + 4 <= x ->
                  outside ((A, A + sz) :: ERRNO_IV) x).
  { intros x Hb He. cbn [outside]. split; [lia | exact (errno_out x He)]. }
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 96)) ((A, A + sz) :: ERRNO_IV)).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  (* the harness's cells across the callee (hcells_afterEA: errno's cell from the callee's post) and across the
     unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f file true rsav).
  { apply (hcells_afterEA m3 m4 usp sp1 f file true rsav HC3); [| | | exact HE4 | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OXE; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply OXE; first [first [clear - EA EA0 EB EB0 EUS EUU EV EVe EVu F3 FRGr HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | unfold SEGTOP_A in *; lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_2; lia
        | apply OXE; [unfold shad, SHB in Hx; Z.div_mod_to_equations; lia
                     | right; unfold shad, SHB in Hx; unfold D_defs.ERRNO_A, D_defs.TP_A in *;
                       Z.div_mod_to_equations; lia]]. }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f file true rsav).
  { destruct HC4 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                    & (jw & H9w) & (je & H9) & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8)))))
              (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _)
              (conj (ex_intro _ je _) (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9w)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; clear - Hx EV RB1 HS S1 S5; lia
               | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; clear - Hx; lia]
               | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; clear - Hx; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | left; unfold USTACK_TOP; lia | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; lia] | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; lia] ]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk bsegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; first [clear - EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | apply OXE; first [clear - EA EA0 EB EB0 EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]. }
    pose proof (rw_cells_agree_nw bsegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw bsegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         first [clear - CE CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr bsegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw bsegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as RB5.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells bsegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge bsegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge bsegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); first [clear - CE CE1 EA EUS EV EVe EVu HS HSZ LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | lia]. }
  (* env: law_A_keep across the unpoison, at the pushed client and the VLA's sp; then the pop to sp1 - 96 *)
  assert (KEEP5 : forall a : word,
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             outside (fp_of addr (owned r')) (bv_unsigned a) -> m5 a = m4 a).
  { intros a H0 _ _. rewrite EVu in H0. exact (AG5 a H0). }
  destruct (LAWK Σ2 Σ2 _ s' m4 (owned r') (wz V) tp lo s' m4 m5 (owned r') (wz V) EN4 AR4 (Z.le_refl _) EN4 AR4 KEEP5
              WM5 MI5 ltac:(rewrite EVu; exact ST5)) as [ENV5 FRU5].
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof EN4 as (ENV4 & TP4 & OWN4 & ICL4 & IFR4 & LEN4).
  assert (ENV5' : env (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { apply (L_pop _ s' m5 (owned r') (wz (sp1 - 96)) (wz V) tp lo s m (owned r) ENV5 ENV); rewrite ?EUS, ?EVu;
      [lia | exact ST55]. }
  assert (EN5 : envA Σ3 (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { refine (conj ENV5' (conj TP4 (conj _ (conj _ (conj _ _))))).
    - rewrite LV3. exact OWN4.
    - rewrite LV3. exact ICL4.
    - rewrite FRS3. exact IFR4.
    - rewrite LV3. exact LEN4. }
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry: dropped by FDROP; errno stays), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) ((A, A + sz) :: ERRNO_IV) ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 2%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; first [clear - C0 CE1 EA EUU EV EVe EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]) (fun x H => H)) E0).
    intros iv x Hin Hx HO. destruct Hin as [<- | Hin].
    - cbn [fst snd] in Hx. split; [unfold USTACK_TOP; first [clear - EA EV HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] |].
      rewrite EUU. intros Hc.
      destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); first [clear - EA EV H HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia].
    - (* an address of errno's cell is not outside ERRNO_IV *)
      exfalso. unfold ERRNO_IV in Hin, HO. destruct Hin as [<- | []].
      cbn [fst snd] in Hx. cbn [outside] in HO. destruct HO as [HO _]. lia. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 2%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; first [clear - C0 CE1 EA EUU EV EVe EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m5 (wz usp) ERRNO_IV FR
                (L_trans c s s s' m m3 m5 (wz usp) ERRNO_IV FR3e (L_trans c s s' s' m3 m4 m5 (wz usp) ERRNO_IV FRG FRU)))
    as FR'.
  (* the handle after: its blocks are live chunks of Σ2, which the unpoison keeps *)
  assert (GZF5 : gzf s' m5 file r').
  { destruct r' as [g|]; [| exact GZF4].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s' s' m4 m5 file g GZF4
             (proj1 (API4 g eq_refl))).
    intros x Hx. split; [| apply WM5].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ2)) by (rewrite Forall_forall in OWN4; exact (OWN4 (p, n) Hpn)).
    apply AG5. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  (* the input left: the client's own chunk *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pin) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pin + zlen rest)); [exact CL | lia | lia | lia]).
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pin
                                            /\ dp + zlen pin + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pin <= bv_unsigned x < dp + zlen pin + zlen rest -> m5 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    assert (INL2 : In (p, n) (rt_live RT Σ2)) by (apply ICL4; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR INL) as (_ & _ & LR).
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [clear - DLEN DLO DPOS EA EUS EUU EV EVu HS HSZ Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0 ZA ZP ZPR ZR; lia | apply OXE; first [first [clear - DLO EA EA0 EB EB0 EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW LR Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | unfold SEGTOP_A in *; lia] | lia]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | first [clear - EA EUS EUU EV EVu HS HSZ Hx LO0 LOW LR Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]. }
  pose proof (L_cfr _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) FRM4h CLs) as CL'.
  assert (DA' : bytes_at bsegs m5 (dp + zlen pin) (gz_bytes rest)
                /\ (0 < zlen rest -> acc bsegs m5 (dp + zlen pin) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ3)) by (rewrite LV3; apply ICL4; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ3 m m5 (dp + zlen pin) rest p n DATA KP AR5 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m5 (dp + zlen pin) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  (* the runtime's stack shadow back whole *)
  assert (AP : apois_R A vS = sp1 - 128) by (subst A; unfold apois_R; Z.div_mod_to_equations; lia).
  assert (VSH5 : rt_vsh RT Σ3 = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { destruct (vsh_head vsh (zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0) LVS) as (b & v & Ebv & NZ).
    rewrite <- VSH in Ebv.
    rewrite VS3, (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1, VS2, VS1, CE, Ebv.
    rewrite (aunpois_restore A vS (sp1 - 96) V b v); [rewrite <- Ebv; exact VSH | | lia | rewrite AP; lia | | lia
      | exact NZ].
    - subst A. Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  assert (HC5' : hcellsP m5 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav)
    by (rewrite EF1; exact HC5).
  refine (conj E0 (conj A0 (conj FR' (conj EN5 (conj GZF5 (conj MOK4 (conj API4 (conj HC5'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR5 (conj MI5 (conj _ (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj VSH5 (conj LVS (conj C0 SZ4))))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - exact (stk_merge bsegs m5 _ V _ ST5 ST55 ltac:(first [clear - AP CE CE1 DLO EA EUS EV EVe EVu HS HSZ LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** [vla_world_postGE] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_postE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_pre's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post: its footprint the buffer and errno, errno's cell back *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
  (exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr bsegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ ZPR HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postGE i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) ZPR HW).
Qed.

End VlaW.
