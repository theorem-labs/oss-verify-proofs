(* ZIB_P, IbA_Cl8p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: the tables'
   returns (           +0x5a8 after inflate_table(LENS), +0x8c0 after inflate_table(DISTS)): a refusal is "invalid
   literal/lengths set" (+0x5ac) / "invalid distances set" (+0x8c4) through the message tail +0xdc0 (s8 = 24 again);
   LENS accepted: distcode = next, distbits = 6, inflate_table(DISTS, lens + nlen, ndist, &next, &distbits, work) at
   +0x8bc (s0 = &next and s8 = work from the LENS call); DISTS accepted: mode = LEN, s8 = 24, into LEN's arm at +0x8ec
   (no dispatch: s0 = &next and s9 = in()'s descriptor stay). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Cl7p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl8p () := KReplay.lz_vm "#$'{I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!wCD1!wC>Z!vv/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI9or!yT@Z!xb4!s^%3and00C56Stdlib6ZArith6BinInt1Z2lt!s{@1!s`<3pow!sC<6modulo!tE>e!t#=add!vk_6MemRel4cellC:!snZ4D17b2DP5DPImg5psegsK!|b;3nat!yV4!sE21!tY\8ZlibSpec6zmodel<InflateState3BAD!z[A;bv_unsignedC!y88notK!#35B2!~<>N00!tQA5bv_eqK!~`;1!te86eq_ind!#3>9x00I!#3>Z6CatSim6msteps!#4/gmkst!z&a3D6P6Segs6p7s6p_rom!tf\7CatExec6wbytes!#88:?!s<26BvBase=Z_to_le_!sc$!#9?;4bool00!}`_9!#5M$Tac6reg_in!zE<4lis!|q?!sF%1K!t{A2!z#88!z#%_r!sd,5Lists7ListDef6Forall02I!#4D^!ub%8sidecond!vXa!st+c_denot!wLi3mkEC!#4t;app!x[jNoVals!ssi2F!zAj3F0'K!xOo1K!#B@?5Instr;branch_!sX&!#?&h4expr!sta!uD43!stf6region!u^r2!u^p5I4!#?~%9micromega:ZM!s1';!#@;$!t4$!#FS3!#4>20K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eK!#<U4!u@-uni!t\?4ki!{R%!t|D4K!t|L!su77EnvRing5PE!{D%!stC3Op2!#8a>!uO$1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!#9}A1!sxA=!sx0C!y;<4f!#AU:5False!#9X`!#KY-ed!#H{;>pow_pos_nonneg!t]8!#MZ$!#KJ<:pow!sf&!ud69SatDivModCZ_mod!sP&!s,&!|p@3!sD@2!zrF8!sJF6!zkE3!sIE2!{6I3!#M0e<cell_read_at!#NE<mul!#OF<of_n!sc>9mod_small!x@6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#D@8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#7N;3na!#9'H5!z#I5!zqE7!#MOd3rdn!#Q2C1!#L/Rbytes_le_to_Z!#ILB1!#HVe9scs!#HWn=!tj%_o!{~$!#S?73and!u2a!t=,7pins_ok!#>C<prod00I!#C=n0K!t<A!#?9F3!#;$jvv!vhi8vb_go!#LKk8f!sup7rg!su$I!#IAl!#Q|f7flat_ok!#Q1<snd!t6f6sok!t5@fst!#3qJ>Riscv!sE+8store_ok!woi>symex_!s{'!#B42Peano2l!#B254Znat5Nat2Z6inj_le!#9LA7!#<n%!#>$<to!#>$?3sub!{Sj!z\&!{Sj;!vb&oundC;!sxZ4D17b4J6BP8IbA_Cl8p3FXG6clD8_C!twi4RVal!#Qze9sym_state01!~@gsentry00K!srm!tfg!u]-!#4'f3run!z/j!uZ$!ti%!#3j;6length!#64fregs!#3xa!we+_reg!#9[jchanged!stjsr_pins!u\f5sr_i!#9>ginv!w?i4s_pc!snf9mem!#EVd!vF+_log!#qd9x!#qd98eq_tra!woh6sr_ge!#p^a!#7[-7p5cl_LR!sxf7IbCtx6p8pcb_disp".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x82c .. + 0x8a4,
   + 0x114): the state is s3 (x19) and strm s11 (x27); s8 stays state->lens (no `x24 = 24` part after a
   message or at LEN's entry); &distbits comes from 24(sp) (1.3.1: 8(sp)); work is s9 (x25) *)
Definition clD8_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT8_C : cfg := CFG [] [] [] [AddrP.f_inflate_table] [].
Definition clLEN_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x8a4))] [].

(** inflate_table(LENS) refused (1 or -1): "invalid literal/lengths set", mode = BAD, a0 = mode, to the dispatch *)
Lemma cl_tab_lret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_6))   (* 1.4 number *)
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Cl8p ()) [] "#&0Sp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1S1=pB1000g002]Q!t=$3IS1>!t4$!t+&?O1S1@Q1:O2S1Ag003nS1BQ!s%'g004LS1CQ!t7$4fS1Df4g005mS1EQ1@g006PS1F!sy/Gg006nS1Hg007JS1IQ1@Q1GO2dO3O2g007mS1Jf3O1O3Q!t%$Q1Df5Q!sw$Q1FQ1>!s%$!uo$K!sz%LQ1HQ!sp&L!sp&Q!sk56!sk42!s+$!th&MO1S1N!s2%O!sx-O!sx=7!sx-2Q1?!sc%P!sc-P!sc$S1Q!sf-g0097S1R!sn$Bf4!se$!t$,B!vb$9QS1S!s=&!v6$9oS1Tg00:JS1Ug00:fS1Vf8O2Q1Uf8g00;DS1WQ1G!uV-!s%+!uY&XO1S1Y!s2%ZO1S1[O2S1\O2O2!tI%g00;aS1]f9!sl$!yj$^O2Q1VO3Q1TQ1UQ1Vf9!tC%9Q!sa/Q1]f:Q!sT6:!sT%:!sT4;!t2$!z{$_!s\+Rg00<AS1`g00<]S1af<!v}'!s%%XO1!s$%S1bO2Q1af=Q1_!t$%`!s5&!tS$!s`4!xO$c!sa%dO1S1eO2!s^%R!sa,bO2f?!sr+?!sh12Q!v\%!tO'f!tO+!sq&g00=:g00>BS1gfBQ1af!y4+d!sZ%h!sL$?OS1iQ!s%7g00?nS1j!sT%kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qg00@MS1rO5!zP$T!u,&@!t_$g00AgS1sQ19f0O2S1t!wP$Q1t!sJ&b!u'+BQS1u!w`$=fEf1O1g00BjS1vQ!#32$wO3O1!#36$i201xpB1120!tB0B!wL$Q!t31B!us$cO1S1x!w3'!t6'Ff1O1Q!t%/!s|%g00CLS1yQ10f0O1Q10!sO%T!s^$0f2O1f1f0!|<'Q1sf3f!t$$sf3f1O2O3S1z!sx%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S1{Q1z!sB&4O1!t$$3!#6#'Cjf2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S1|Q!uR5{!uq$1!s+$2!s+$3S1}f0Q19Q1E!s+$!zF+>!s/42!#4~02Q1KO1S1~!zi,!s$5S20Q1HO3S21Q1JQ20O1S22g00DNS23Q1BQ20!}c,sQ19Q2!v`%!s1$2O2O3dO4i241HpB2124S24!#5p&!u$$!t/$Q1I!s2%O2dO3Q22O3S25g00DhS26Q1:Q21!#95$EDS27Q1A!s%$Tg00E^S28Q1gg00FgS29p,2fxfGf1fHg00GnS2:O5Q!s>'0Q1J!vC1>!v@7!s;+!v;B;O1S2<g00I?S2=Q2=fH!t/$afD!~K%1g00JGS2>Q1q!#9H3!wT2!s5%7!t<=?O2S2@O3!t1&E!#5#$1Q2>Q1mQ1rO2S2AO3S2BQ2:O5!#6\%!#9|&0!#9|&P!x@&CO2S2D!ss$rO1O3S2EQ10Q1@O1S2FQ1Cg00KDS2Gg00KdS2Hf0g00M1S2IQ2FQ2Cg00MQS2JQ2FO1S2K!#9y%N1S2LO3S2M!tK,!|f$S2NQ1DfI!}4%!#3-&51q!{1$5O2S2OO2i262R'!{m$6O2i271b!s3$7Q1|Q!{T12;!uA&PQ2<Q!zN&;!zN3P!zN,<!zN&!zI'Q!zI1;!zI-;!zI&<O3S2RQ!zD&P!s+$!z?,Q!z:$!yu+HQ21fI!wD$S2S!z4,f1Q!y5%I!x&,!y5$Q2@O3S2T!s=&F!xA&S2UQ2AO3!x6-2E!w;$!vr'!vi%J!vi/!vd%S2VO2O2!v^'!vY'!#?,&B!#?,3BQ!#?$'!uP7!u<-Q2P!u=$TQ2U!z3'F!|M4!s++Z!{&7WO2S2X!uP0!uG&!zH$2WO1S2YO3S2ZQ!u@1f=!u#&C!u9,g00NQS2[!x\$!s;%!s1$!z5'IQ2CO2Q1Jf0!uV;!uS&KQ21fLQ!#331!ug&=fL!wg&H!w~/!s:&I!}>+!uN12Z!wx6M!wx5!u[/i283H1!s?%8i292rt!sA$9S2\!uM,H!uM$S2]!#4|&!#C?$2^!v0%oS2_g00OPS2`g00P^S2aQ1gfJg00QjS2bfIg00S4S2c!|@$IQ1BfH!s-&G!s-&FQ2JQ1BO1O3O3!s~$SQS2d!s0$T^S2eg00UgS2fO4S2gO3S2hg00W1S2iQ2Lg00X?S2jg00Y1S2k!tt/lQ2kQ1VO1O4S2mQ2IQ!tu$Z?g00[MS2ng00\YS2oQ!#A29!s%UqO1S2pO1S2!s0$rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39Q1h!#DO0N!{v+3:O3S3;Q2nQ!uf+!s\%<O1S3=O1S3>Q1eQ1bO3S3?O2S3@!vQ+]gQ!t+&qQ2k!|K%3AO4S3BQ2JQ2`O1O3S3CO3S3DQ2Jg00_5S3EO1g00_aS3FQ!s3&`AS3G!x]$g00`_S3H!s3'a=S3Ig00aaS3J!s;'bLS3Kg00bkS3LQ3Lg00cKS3Mg00ckS3NQ!sQ&Q3KQ!sG$Q!sB$dOS3O!#J^$e:S3P!}m-O2S3Qg00e]S3RQ!sA&VO2S3SO4g00fDS3TO7O6g00fd!t-,MO2S3Ug00gFf0f2Q23Q2Gg00h8S3!se$WQ1C!s9&Xf0f2O2Q3VO3dg00iD!t4%f1O3O4S3Xi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#9]&!#4#&V!|'$icS3Y!~>%f0i2=7__arith!sZ$=!#FW&Bg00j@S3ZQ2gQ2lO2Q!s1&!|%&2S3[O3O1eQ!}r&!sC$mO4eQ2_Q2`Q2hQ3@Q3Cg00kJQ1GQ1[!#Gy%VQ1G!#Ka%V!s<0\O2!#3~'000!sH'GO2S3\g00l2S3]g00lN!sv%!#Fo$!#F0$>2HapB012>Q3\Q3]!sc'!sz/12>g00m2S3^fI!#Mu%`Q1VfIO2S3_!sY'^O2S3`!s4']fK!s9$!tj2!si%_O2Q!s_,_!uL,!s\$_!s\7L!tG/LO2Q!t9/N!t97!#WN$2J!{r$Q!{z,mc!wm%nAS3aQ1Bf2O2f1Q!|6&O4S3bQ!|6,n_S3c!{^:oCS3d!sB7Q!|99Q!|4'ogS3e!s1$10JS3f!tz$2!|?+g!|7'bO2S3hO3S3ig010mS3jQ!sT&3O2S3kO4Q3TO7!t>@Q!t9$Q3k!s|'fO2O3Q3j!s?'!t=+eO2S3lO3S3m!t#&O7Q1vQ3LO1Q!u`V!tH33:O2O3S3n!tK$m!u3Ii!tx-!u9+h!so%o!tu+O8Q3UQ3X!~A%!~5%!~+%i2?4__x!#NJ$?i2@4__x!#=/$@!y:&!#UX'1!w9&pf0!z&&af0Q!#U?&1!v@&q!#V501!uN$S3rQ1af2!#Uc%!sB&2Q!#WM&1!u'$S3s!zf012?!s+$@f0fLfNf>O3!#3V$i2A7__sat27!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%30!s7$Di2E!s7&1!s7$E!u&+!#4C%39O2S3t!u6$!s<->O2S3u!u?0Q3u!u@'Q3t!wF%2O2!#4t/3@!#4t0!#:J'g011T!sM%!#BI$hO2Q1qQ2WQ2Wf7Q!#Cn$2WQ!#Ci%BQ2Wf0O3i2F1z!wo$F!}}3!}d'!}_'!yZB!yK$2WO2S3vQ3RQ3v!z:+!yK9!tV+Q2WO3f0!#83&]!tu$WQ1Gg012dS3wQ1_g013AS3x!#?v$3yO2S3zO2S3{O2g013aQ2WQ3{g014DS3|!#Y'&V!t`&}Q1U!sH%O2S3~O2Q1TQ!s<+!#`c$!t6$Q1_O2S40O2S41O2S42!t-$4oS43Q3}Q3~Q3}Q42g015X!s7$}Q23p-0Q3}O2O3g016>S44!{\'UQ1Bf0!w#$0!s4%!#4A$6cS45Q1Uf1f0O2O1i2G1y!sM$G!sS%S46!v9%!#NZ&WO2Q3{Q41g017AS47!t1'!s%/W!t=0!s19!xr%B!s~%g017gS48!tg+8JS49Q1W!tg&4O2i2H1m!sc$H!s+$3Q1GQ1G!tf&1GO2Q3zQ40Q!ta83w!taE!sJ$!ta+Q!t\'Q49Q3w!tW,!tR1_Q1_!tR'!wz$:Q3y!y@%8nS4;g019SS4<!tY-xQ3x!tQ:4!#Rb&3xf0O1!t;&0S4=Q1qQ1_Q4:O<S4>OBOBO<O6!|;Cg01:2S4?!#7vUSQ3j!|L/!sS@vg01:VS4@g01;=S4AQ!}B+1GO2S4BQ19O3S4C!#9d+!}F<!{y41FQ18O!{n$DO2O2!}['O4O3O6O8Q27Q3F!#cH$4EQ4E!#QJ&;Q4E!u{$;`Q1gfK!#OU$Q3ZQ2bfJQ!#MS-I!#M[4!#MS-Q!#VI$eQ2fO4S4FQ39O2!#5s$1Q1qO4g01<fQ4E!#bS,Bg01=Hf0O1Q3ZQ4FQ3AO2O3O2i2I2bs!xI$I!#6X2BO4eg01>E!#6Z$O2O6O6S4GO6g01>fS4H!#Dz+I!sJ$mQ3DO3O4S4IeQ4Ig01@3S4J!sB$!t#$KQ4FO3S4K!sX&3B!s/'@!sj,!#K3'O3O3S4Lf0O4Q!t;%KQ4FQ4LO4S4MeQ4Mg01AGS4N!#R++K!#]/&GQ1HO3O2S4OQ1JfJO1O3S4P!#]\/!sS+L!sS+QQ1JfI!sS%R!sS9O!sS+SQ1JfH!sS%T!sS22CO2S4UQ2^O3S4VQ3]O2S4WO2S4XO2fFQ4NQ4RQ4XfE!s1$TQ4WfD!s1$VQ3]f2Q1HO4!s$%!t%,!uC$!yL&K!yL0J!yT5!yL>Y!yL$!u0%Z!t,-Q!t,&4YQ2oQ3!{,$[!sO'\!sO-S!sO,3>!sG']!sG-U!sp-l!sG%!uz$!s$%S4^eQ4^eg01AbS4_Q4YfKQ2Ig01C0S4`!zq%CPS4aO2S4bg01D^S4!uf$4aQ1GQ39O4S4dQ2IQ4bQ!s@,LQ4[O4S4e!s@4OQ3>O4S4f!s@4PQ2lO4Q2JQ4bO1S4g!vR%O3S4hO3S4ieQ4iQ4N!#<3'fKO2S4jQ1UfKQ1\O2S4k!#<1$!sH+JO2S4lQ1UfJ!sH&mO2S4n!sK&3_Q1UfI!sA&oO2S4p!y:&qO2!xu$jQ4kp-0Q!#Jn4Q!#Ja$1O2S4r!#?t+!#JP7Q!#6qY4@Q!#I`'S4sg01E>!sX7f3O6S4tO7S4u!#I,+!#7vE!t''!#Gk<pB!#Gc$J4__p!#Gq$JS4v!v2&1!#x;&0O2S4w!v+%x!wD&1!#Fm5JS4yf0Q1UfL!w=&zfLfC!#F{&!w1:!w#\4t!u}BkQ4@Q!#:>$4BQ11!#ck$3!w:+{O7S4|!vr+4{!vHC!v@'}!v@+f1Q1Uf0!ue&~O2S5!uw$1!#Sr2!v@'51!v@$!#RM%S52!v@/O4!zV$nQ4q!s/$lQ4mQ4vQ!vu$4kfKfA!sQ'Q4}Q!sr-KO2!sD/!so&pQ3]Q4NQ3_Q4o!so,mfJf?!so:JO2!sD/O4!#5|'!}3/g01EbS53Q2bfL!#5|/K!#6+4!#5|<54Q38O2S55!#XE$55!$#6'!t:,Q53Q54Q3<O2S56!sO&6!sO>=O2S57!sO&7!sO'!#5q&S58eQ58eg01FlQ54Q2IQ4`Q4<Q1BO2S59Q4c!s4%Q38Q1\O!sH$!s=0<!s=9=!s=&JQ59O1S5:!#59%5;O2S5<eS5=Q5<Q1HQ3]eQ3]eg01H;Q2bfM!va0L!vi5!va<Q5:O2S5>eS5?Q5>Q4Ng01IJS5@Q1gfOQ2bfN!t'0M!t35!wf>AQ4cg01JXS5BQ2GQ3?Q2LO4S5CO4S5DQ1TQ!t8'!sR$Q!sM&;!sM&EO4S5F!sM;2nQ4[Q1_Q1xO3S5G!s[&HO4S5I!t&<?Q3VO4S5JO4S5K!sM;5G!sM&!sy$M!#8H$5NO2S5OO2S5P!#8R$!#\Z%afK!#U\$5QO2S5!#UZ&K!#R|$4DO2S5S!#4n\!#7^P!#Xc'lO3S5T!#4]&5U!#4MH!tu&!#7P&Q3qO2S5V!#4:4f0Q4zfL!#3<+S5W!uZ]|!uZJ!uT+hO3S5XQ3jQ!#JH'S5Y!uZP50Q1`Q3p!wh&Z!uZ852!uZ%S5[!#5&+!#39&!#J@$5A!#Xm$5\!xt&]!#Xp'5\!xr,O2S5^eg01KdS5_!s\$?O2eQ2Gp-0g01LoS5`!z>'CO3g01MLS5a!z\'g01NVS5b!sI-S5cO4Q!ss%5cO2n!$,U&20101eQ5DeQ4NQ5FQ5P!zn0M!#ZL%!zh&M!#[4$4DO2!ze~!ze0o!#?EI!zT:s!#;e6!#>|$NQ1\O2fNfE!#>yd!zUKn!zG0!zDWr!wD%!uJ9Q1VfN!uJ1!zE99O2S5d!xK0Q5d!xL,O2e!yE&3;!z:+Q!z5,EO3Q!z0,Q!z',EO3S5e!z',e!z'6F!z'%IQ5O!z'0L!#X>$5fO2S5g!z1&LQ1x!#5s'h!#5s~!#5s7!#Vo$!te$iO3S5j!#3J'k!zPY!#fL$!sw$lO2S5m!z];M!z]%M!#C>+S5n!#67~!#671!up%xO2S5oO3S5p!#6B1q!z|V!us%!sz$!{-%S5s!{1>M!uv'S5t!{4>4[O2S5u!vt&v!{7,u!yR,O2S5w!{:'5G!{:7H!{:;HO3S5x!{:,x!{:6I!{:%KQ5N!#Po%5RQ5S!#Di%`!#}D%2S5y!#yq&1O3S5z!t=%1JQ5Q!#[=%Q3VO3S5{O2Q!#L5osQ4{O7S5!#KP,!sP95UQ5Y!#4KD!y5$TQ4wQ!#KW$}!uk$VQ5Z!#4M0f0fLfAO2!x/%!vD$yQ5{Q!#k[`l!}]$h!#kPB5y!#`h&g01P3S5~!xN&QQ1qQ!#?o~!#?o/5TQ5iO3S60!#8Nb1aQ3q!#{<$!#8V8Q!#?f&Q3|g01QHS61Q1iQ1j!yv%!|'%!$$+&_O2S62Q44!#J|%61Q3xQ1`g01QbS63!s`,!sX&!#hf%!$&~'64!#gm,!xBbQQ3jQ5i!xBC6!#f+,Q!$I}-L!#B5$65!$J$0Q65Q3y!#NU$f=f1g01RDS66!s_,M!s_&7!$=i$f!uO$8O2S69Q1UQ68!sl$7!sl$S6:O2S6;!~8%!sG2!$#d$O2S6<Q43Q69Q6;!sJ4!#km,_O1S6=O2S6>O2Q45Q69O1Q!#ps<46Q68Q68!wM&!tr%?Q6:Q6>!#nd81aQ!#pGDa!sS&!#nd41a!#nd8S6@Q67Q67!tX'7O2Q3yQ6=Q4>!#m_$f0O4Q6!#nd&!y04b!#^-v5T!~u$g!#:C&6A!z1BgQ4@Q60!#mY+!#5rA!swI5X!sw+!~AH!$#1'!zO'0!zO&B!$PH$Uf1!yS$B!yw+!sQ&3q!$Q4$Uf2Q3pO!#~[9!{<&3O2S6CfO!$18$212=i2K3Hx!|[%KO2i2L2Hx!t`$L!y1%O8!#Z1&5^!s+$!#:\%Q!#:W-]O!|a$kS6Dg01SKS6EQ1b!$@b%!#:n%!#E$%!#<L+3?O4!#<q4J!#<q:JO3S6F!#<q'6F!#<q5K!#<q$M!#\|%1TQ5gQ5h!#<q+_!#?a$6G!u;6fO1Q1m!#<l&6H!#<lZ!#<MEkQ5q!#<MH!#<B%mQ5s!#<B3MfC!#<B-6GQ6H!#6~`5iQ3jQ5o!#6~CG!#6~&Q!#<='fQ1mQ!#Eu~!#Eu/5jQ!$=~+4O1S6IO2S6!y;$K!#<Pe5lQ6I!#<P=!#Ec%Q3|Q!#<K-m!#<K0!tc%L!#<K4Q!#<F564Q1mQ6I!#6N&!sb$M!#<Ah6J!xADL!#<A9M!#>a%N!#<A2N!uA$mO1S6O!#<I%<f1Q!#<D-N!sb&P!#:F%Q!#;M,PQ6OO2S6RO2S6!#GL%!sG3I!#<:&TQ43Q6QQ6S!sJ3!#:c,6IO1S6UO2S6V!#<:%Q!#<:H6?Q6RQ6V!#</_6@!u&$P!x-'PO2Q6OQ6UQ4;Q!$'2K=!xs&6MO<!#<4-TQ!#<4~!#<43j!#<41W!#<4GK!#<4L!swH5p!#<4d!z?$X!#<40X!yq+!sQ&5l!#<4+5r!#<4;6CfP!#<&+!s+$K!#AL%!#;u4w!{8$!#9`6vO1Q6DQ6EQ1x!#=f$!#;k;5G!#;k6L!#;k:LO3S6Y!#;k+Y!#;k5Me!$#v,O4g01Sh!sq+!#nb$!st$O2S6ZQ5CQ2IQ6ZQ5E!s/'H!s/'J!s/'LQ2JQ6Z!#lJ&O3O3S6[O4S6\eS6]Q6\g01U7S6^p,2fxQ1gg01VIS6_Q2{Q2IQ2GQ2!sk$2GO1O3S6`Q2IQ1;Q4aO1g01W`Q3AO1S6a!s>-Q6aQ2J!s4'!tK%S6bQ4hQ5;Q6[fO!#n9%N!#nQ4!z7%!ty'cQ2d!#nJ$Q20Q22fPQ2:g01XkQ2kQ2;O1S6!$$-$aQ2o!#7]$!s4,!#7n$!s9+39!sB-l!sP0m!s40n!s40o!s40p!s40q!s4/2!sB,3A!s=-r!sK0s!s40t!s40u!s40v!s40w!s40x!s40y!s4+4[!s=-{!sK0|!s40}!s40~!s4/30!s401!s402!uZ,>!s=-4!sK05!s406!s407O1Q2J!y0%3!s$aS6e!$-N$Z:S6fg01[FS6g!#sX&mQ3A!#wJ$6fQ6gQ!$YN%!$Y0$?!~8$2JQ6f!z^'hQ1iQ3=!t{%!#xS2!$x=1!s%~!s%g8!$e`4!s$~!s$$S6iO1S6j!#{s7!s=8=!s=81j!w3&6i!s}%k!sJ6!#C#%!sB8k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=82!sT92!sT:r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!y>932!s=93!s=94!s=95!s=96!s=97!s=%!$+E&!s$c!t-$BQ3?!s/';!s/&5G!sA35GQ2JQ5!#<H%S6l!sh,!#?<$5BO2S6mQ!$%t$!ss%3?O!#5y$mO1O3Q6l!sU&!s%&aQ1!s[$nQ4<O2S6oQ4aO2S6pQ4cQ!s4$!s/$nQ4<!uz$a!uz$9Q1hO4!#jl%A!t/&p!tf$9S6qQ4LQ23Q4`g01\RS6rQ3F!$EA$2S6s!sw$!s9+Q!sU$O4S6tO2Q1CQ6sg01]aS6uQ1gQ!#@R$3VQ6`Q6bg01^hS6vQ20!#?n$g01`:Q1BQ6cO2S6wQ6[O5Q!$FW&8Q6tO3dQ3!$R%$:Q22O2S6xf4f3!%'s%L!$sd-g01`ZS6yQ2bfP!$0=/!#@z5!#@r-!$0=06zg01aeQ6qO1S6{f0O3S6|Q1TQ2F!#F-%!$},$1boS6}g01d=S6~Q4hg01eKS70O2Q6{O2O2Q2LO3S71Q!$t<-R!%//%7!#Gm%i2M1rpB112M!u;%fTS73Q1gfQQ6zQ6qO4!$v61PQ22fQQ!%&C43ZQ!u4$g^!u4%74!%%E$1hfS75Q6zfQg01j3!sD&6!$v9'O2S77O2O2i2N1RpB012NO2!$wa/!vv%Q!vv0P!v~5!vv=78Q!vl&79!vl&!v82S!v8':!#K#,MQ1TQ!v-%RQ78!v-7QQ22fR!v-978Q!u|%Q75Q78fRQ!um2;O!$xY&N!$zI=RQ21fS!$zI;S!$z5%O!$zI5P!#L4%!$zIGT!$zI@S7<f0!wW0S!wW0R!s-&Q!wg,!wW>=!wW+>!wW9U!wW'?!wW9TQ7=!wW7SQ22fT!wW:=!wW/=fT!wW3@!#Q1&!uW%T!uW0S!u_5!uW>AQ6{f1O3S7B!uW31D!%9H$Q1DfV!u]'C!u]9UQ7A!u]7TQ22fU!u]11!u]'A!u]/AfU!u]3D!|n2!t%1VQ21fW!z-<W!yr&S!z-6T!z-OX!z-CEf0!wO&V!wO0U!s-&T!w_,!wO<Q6{f3O3S7F!wL66!wL'Y!wL'G!wL9XQ2bfW!tS0V!t[5!x|>H!x27WQ22fX!w/14!x2'H!x2/HfX!x23I!zg%!uH27!uH'Z!uH'J!uH9YQ2bfX!uH0W!uP5!uH>K!uH7XQ22fY!uH15!uH'K!uH/KfY!uH3L!zR>ZQ21f[!zR<[!z>&W!zR6X!zRO\f1O2S7M!zU?Nf0!w=39!w=$7MO3S7O!w79\Q2bf[!w70Z!s-&Y!s-&X!w7@P!w77[Q22f\!v618!w7'P!w7/Pf\!w71!ti,]Q2bf\!ti0[!tq5!ti>Q!ti7\Q22f]!ti19!ti'Q!ti/Qf]!ti/!xu>^Q21f_!xu<_!xa&[!xu6\!xuO`!#4I@f0!vX&_Q2bf^!vX0]!s-&\!vh,!#4K=!vU5_Q22f`!uY1<Q!$b0'_!t;0^!tC5!wm>R!w;/Rf`!w;1!tT0`Q22fa!sB$S7!%=i+=Q2<!w2&a!vv&]!w26^!w26S7T!#jk'!t:%!s~0!uW+`!uW0_!u_5!uW>UQ6d!uW+UfaQ6h!uW;aQ22fb!w,1>!uT,b!u@,!uT4_!uT6!y@%ef0O1Q7TQ24Q25Q2[!#JX$!s+$!tL0cf0fd!tK1@!tK,d!t7&`!tK6a!tK80127f1Q21f0O6!t:2bQ21fc!t;1?!t;,c!uL,!t;4`!|B72QQ2R!uR'<!uR5eQ21ff!yQ&V!s=+Bf0!t@&f!t+&b!t@6c!t@/S7W!uX4P!uX6dQ21fe!uX1A!~t,e!vY,!t>4b!uX6g01k<!#40:fQ21fg!t:1!#40,g!u>,!t:4d!#40Nh!#40>fBQ4N!|T'!w%-Q2PQ!vR+Q1!$oS,B!%FW$2YO3S7X!t>01DfD!#>t&g!tD5S7YO2f0Q4NQ7XQ7Yg01kV!s|+1QQ2FeS7ZO2S7[!}|,e!}|0d!s-&c!s-&b!}|>g01l4Q6eQ7ZO2!vM%Yf>Q7ZO1!#T9&YO2S7\O6!u7&7[!uN$!zQ'Y!tk$CQ1:f0!s?$!yS%Q7\Q1DfC!v#$f0O6i2O2A!#|I$Of:!#q&$i2P3Hms!s;$P!s+$4!s2/i2Q4__rc!s4$Q!s~$Pi2R4Hinv!s4$R!$6Q$n211100001012!#rD%!sF$4S7]i2S3Hfr!s6$S!sVCi2T2H!#Rs$T!sRC!y2&!sL&0!sL-!%\8$i2U1e!u1$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!v0%Yi2Z4Hsc!vS%Zi2[3Hs!v'%[!tK$8fDf0f@O7!t_%!%\z$!%NB&!%PC+!%N=$!s6%Q!%Kn'!%Kd%!sM&1S7^O3!%2T+2iQ2LQ2jQ!%J:%>!s%~!s%uZO1!s$~!s$<S7_O1S7`!%MW,7aQ3DQ!$-8CI!$$%T!$1m$7_O2Q3RQ3S!#~`&6!$-Y;!y1$Q7_!%kj$!%G'+!sE$!%Fx+Q!%95$7`O2Q!%Fc57aO4eQ4GO6Q!%$}3!ud$O3O4S7beQ7bQ!%$x$!%$k=7aQ!%$k07c!%$k27cO4S7deQ7dQ4NQ!%$?$!%#p$!%#I-4UQ7^O3S7e!$ga$7fO2S7g!%#?,7g!%#?'7f!%#?$!sS$!%#?3!$~>$!$}s$!$}X;k!|J/hO!$}e37ieQ7ieQ!$}`+Q4bQ!$}5+!$||'!$|k67hO4Q!$|c,7jO3S7keQ7kQ!$nS$!$mT$6]Q6\Q!$#5+!#e\%6`Q6bQ7j!#~>'!#}p8Q6qQ7cQ23Q!#fj6!w>%l!#fj&Q!#fe6Q!#f`$!t8&!#fS37l!#fS%!#fH<Q!#eF5Q6}Q6~Q7jQ!#e74mQ7!$,j-MQ!#cS$pB!#cN5!#b[+mQ!#bG1!#aB/!#_P,!#^]+mQ!#^I1!#]D+!#\Q+mQ!#\717DO2Q7Ef0Q!#XP+mQ!#X61!#VK-mQ!#V117LQ!#RQ'mQ!#R=17]!#:fH!#:`h!#:[$!#:S$!#:L$!#:E$!#:<$!#:4$!#:,@!%pm'102!t,$!s'$!#Q$=GQ21fH!#Cv6!%jS'2O!#P$+eQ2<f0O6!tT$4Q22!s3/!t3<EQ1Jg01m>O1fF!t:3!sA$nPO!%g9&F!#D}%B!#E95C!#E9'!%g30!#Cp'0Q!%~r%!%l2%!{N2!%kp$1QQ!%kc$!{I$!#Em/G!#Rw@ei2\2WM!s5$\i2]2WZ!s2$]i2^4Cbad!s4$^i2_2D!s[%_i2`2D!%+h$`i2a3HZ!%V6$ai2b2H!se%bi2c3HS!s?%ci2d2HS!s2$di2e4HFR!s@%ei2f3HF!#Ae$fi2g3H!%d=%g!x~%i2h2H9!s2$hi2i3H26!s3$ii2j2H!t_%j!s+$9i2k2ZP!s2$ki2l1!t>%li2m2!t/&!%DM$Ni2n1!ug%no").
Qed.

(** inflate_table(DISTS) refused (1 or -1): "invalid distances set", mode = BAD, a0 = mode, to the dispatch *)
Lemma cl_tab_dret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_8))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold cl_DR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(LENS) accepted: distcode = next, distbits = 6, then inflate_table(DISTS, lens + nlen, ndist, &next
    (s0), &distbits (FR + 24), work (s9)), ra = cl_DR *)
Lemma cl_tab_dcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl nd nxp : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 8 = zw (S + 160) ->
  getr R 25 = zw (S + 808) -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> 257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= nxp < 2 ^ 64 ->
  cell DPImg.psegs M (S + 160) 8 nxp -> cell DPImg.psegs M (S + 148) 4 nl -> cell DPImg.psegs M (S + 152) 4 nd ->
  cell DPImg.psegs M (FR + 24) 8 (S + 140) ->
  (forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw AddrP.f_inflate_table)
       (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nxp)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6p_rom)
    /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + 2 * nl) /\ getr R' 12 = zw nd /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_DR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl nd nxp H2 H26 H23 H8 H24 H10 HFR HFRa HS HS2 HSa DfS Hnl Hnd Hnx C144 C132 C136 C8 WS.
  unfold cl_LR. symex_pc_lit.
  symex DPImg.psegs clIT8_C 30%nat [true]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 140))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160));
     (25, EAdd (EVar 33%nat) (ELit 808)); (10, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 287); (36%nat, 31)]
    NoRegions [FR; S; nxp; nl; nd] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; lia|].
  split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(DISTS) accepted: mode = LEN (BAD - 9 off FR + 96), a0 = LEN, into LEN's arm *)
Lemma cl_tab_dret_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw (pcb_arm LEN)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
    /\ getr R' 10 = zw LEN
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 H10 HFR HFRa HS HSa Cbad WM.
  unfold cl_DR, pcb_arm. cbn [Z.eqb Pos.eqb LEN TABLE STORED TYPE]. symex_pc_lit. unfold BAD, LEN in *.
  symex DPImg.psegs clLEN_C 20%nat [true] [RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
