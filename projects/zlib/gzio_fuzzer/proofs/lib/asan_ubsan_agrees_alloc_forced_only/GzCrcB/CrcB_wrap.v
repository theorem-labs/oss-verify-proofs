(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Crc Require Entry.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit CrcB_null CrcB_top.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CrcB_wrap () := KReplay.lz_vm "##n}C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface3rtsI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00!w]o3Lib3Mem7mem_inv!t&s6ImageA5bsegs!yfz=client_const!t3{3ARTC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!tbz6rt_sp0!t+z9STACK_WIN!y's5Frame3stkC!~#@;bv_unsigned!v~=add!too6GzCrcB8CrcB_kit>ZA_CRC32_!v-$!#3^=Z02!wQz:U!wR%TOP!~}25Logic3and!#5I?Z01!z{>t!v{=pow!sC<6of_natC!#4_;length!u$82or!#4wx8bytes_at!wQpA6Shadow3acc!uF9eq00!{4A7Z_to_bvC!sf78eq_ind_r!v2s4Exec3evt!|2~t=crc32_z_postA!w@pZ9DeflateLz9!t4%upd!va,5Lists7ListDef3map!#:`sMState2MS!#5]ymkR!wbv9!wb$null8!#4o&K!#?@B!#4mo6Common8PropExec7seg_rom!t2~c6v_slliK!#DMC1!}aAD!}a&_obligation_!#6?<6shiftlK!~v;1!yOs7ZBridgeBinr64!#;i'_lit!t9{6zr!t,$!uz24Znat5Nat2Z9is_nonneg!vG<>pow_po!sN'!#6G74True00!sj<:pow!sf9!{6,:comparison!sp>7!sL%e!{}<!#K3$1I4!sg&9micromega:ZM!s1';!s|%!w1$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#My<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#5_<!ur%!t8J5!t8E7!vDF5!wo<8B!sJ&C!z@@CZ!sT$Checker_sou!xL?bool!#DY-!sF81!t@A=!t@0C!{<<4find!#S#@3Sem5alu64K!sN@5Instr5aluop!#S{J4zext!#9e~8alu_slli!#6tr8StepFast;sf_evt_step!v?Hinstr09K!v?Itree02!sSO1!#?'C1!wc;?!s<2>!t,$!sE+:fetch_word!z\B2!t0Z8is_ecall!|+=prod00I!w0M!|X>!sr$1!ziBDecodeC:d!s-$_any!yb|8sf_congTK!v]Y>machine_result01I!snY=!sn'state!#Olp!#D?6rli!#CA<modulo!#CaAr!#B4z:zb_shl_shr!#>x?1!#LCyA!#Di-_wrap!#7+M7!#6Y~!#6Y$rli!#5LM3!|I~!|I%!#JUA6bv_add!#:<Is!#:<q!u$07sf_btg!#UL|top!#UL'specA!|R<9mod_smallC:!#REywrap4WRAP;!ta%stmtA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section WRAP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition crc32_stmtA : Prop :=
  forall (Σ : rts RT) (lo crc B : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv bsegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bsegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  bytes_at bsegs m B d -> acc bsegs m B (Z.of_nat (length d)) ->
  a0 = wz crc -> a1 = wz B -> a2 = wz (Z.of_nat (length d)) ->
  evt bsegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom bsegs)).

Local Lemma crc32_native : crc32_stmtA.
Proof using AF.
  ltac2:(KReplay.run1z (kr_t_CrcB_wrap ()) [] "#$<Up%1p%2p%3p%4p'2g0000p,2RTO1g001KS10Q!s%$g001iS11g002IS12g002lS13g003JS14Q!s%$g003oS15O1O1S16O1S17O1S18O1S19O1Q12Q13Q!sU'Q!sD%:O1S1;O1S1<O1S1=O1S1>Q!s%|g004TQ!u1$5@S1?!tW$!u%&@O1S1AQ1>O2!tz'!tg$BO1S1C!sc%5eS1DQ19O1pB1000g006Gg007cS1Ef0O2g009@f1!va$:e!vm$fXf2O3g00<@S1Fg00<\S1Gg00=9!sF%Y!s]$>WO2fX!s1$@8Q1Ef4fYg00ARS1HQ1=fTO2O4Q!sg$B<S1IfZg00BYO2Q!sF%UO2O2Q1FQ1I!s8&V!ss$DDS1JQ1:O1!s5%b!s,$FDS1K!st%F_S1Lf[!s=$G=S1Mf[g00GYS1NQ1J!v@/O!s6$!wo$PO2S1Q!tA%MQ!sf%!s0$If\g00H6S1Rg00HVS1SQ19f[O2O1O2Q1NQ!sm&?!s%'@O1!s$%S1TO2S1U!sp&RQ!sa%\O2O1!s_-!w[$VO2S1W!u&$I6!ul%f^!sZ,]!t=%f`!v1&!v-$[O2f^O2!s[%PQ1Ef<f_f^O4g00JmQ1Ef=f`!sj,_!sj$4g00LFS1XQ1>fVg00L`S1YQ1=fbO2O3S1Zg00MFS1[!yx$!s@$cO2S1\!s6$!s]$WQ1\O3!s3,YQ1=!t6,!sT$]O1S1^O2S1_O3S1`g00MdS1aQ1Eg00O=S1bfcfbfaf`f\f[fRfQfPfOfNfMfLfKfJfIfDfCg00PgS1cffg00RIS1dQ19!}|$9!u{$8f0O2i201bpB0120S1efdO4O2fgfBOES1!s^$eS1gg00T?S1h!tD+_f^f]!tJ$2fYfXfWfVfUfTfS!tZ8HfGfFfEOOfD!uf%g00UYO2S1i!tt$W?S1jQ1>O1S1kfBg00WaS1lQ1EO1O7O3!|m%!s+%i212a0!u#$1Q1ZQ!w1&!w#%`Q!vC$Q1fQ1gQ!t~7!w[&fO2S1mf1!u1QifCQ1kfBQ!tj4i222a1!td$2!xI&V!xI3b!zE%O3!u&'_!s+$!u#Dm!u&&eO2S1nf0!u$ci232a2!tz$!tY&g00YE!t^$H!#7<&?!~F+oO1S1pg00ZhS1qQ1pQ1Vg00[KS1r!s4%!{a%sO2S1tO2!{P,0!x[+\>S1u!v$,dO2S1vO1S1w!se$S1xO2S1yO3!zG%!td$0Q1^!s+$X!|Z+Q1uf0!t?%2Q1yO3i241z!sZ$4g00\^S1z!sS/!sh$!sT$S1{!#5r&Q1_O2S1|g00]8Q1^g00^c!s-%`BS1}Q1]O1Q1FQ1LQ1^!~~$`gS1~Q1O!t{%20!#5<$Q1OO2S2!sR+V!#5U&Q1WO2!y-%S2!s/+3!sN'!s\$4g00aOS25g00akS26!t,%f1!uz$!yh$52Ha!uR$5S27Q24Q25!si'!t-+pB1!sF$8Q!to&TO2S29Q!td,T!td,U!td,:!s/';!t#&!tO&T!tO,!tI'<!tI1U!tI3=!tI'PO2S2>!tI-P!tI,Q!tI,?!s/'@!tI1P!tI5A!tI1Q!tI3Bf1Q1zg00bOg00c5!v}'O2Q21eS2CO1S2DQ2?f4Q!s3%EQ2:f7!s3&FQ22!#@`$cVS2Gg00d6S2HO1Q11Q2HO1g00dbQ10f1O2S2Ig00e@S2JQ10!sB$e^S2Kg00fBS2L!s;'fmS2Mg00gLS2NQ2Ng00glS2Og00hLS2PQ!sQ&Q2MQ!sG$Q!sB$i0S2Q!t[%i[S2R!{`$LO2S2Sg00j>g00je!s;$5O2S2TO4g00kHS2UO7S2VQ1jQ2NO1Q2K!t/7Q!tF9Q!tA$Q2Tg00khS2Wg00lOS2X!s<$!tR%!zl$YQ1BO3O4Q!t=%Z!t='g00m2S2[!t'9V!tECQ2WQ!t;&YQ1=!t0+O7O8O8g00mV!sf,!tW$\g00n8f0f2!xg%njS2]g00oJS2^O2Q1XQ!s6%jf0f!xv$^O3dg010V!vp%f1O3O4S2_i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#81$!#<3$FQ1Lf0O2S2`Q1Mf1!}M$S2aQ1K!sC&2O2S2bQ1Mf2!z|$!z~-!{+'9f0!#5n+nO2O1f:fAO3i2:7__arith!tO$:i2;7__sat38!s7$;i2<!s7&6!s7$<i2=!s7&4!s7$=i2>!s7&3!s7$>!s='?!s=&5!s7$?!se'@!s=&7!s7$@!t5'A4cstr!s4$AO2O2O6!#7:1Q1|!#7;'{O3eg0115S2cg011]S2dQ1_g012IQ1p!sW$sO3S2eO3S2fg0134Q1_Q1s!t#-2fQ1{Q1>eO3g014YS2g!#;k&!#;h:n!t\'wO2S2h!#?wR!#FZ&!#;@$4!#Eg,!s22!sG/7O1O1S2i!#F1&!s$/S2j!s5-2S2k!#<x1Q1qQ1B!#F{,!t'/4!s5-?!s>=<!t<,l!tO5m!s95nQ1rQ1BQ2nO2O3S2og016>S2pQ2d!t_$A!v#'o!sW%q!sW$!s<$!sv$2O3!sN&!sA0l!sA%S2rQ1sO4S2s!sn$6O1S2tQ1gg016jS2u!xK$!s+?g017W!#D8$2vg018DS2wQ1>fEO2Q2vO4Q!s5%UO2S2x!s8/]O2S2y!sr'v!s<&M!s]&S2z!sP+aO2S2{!tJ1!sV'Q!sV+|!s8%Q1nO2!sL3I!sL+}O4!s~+cO2S2~!uP7!s^'S!s^'30!s8&[!t'5K!sK+1!t%+_O2S32!s{9O!sV+3!s8&WO2S34!sN3G!sN+5O4S36!u0$1k!wV=!s_'T!s_+7!s8&\!u+5L!sK+8O4S39!s=&`O2S3:!s~9P!sY+;!w2'y!t#5H!sL+<!w2-bO2S3=!u+?R!s^+>!t+'m!t+5J!sL+?O4S3@!s=&^O2S3A!t#9N!sY+B!s8&VO2S3C!sN3F!sN+DO4!s$%!#3t5!~&$2jO1S3E!}`+2S3F!#I/3Q1zQ1DQ1CO1S3G!t3$CQ2oO2S3H!#;@$3Gg018fS3IQ1EQ2kO2Q3HO3dQ1zQ2]g019hS3JO2S3K!#;o&1:HS3LQ2oO1Q3J!sR&1Dg01;Hg01;hS3MQ10O2S3NO1S3OQ2wQ3Ng01<TS3PQ!sD$Q2sQ2tO4O2S3Q!tY&Og01=4S3R!t&&Q!#<u$=eS3SQ!#Yt%1?GS3Tg01@OS3UQ1g!zJ=!s+$3DQ3C!~R%3AQ3BO4Q3=Q3@!y++dO2S3V!sT'9Q!z8+!yx'fXO2Q3<O4S3WO4O4S3X!{iC!#3k&yQ2zO4S3YQ!#3B+!#3&%f!v>$ZQ!~l'!~b1!~J'!#O+%gO2S3[O2Q31O4S3\Q32Q36O4S3]!y9$EQ3FfDQ1kfC!#Ns,2i2B1tpB012BQ2cQ2dQ2hQ2eO3Q1yf0O5!#O/&1AVQ1yQ!#NG91C9S3!#Xh,eO2S3_O1S3`!zR1!s%h<!#9w2!s$IS3aO2S3!~A$c!#Oy13^Q1xQ1QO2S3d!#P+1g01CYS3e!#P1+!se+4!se-w!#\+&GQ1P!sP&O2!sr2!xA%f!sh0!#Pi,!sn%3aO2O2S3gO2Q3eQ3d!st$g01D9!t5$VQ1}Q1vO1S3h!#L2&wO2S3iQ20Q23Q27Q28Q29Q2;Q2<Q2=Q2>Q2@Q2AQ2BQ2DQ2?Q2EQ2:Q!#Kr&Q2GQ!#Kh-Q2IQ!#KW%!#Iq;!#J;,VO8Q2\Q2_!#Ft$!#Fh$!#F_$!#FW+2`!#F=%1!#N-/!#F$/o!#F$$O2!#Es$!#DY$!#Dv$!#E;$!#EG-!#E<-!#E1-!#E%$Q3hQ!v0\!v,2g01E\!uy&!v4'[!#M#USQ2W!#Lo&VO2S3j!#K`%!s^A3j!s^-PO2!#L='!w;;Q1K!#S$&!#V<&V!s`%2f0!vyeO4O6!#XC&yO2S3kg01F:Q1xO1!#I<13eQ3k!|F+gO3eQ2cg01GcS3lQ1yQ2eO3S3mg01HOQ1y!#I#03mQ3g!#I#$Q!#Hz%bfd!#Hy%]f\!#HU7EfDQ1cfgQ!#bv+efeO4O2fhfCOES3n!#6A&!#7L3!#7,6!#KV+3`!#[=&3oO2!#7>,!#6b<!#H]W?Q!#HF53p!s95!#GR$BQ3qO2O3S3rQ2pQ3l!#Gq5!sd$2O3Q!#Gq&3sQ2t!#;b+!v%J3c!un6S3tfE!#L^5!#?`+S3uO2S3v!#9w3Q1zQ!#?['3rO2S3w!#?[&Q!#?V$3FO2Q3wO3dQ!#?F&Q3LQ3r!#?A-!#?#&Q!#>z'3!#>z+x!#>z&Q3R!s^&x!su$!#>p%Q3TQ!#>fG5Q34!#>f%2Q33!uz&\!#>f'e!#D7'!#=e7Y!vZ+O4S3y!#>`A!#?y1S3zQ!#Ep'3>Q3ZQ3?!wN$!#@$'!sB&7!#>V/h!}0%8O4Q3:Q3WO4S3{!zl$FQ3vfEQ1kfD!#>P-!#>K+3lQ3o!#>K$3cf0O5!}:&3nQ!x`$!x>4!{S4!#RI1!#=a4?!s%:!|12!s>+o!{j3!s$?S3|!s95}!|A'}!|A%~g01J4!#Q[&L!|@-|!#QN,3!t^'!#sN%S40!#U13!ty24!s/4!s%25O1!s$KS41Q1rQ40Q4!#Ro$42O2S43!}y&!}68!w,2!s+7!#Va8!tE/4O2S45!}mB~O2S46!}m3vO2Q46!}m4~!}mA!uJ$!}m$47!}m0~O1Q47!#Id$J`!}l6!|_5!|@2!#7s-!#F'-fO2O1!#BS%O2!|d-!|6'f0!|56i2C1y!|:$Cg01LB!s|$vg01LgQ40Q1=Q42O3O3Q45g01MRQ3uQ44!x1$2Q1z!ub$4O2O5O!#Ds'`Q10!#qn&bfe!#;/%^f]!#\^7FfEQ1cfh!#;,/fO4O2fifDOE!v8T3f!ut8Q45!uu5!#F;%g01O3p,2RTp,2AFfifhfgff!u2+!#_6,Q3!#sy+Q3`O2S48!#u|JfDfCfBfAf@f?f>f=f<f;f:f9f7f6f5!#Gh%3[O2!#Gs&m!s1+48O2OiQ3bg01P]Q3`Q3aQ1}Q3_!#qC'3`O2!#G_~!#G_>!sH:!#j#'Q!#iz`R!yn$a!#D`,O8!#HyI!#h>$!#h4&!|+%!#h4@p!#h4%CO3!#E9e3O6OBOBi2D3sfE!s;$DOB!s-%!|3,!yy'[fZ!yU8CfBQ1cfe!|30c!|3$ffA!|3%1h!$#c3Z!#fw'fdO2Q1_!zdIOOfCQ1ifBQ1kfA!|=/efWf0O6i2E1H!w,$E!s7%!s25i2F3ACC!s3$Fi2G2BY!s2$Gi2H2DJ!s2$Hi2I3L3!#=A$Ii2J2B!s|%Ji2K2PB!s2$Ki2L2R!so%Li2M3TOP!s3$Mi2N2LO!s2$Ni2O3STK!s3$Oi2P3LOW!s3$Pi2Q2HA!s2$Qi2R2!tb&Ri2S2MI!s2$Si2T1m!s1$Ti2U2fc!s2$Ui2V1F!s1$Vi2W2t!uQ%Wi2X2t5!s2$Xi2Y2t4!s2$Yi2Z2t!#3X$Zi2[3s1!#ou$[i2\3s1!#w]$\i2]2s9!s2$]i2^2s!zn%^i2_2s7!s2$_i2`2s!t<%`i2a2s!t<%ai2b2s!t<%bi2c2s!t<%ci2d2s!ve%di2e2a!sn%ei2f2a!sn%fi2g2a!sn%gi2h2a!sn%hi2i2a!sn%i!s+$!s2%!st%1i2j2s!u=%ji2k2s!u<%ki2l2t!sJ%li2m2t!sJ%mi2n2t!sJ%ni2o2tp!s2$oi2p2g!s2%pi2q2s!s2%qi2r2r!#}]$ri2s1d!s1$si2t1!xm%ti2u3cr!wX%ui2v2lo!s2$vi2w2Σ!s2$wg01Q@eo").
Qed.

Local Lemma crc32_update_eq : Crc.Entry.update = crc32_upd.
Proof. Crc.Entry.same_update xtn crc_step crc_fold crc32_model crc32_upd. Qed.

Definition crc32_abi : Crc.Entry.abi :=
  ltac:(Crc.Entry.shadow_layout bsegs ZA_CRC32_STACK ZA_CRC32 msteps stk bytes_at mem_inv
    client_consts acc (fun m lo => exists s : rts RT, ART RT s m /\ rt_sp0 RT s - STACK_WIN <= lo)
    (af_sp0_win RT AF) USTACK_TOP crc32_z_postA).

Theorem crc32_verified : Crc.Entry.framed crc32_abi.
Proof using AF. Crc.Entry.shadow_proof crc32_update_eq crc32_native. Qed.

Lemma crc32_specA : crc32_stmtA.
Proof using AF. Crc.Entry.shadow_link crc32_update_eq crc32_abi crc32_verified. Qed.
End WRAP.
