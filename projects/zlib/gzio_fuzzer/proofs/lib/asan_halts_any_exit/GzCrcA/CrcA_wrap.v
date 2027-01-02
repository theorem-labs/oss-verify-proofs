(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Crc Require Entry.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzCrcA Require Import CrcA_kit CrcA_top.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_CrcA_wrap () := KReplay.lz_vm "##h}C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00!wM_3Lib3Mem7mem_inv!src6ImageA5asegs!y6j=client_const!s{k3ARTC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!tRj6rt_sp0!stj9STACK_WIN!x3c5Frame3stkC!|g@;bv_unsigned!vN=add!t__6GzCrcA8CrcA_kit>ZA_CRC32_!uf$!~6>Z02!vyj:U!vz%TOP!}E25Logic3and!#3i?Z01!z'>t!v[=pow!sC<6of_natC!#3#;length!u$82or!#3?h8bytes_at!w1a6Shadow3acc!t~9eq00!zLA7Z_to_bvC!sf78eq_ind_r!ujc4Exec3evt!{:o=crc32_z_postA!vh`Z9DeflateLz9!s|%upd!v1,5Lists7ListDef3map!#8@cMState2MS!#3}imkR!vzf9!vz$wrap8!#37&K!#<8B!#35_6Common8PropExec7seg_rom!szo6v_slliK!#@}C1!|9AD!|9&_obligation_!#4O<6shiftlK!}N;1!xgc7ZBridgeBinr64!#9I'_lit!t%k6zr!su$!uZ24Znat5Nat2Z9is_nonneg!v#<>pow_po!sN'!#4W74True00!sj<:pow!sf9!zN,:comparison!sp>7!sL%e!{=<!#GC$1I4!sg&9micromega:ZM!s1';!s|%!vy$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#J1<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#4w<!ur%!t8J5!t8E7!vDF5!wo<8B!sJ&C!z@@CZ!sT$Checker_sou!xL?bool!#BI-!sF81!t@A=!t@0C!{<<4find!#O7@3Sem5alu64K!sN@5Instr5aluop!#P3J4zext!#95n8alu_slli!#6Tb8StepFast;sf_evt_step!uwHinstr09K!uwItree02!sSO1!#={C1!wC;?!s<2>!t,$!sE+:fetch_word!z<B2!t0Z8is_ecall!{d=prod00I!w0M!|8>!sr$1!zIBDecodeC:d!s-$_any!yRl8sf_congTK!vMY>machine_result01I!snY=!sn'state!#M+`!#C76rli!#B9<modulo!#BYAr!#A<j:zb_shl_shr!#>$?1!#J3iA!#CQ-_wrap!#5|M7!#5Qtrli!#4TM3!{Qt!#HeA6bv_add!#8lIs!#8la!tp07sf_btg!#R4ltop!#R4'specA!{J<9mod_smallC:!#O]m4WRAP;!tQ%stmtA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZA_CRC32 : Z := 0x9b4d0.

Section WRAP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition crc32_stmtA : Prop :=
  forall (Σ : rts RT) (lo crc B : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv asegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  bytes_at asegs m B d -> acc asegs m B (Z.of_nat (length d)) ->
  a0 = wz crc -> a1 = wz B -> a2 = wz (Z.of_nat (length d)) ->
  evt asegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom asegs)).

(** crc32(crc, Z_NULL, len) returns 0 *)
Definition crc32_null_stmtA : Prop :=
  forall (Σ : rts RT) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  a1 = wz 0 ->
  evt asegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom asegs)).

Local Lemma crc32_native : crc32_stmtA.
Proof using AF.
  ltac2:(KReplay.run1z (kr_t_CrcA_wrap ()) [] "#$<Xp%1p%2p%3p%4p'2g0000p,2RTO1g001;S10Q!s%$g001YS11g0029S12g002\S13g003:S14Q!s%$g003_S15O1O1S16O1S17O1S18O1S19O1Q12Q13Q!sU'Q!sD%:O1S1;O1S1<O1S1=O1S1>Q!s%|g004DQ!u1$50S1?!tW$!u%&@O1S1AQ1>O2!tz'!tg$BO1S1C!sc%5US1DQ19O1pB1000g0067g007CS1Ef0O2g008Pf1!va$9e!vm$fXf2O3g00;0S1Fg00;LS1Gg00;i!sF%Y!s]$=7O2fX!s1$>HQ1Ef4fYg00?RS1HQ1=fTO2O4Q!sg$@<S1IfZg00@YO2Q!sF%UO2O2Q1FQ1I!s8&V!ss$B4S1JQ1:O1!s5%R!s,$CdS1K!st%D?S1Lf[!s=$D]S1Mf[g00E9S1NQ1J!v@/O!s6$!wo$PO2S1Q!tA%MQ!sf%!s0$If\g00EVS1Rg00F6S1SQ19f[O2O1O2Q1NQ!sm&?!s%'@O1!s$%S1TO2S1U!sp&RQ!sa%\O2O1!s_-!w[$VO2S1W!u&$FV!ul%f^!sZ,]!t=%f`!v1&!v-$[O2f^O2!s[$G0Q1Ef<f_f^O4g00H=Q1Ef=f`!sj,_!sj$4g00IFS1XQ1>fVg00I`S1YQ1=fbO2O3S1Zg00JFS1[!yx$!s@$cO2S1\!s6$!s]$WQ1\O3!s3,YQ1=!t6,!sT$]O1S1^O2S1_O3S1`g00JdS1aQ1Eg00KmS1bfcfbfaf`f\f[fRfQfPfOfNfMfLfKfJfIfDfCg00MGS1cffg00NYS1dQ19!}|$9!u{$8f0O2i201bpB0120S1efdO4O2fgfBOES1fg00O5S1gg00P?S1h!tD+_f^f]!tJ$2fYfXfWfVfUfTfS!tZ8HfGfFfEOOfD!uf%g00QIO2S1i!tt$R_S1jQ1>O1S1kfBg00SAS1lQ1EO1O7O3!|m%!s+%i212a0!u#$1Q1ZQ!w1&!w#%`Q!vC$Q1fQ1gQ!t~7!w[&fO2S1mf1!u1QifCQ1kfBQ!tj4i222a1!td$2!xI&V!xI3b!zE%O3!u&'_!s+$!u#Dm!u&&eO2S1nf0!u$ci232a2!tz$!tY&g00TU!t^$H!#7<&?!~F+oO1S1pg00UhS1qQ1pQ1Vg00VKS1r!s4%!{a%sO2S1tO2!{P,0!x[+W>S1u!v$,dO2S1vO1S1w!se$S1xO2S1yO3!zG%!td$0Q1^!s+$X!|Z+Q1uf0!t?%2Q1yO3i241z!sZ$4g00W^S1z!sS/!sh$!sT$S1{!#5r&Q1_O2S1|g00X8Q1^g00YS!s-%ZbS1}Q1]O1Q1FQ1LQ1^!~~$[GS1~Q1O!t{%20!#5<$Q1OO2S2!sR+V!#5U&Q1WO2!y-%S2!s/+3!sN'!s\$4g00[oS25g00\KS26!t,%f1!uz$!yh$52Ha!uR$5S27Q24Q25!si'!t-+pB1!sF$8Q!to&TO2S29Q!td,T!td,U!td,:!s/';!t#&!tO&T!tO,!tI'<!tI1U!tI3=!tI'PO2S2>!tI-P!tI,Q!tI,?!s/'@!tI1P!tI5A!tI1Q!tI3Bf1Q1zg00\og00]U!v}'O2Q21eS2CO1S2DQ2?f4Q!s3%EQ2:f7!s3&FQ22!#@`$^6S2Gg00^VS2HO1Q11Q2HO1g00_BQ10f1O2S2Ig00_`S2JQ10!sB$`>S2Kg00`bS2L!s;'aMS2Mg00alS2NQ2Ng00bLS2Og00blS2PQ!sQ&Q2MQ!sG$Q!sB$cPS2Q!t[%d;S2R!{`$LO2S2Sg00d^g00eE!s;$5O2S2TO4g00ehS2UO7S2VQ1jQ2NO1Q2K!t/7Q!tF9Q!tA$Q2Tg00fHS2Wg00foS2X!s<$!tR%!zl$YQ1BO3O4Q!t=%Z!t='g00gRS2[!t'9V!tECQ2WQ!t;&YQ1=!t0+O7O8O8g00h6!sf,!tW$\g00hXf0f2!xg%iJS2]g00ijS2^O2Q1XQ!s6$jJf0f!xv$^O3dg00k6!vp%f1O3O4S2_i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#81$!#<3$FQ1Lf0O2S2`Q1Mf1!}M$S2aQ1K!sC&2O2S2bQ1Mf2!z|$!z~-!{+'9f0!#5n+nO2O1f:fAO3i2:7__arith!tO$:i2;7__sat38!s7$;i2<!s7&6!s7$<i2=!s7&4!s7$=i2>!s7&3!s7$>!s='?!s=&5!s7$?!se'@!s=&7!s7$@!t5'A4cstr!s4$AO2O2O6!#7:1Q1|!#7;'{O3eg00kUS2cg00l=S2dQ1_g00liQ1p!sW$sO3S2eO3S2fg00mTQ1_Q1s!t#-2fQ1{Q1>eO3g00niS2g!#;k&!#;h:n!t\'wO2S2h!#?wR!#FZ&!s%+?!s+'?!s8:!s/%6!#F,'2i!s1'!s$,S2jO1S2k!s8+2S2l!#=$1Q1qQ1B!#G',!t</!t]/?!s>=<!t?,m!tR5n!s95oQ1rQ1BQ2oO2O3S2pg010>S2qQ2d!t_$A!v/'o!sW%r!sW$!s<$!sv$2O3!sN&!sA0m!sA%S2sQ1sO4S2t!sn$6O1S2uQ1gg010jS2v!xS$!s+?g011W!#D@$2wg012DS2xQ1>fEO2Q2wO4Q!s5%UO2S2y!s8/]O2S2z!sr'w!s<&M!s]&S2{!sP+aO2S2|!tJ1!sV'Q!sV+}!s8%Q1nO2!sL3I!sL+~O4!s~+cO2S30!uP7!s^'S!s^'31!s8&[!t'5K!sK+2!t%+_O2S33!s{9O!sV+!sT'WO2S35!sN3G!sN+6O4S37!u0$1k!wV=!s_'T!s_+8!s8&\!u+5L!sK+9O4S3:!s=&`O2S3;!s~9P!sY+<!w2'y!t#5H!sL+=!w2-bO2S3!u+@R!s^+?!t+'m!t+5J!sL+@O4S3A!s=&^O2S3B!t#9N!sY+C!s8&VO2S3D!sN3F!sN+EO4!s$%!#3|5?Q!#3,/3F!#I/3Q1zQ1DQ1CO1S3G!t'$CQ2pO2S3H!#;@$3Gg012fS3IQ1EQ2lO2Q3HO3dQ1zQ2]g013hS3JO2S3K!#;o&14HS3LQ2pO1Q3J!sR&1Dg015Hg015hS3MQ10O2S3NO1S3OQ2xQ3Ng016TS3PQ!sD$Q2tQ2uO4O2S3Q!tY&Og0174S3R!t&&QO3dg017eS3SQ!#Yt%197S3Tg01:?S3UQ1g!zB=!s+$3EQ3D!~J%3BQ3CO4Q3>Q3A!x|+dO2S3V!sT':Q!z0+!yp'fXO2Q3=O4S3WO4O4S3X!{aC!#3c&zQ2{O4S3YQ!#3:+!~z&f!v>$ZQ!~d&!~Z2!~B'!#O+%gO2S3[O2Q32O4S3\Q33Q37O4S3]!y1$EQ3FfDQ1kfC!#Ns,2i2B1tpB012BQ2cQ2dQ2hQ2eO3Q1yf0O5!#O/&1;FQ1yQ!#NG91<YS3!#Xh,eO2S3_O1S3`!#;H3!s%e<!#9o2!s$IS3aO2S3!~9$c!#Oy13^Q1xQ1QO2S3d!#P+1g01=9S3e!#P1+!se+4!se-w!#\+&GQ1P!sP&O2!sr2!xA%f!sh0!#Pi,!sn%3aO2O2S3gO2Q3eQ3d!st$g01=Y!t5$VQ1}Q1vO1S3h!#L2&wO2S3iQ20Q23Q27Q28Q29Q2;Q2<Q2=Q2>Q2@Q2AQ2BQ2DQ2?Q2EQ2:Q!#Kr&Q2GQ!#Kh-Q2IQ!#KW%!#Iq;!#J;,VO8Q2\Q2_!#Ft$!#Fh$!#F_$!#FW+2`!#F=%1!#N-/!#F$/o!#F$$O2!#Es$!#DY$!#Dv$!#E;$!#EG-!#E<-!#E1-!#E%$Q3hQ!v0\!v,2g01>l!uy&!v4'[!#M#USQ2W!#Lo&VO2S3j!#K`%!s^A3j!s^-PO2!#L='!w;;Q1K!#S$&!#V<&V!s`%2f0!vyeO4O6!#XC&yO2S3kg01?JQ1xO1!#I<13eQ3k!|F+gO3eQ2cg01@cS3lQ1yQ2eO3S3mg01AOQ1y!#I#03mQ3g!#I#$Q!#Hz%bfd!#Hy%]f\!#HU7EfDQ1cfgQ!#bv+efeO4O2fhfCOES3n!#6A&!#7L3!#7,6!#KV+3`!#[=&3oO2!#7>,!#6b<!#HUW?Q!#H>53p!s95q!#H>%3qO2O3S3rQ2qQ3l!#Gi5!sd$2O3Q!#Gi&3sQ2u!#;b+!v%J3c!un6S3tfE!#L^6?Q2j!t}/uO2S3v!#9|3Q1zQ!#?`'3rO2S3w!#?`&Q!#?[$3FO2Q3wO3dQ!#?K&Q3LQ3r!#?F-!#?+&Q!#?#'!u[$!#?#$x!#?#&Q3R!s^&x!su$!#>u%Q3TQ!#>kG6Q35!#>k%3Q3!v#'\!#>k'e!#D4'!#=j7Y!v_+O4S3y!#>eA!#?~1S3zQ!#Em'3?Q3ZQ3@!wS%V!tt18!#>[/h!}5%9O4Q3;Q3WO4S3{!zq$FQ3vfEQ1kfD!#>U-!#>P+3lQ3o!#>P$3cf0O5!}?&3nQ!xe$!x>4!{X4!#R91!#=f4?!s%:!sD5!s8/!#gm$3|!{|3!s$?S3}!s95~!|S'~!|S$40g01B!#Qe'L!|R-}!#QX,3!t_'!#s`%S41!{c3!u@<!uj4!u<KS42Q1rQ41Q42!t{%3O2S44!~%&!}>;!#3_,1!wN4!#V_6!t@/5O2S46!}kA40O2S47!}k3vO2Q47!}k340!}kA!uE$!}k$48!}k/!s^$48!#Ig$CP!}j6!|]5!|>2!#7v-!#F--fO2O1!#BV%O2!|b-!|4'f0!|36i2C1y!|8$Cg01Db!s|$vg01EGQ41Q1=Q43O3O3Q46g01F2Q3uQ45!x+$3Q1z!ub$5O2O5O!#Dv'`Q10!#qq&bfe!#;2%^f]!#\a7FfEQ1cfh!#;0/fO4O2fifDOE!v8T3f!ut8Q46!uu5!#F>%g01GCp,2RTp,2AFfifhfgff!u2+!#_9,Q3!#s|+Q3`O2S49!#v#JfDfCfBfAf@f?f>f=f<f;f:f9f7f6f5!#Gk%3[O2!#Gv&m!s1+49O2OiQ3bg01H]Q3`Q3aQ1}Q3_!#qF'3`O2!#Gb~!#Gb>!sH:!#j&'Q!#i}`R!yn$a!#Dc,O8!#H|I!#hA$!#h7&!|+%!#h7@p!#h7%CO3!#E<e3O6OBOBi2D3sfE!s;$DOB!s-%!|3,!yy'[fZ!yU8CfBQ1cfe!|30c!|3$ffA!|3%1h!$#f3Z!#fz'fdO2Q1_!zdIOOfCQ1ifBQ1kfA!|=/efWf0O6i2E1H!w,$E!s7%!s25i2F3ACC!s3$Fi2G2BY!s2$Gi2H2DJ!s2$Hi2I3L3!#=?$Ii2J2B!s|%Ji2K2PB!s2$Ki2L2R!so%Li2M3TOP!s3$Mi2N2LO!s2$Ni2O3STK!s3$Oi2P3LOW!s3$Pi2Q2HA!s2$Qi2R2!tb&Ri2S2MI!s2$Si2T1m!s1$Ti2U2fc!s2$Ui2V1F!s1$Vi2W2t!uQ%Wi2X2t5!s2$Xi2Y2t4!s2$Yi2Z2t!#3X$Zi2[3s1!#ox$[i2\3s1!#w`$\i2]2s9!s2$]i2^2s!zn%^i2_2s7!s2$_i2`2s!t<%`i2a2s!t<%ai2b2s!t<%bi2c2s!t<%ci2d2s!ve%di2e2a!sn%ei2f2a!sn%fi2g2a!sn%gi2h2a!sn%hi2i2a!sn%i!s+$!s2%!st%1i2j2s!u=%ji2k2s!u<%ki2l2t!sJ%li2m2t!sJ%mi2n2t!sJ%ni2o2tp!s2$oi2p2g!s2%pi2q2s!s2%qi2r2r!#}`$ri2s1d!s1$si2t1!xm%ti2u3cr!wX%ui2v2lo!s2$vi2w2Σ!s2$wg01I@eo").
Qed.

Local Lemma crc32_update_eq : Crc.Entry.update = crc32_upd.
Proof. Crc.Entry.same_update xtn crc_step crc_fold crc32_model crc32_upd. Qed.

Definition crc32_abi : Crc.Entry.abi :=
  ltac:(Crc.Entry.shadow_layout asegs ZA_CRC32_STACK ZA_CRC32 msteps stk bytes_at mem_inv
    client_consts acc (fun m lo => exists s : rts RT, ART RT s m /\ rt_sp0 RT s - STACK_WIN <= lo)
    (af_sp0_win RT AF) USTACK_TOP crc32_z_postA).

Theorem crc32_verified : Crc.Entry.framed crc32_abi.
Proof using AF. Crc.Entry.shadow_proof crc32_update_eq crc32_native. Qed.

Lemma crc32_specA : crc32_stmtA.
Proof using AF. Crc.Entry.shadow_link crc32_update_eq crc32_abi crc32_verified. Qed.

Lemma crc32_null_specA : crc32_null_stmtA.
Proof using AF.
  unfold crc32_null_stmtA. intros until m. intros MI HA LOW STK LO TOP ->.
  unfold ZA_CRC32. zstep. zstep. zstep.
  eapply (crc32_z_null_specA RT AF Σ lo); try eassumption; reflexivity.
Qed.
End WRAP.
