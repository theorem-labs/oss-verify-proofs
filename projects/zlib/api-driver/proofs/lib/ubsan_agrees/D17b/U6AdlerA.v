(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
(*                (         ,              ): an unused Require Import of an old-image module was dropped here *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import D17b.U6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import D17b.U6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U6AdlerA () := KReplay.lz_vm "#%#ZI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b8U6AdlerA3FXG4CK16C8!sqU7FuzzLib6lkeepsC46Stdlib5Lists4List4incl!tui3CKRK!x[15Logic3and01I!sA72eq00!uQW8PropExec4getrK!yZD!xo>1Z!xh/!tk-4True01C!t'@7Z_to_bv!vbjNEGI!vb<0C!sA78eq_ind_r!sD87and_ind!wE9or00!s@85False!}1/!s]21K!x>;1!y~72In!sq<2I!wb?0!wFA4BvWfC5!t@&6ZArith6BinInt1Z2le!xg@1!s`>tC;!}thUADL3rd!vO3!#5_21I!vU'9micromega:ZM!s1';!tn%!tU$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!zr5!vP-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA!yd=6option!xV8!ut35!t~I5!t~E3!x9<8B!t<&!sH6!{F-CZ!sT$Checker_sou!xn?bool!#4K3!sF31!t@A=!t@0C!{^<4find!#3-;3ad!#6Z9ex!#6Z3!wl5!#;C`3rdn!#9oV5WorldMTgt_checksum_fuzzer_dsl_!sQ$1M?loaded_segments!w5<3nat!zp>!sE$!zoE!#5wB2!#8W@;bv_unsigned!#Ac[Mem7byte_atI!sjV6CatSim6msteps!#@hbmkstC9!shU3cks7CkModel?adler32_z_mode!#CqjULH!#;dm8BA_range!ud[6CkWalk7lo16_le!vSc4lo16!tZchi!tZihi16!#BJ9x01!yx`6regup!#52=mul!sC=pow!sC=ltb!sC=sub!v5dcsu!t0>lorK!}ve2!#ORH6bv_eqb!wQ`7v_srliw!x>av_addi!sj`:step!tZ&9!~@Z<!~@&_code?W_!#42+x38!s|jF!s|2!wp:?!s<2>!x$$!sE+8is_ecall!tdjD!td1!#LG=N!#LGB5!yl$!#O:76!#OX$!{e<6shiftr!sF=modulo!z&csll!z&a9!z&%lli!z%xc!z%xc!yAxc!x{A9bv_!#@i\!w72add!w7x40!w7w!s|lD!s|2!{dcr!{dir!{dy44!wSx4!wSx4!#I#WWalkTac>!vf$bne_ft_pc!vkx!#:Tw48!#QwA2!w3x8!#K\`c_eq!#BW<eq!#Bt<6eqb_eq!#VrH!#FXW5FuzzZ<mod_small_64!sm]9zc_eq_mod!z\_@getr_!#H7$s_hit!#W{<prod!#W{>!sF$1!t[_A!t[0miss!}/feq!}/~!#=Zw4!#=Zw4c!#C373not!{y<7eqb_n!{z8!#`:27K!#]d?!#gF/2!|rD5Psatz06!sOK2!tLN!zaYSeqExec9!za$zer!#Eu`8!zZ$lbu!zTw5!#@ww5!#@ww50!#5X\7z!#P_e5v_lui!#KrAl!x[gu!#B#w5!#B#w5!#B#w!s|l!ux1!#A4w!s|l!ux18!#x>?3!y~`7!{u%!#ZC`:!#NB'!#YWw5!#;xw5!#;xw5c!#4J\4sx32!v_w6!#8'w6!#8'w60!#7Abadd!#6yeadd!wQx!#6yw6!#6yw!#K0X!#_50tu!sj`!#_5&t!#A'w6!#8Tw6!#8Tw68!{~csub!{~f!#oOY!wQD!#82w6!#82w6c!#4Qcn!#4Qgn!#4Qw7!#8|w7!#8|w70!#HT;4l!v>{!#7iw7!#7iw7!#Gdw7!#66w7!#66w!s|l!ux1!#4]w7!#4]w7!#4]W<Fuzz!sy$Lib;csub_nonneg!#ZvE3!w9w8!#4Ew8!#4Ew!s|l!ux1!#4#w8!#4#w8!#4#w8!#4#w8!#4#w8!#4#w8!#4#w8!#4#w8!#j^w9!~fx9!~fx9!~fx9!~fx9!~fx9!#PR`4v_or!#]w`step_or!wOx!#4=w9!#4=w9!#{jabtgt!sh`;!wO$jal_x!{|y!#5pw9!#5pw9c!$Bie!$#5]5z!|f[!#DE/>csub16_machine!t^]6z!#`E[!t_0<land_negflag!t]b!#TQX!#sl+!$>IZ!tQ,!#ZOY!tQ/!#_eX!vr1csub!xQilu!v0^8z!#ni]!$/l%!si'!vy[!z'2o!{bg;z!$<#$!$0dZ!tb1hi!tbg8!tb&!#r,W!$UH,A!yR$sltu_shift!$VAc9!sw+!sob!$[K$_len1_path!vJW!$yB&:!$yB$_upd!sm_;!sm&ref!#~zW<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ULD : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 21; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULB : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition ULH : list reg := ULR.

(* [comment removed for export] *)
Definition NEG (k : Z) : Z := 18446744073709551616 - k.

(* [comment removed for export] *)
Definition CK16 (regs : bvmap 5 word) : Prop :=
  getr regs 10 = Z_to_bv 64 (NEG 1) /\ getr regs 15 = Z_to_bv 64 (NEG 3) /\ getr regs 16 = Z_to_bv 64 (NEG 4)
  /\ getr regs 17 = Z_to_bv 64 (NEG 5) /\ getr regs 5 = Z_to_bv 64 (NEG 6) /\ getr regs 6 = Z_to_bv 64 (NEG 7)
  /\ getr regs 7 = Z_to_bv 64 (NEG 8) /\ getr regs 28 = Z_to_bv 64 (NEG 9) /\ getr regs 29 = Z_to_bv 64 (NEG 10)
  /\ getr regs 30 = Z_to_bv 64 (NEG 11) /\ getr regs 31 = Z_to_bv 64 (NEG 12) /\ getr regs 8 = Z_to_bv 64 (NEG 13)
  /\ getr regs 9 = Z_to_bv 64 (NEG 14) /\ getr regs 18 = Z_to_bv 64 (NEG 15) /\ getr regs 19 = Z_to_bv 64 (NEG 16)
  /\ getr regs 20 = Z_to_bv 64 (NEG 17).

Definition CKR : list reg := [10; 15; 16; 17; 5; 6; 7; 28; 29; 30; 31; 8; 9; 18; 19; 20]%bv.

Lemma CK16_kept : forall l r1 r2, CK16 r1 -> lkeeps l r1 r2 -> incl CKR l -> CK16 r2.
Proof.
  ltac2:(KReplay.run1z (kr_t_U6AdlerA ()) [] "#'YEp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000PS10g0013S11g001QS12g0026S13g002[S14O1O1S15O1S16O1S17O1g003@Q16Q10Q11Q13!s%4!s\&8O1S19O1S1:O1!s9%;O1S1<O2S1=Q1=g003lS1>f1!s|$57f3f2f1O3g006:Q17g006SS1?f4!s:$7]S1@g0088S1AQ1<g008RS1Bf3g009TS1CQ16g00:7S1D!tX$!u/$EO1S1Fg00:US1GO3S1HO2S1Ig00;1S1JQ1;g00;WS1KQ1D!u5&O2S1L!tD$<aS1MQ!t?$Q1Bf3Q!t5$!sP$2!s%'!uh&NO1S1OO1S1PQ!t8%QO2S1RQ!t3$Q!t-&!sV'!t3%SO3S1TQ!t1;:O1S1U!st&VO2S1W!st18!so'XO3S1YQ!tz>9!tt%Z!st&[O2S1\!st1!vO$]!sw%^O3S1_!sw9]!sj&`O2S1a!sj13!v1/bO1S1c!sw%dO3S1e!sw9c!sw&fO2S1g!sw1!vu$h!sj%iO3S1j!sj9h!sj&kO2S1l!sj1!zF$m!sj%nO3S1o!vH<!{'%!tC$pO1O1!s|&qO2S1r!x94!{L$sO1S1t!t+%uO3S1v!wN?!s|/wO2S1x!s|-F!sl%yO3S1z!tr?O!sl-{O2S1|!tj45!y},}O3S1~!td?!sv-20O2S21!xE4b!sv+22O3S23!sv9m!sl&4O2S25!td4!sl-6O3S27!sl9t!sl&8O2S29!sl1p!sg':O3S2;!vE?s!uM-<O2S2=!sq-P!sl%>O3S2?!v;?!sl/@O2S2A!sl-U!sl%BO3S2C!tW<E!si-DO2S2E!si-Z!si%FO3S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2g00=<S2U!tY&4Q1!sw$V!s6$AQ1<f0Q1LO3i201bpB0120g00=ZS2W!u7&2V!sG$S2X!v604Q1!t<$YQ1SO3S2Z!sD3VO2S2[Q1XO3S2\!sD3[O2S2]Q1^O3S2^!sD3`O2S2_Q1dO3S2`!sD3fO2S2aQ!~a$2b!sD3kO2S2cQ!~;$2d!sD3qO2S2eQ!}S$2f!sD3wO2S2gQ!}'$2h!sD3{O2S2iQ!|Q$2!#4%04Q!|9%kQ!{w%l!sD3!{i$mQ!{O%n!sD3!{A$oQ!{+%p!sD3!zl$qQ!z\%r!sD3!zD$sQ!z4%t!sA0!yt$uQ!yd%vO2!s$=S2wQ2XQ!xR25!xR$!xO$!s>3VO2!xI$!s>3[O2!xC$!s>3`O2!x=$!s>3fO2!x7$!s>3kO2!x1$!s>3qO2!x'$!s>3wO2!w}$!s>3{O2!ww$!s>220O2!wq$!s>34O2!wk$!s>38O2!we$!s>3<O2!w_$!s>3@O2!wY$!s;0DO2!wS$!wPAxQ!}2+1Bf6!wJ,S2y!t506!wM,S2z!sA3!wP'S2{!sA3!wS'S2|!sA3!wV'S2}!sA3!wY'S2~!sA3!w\'S30!sA3!w_'S31!sA3!wb'S32!sA2!we+S33!sA3!wh'S34!sA3!wk'S35!sA3!wn'S36!sA3!wq'S37!s>0!wt'S38!wu>39!uJ0HO2Q1LO3Q!wr27!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A:7!|A77!|AGS3:!|?08!{|-3!#>P08!{|-3<!sA3!{|+3=!sA3!{|+3>!sA3!{|+3?!sA3!{|,@!sA3!{|,A!sA3!{|,B!sA2!{|-C!sA3!{|,D!sA3!{|,E!sA3!{|,F!sA3!{|,G!s>0!{|,H!wX=I!uH0!{z+!wU29!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b:9!{b79!{bES3J!{`0:!{E/K!t10:!{E/L!sA3!{E,M!sA3!{E,N!sA3!{E,O!sA3!{E,P!sA3!{E,Q!sA2!{E-R!sA3!{E,S!sA3!{E,T!sA3!{E,U!sA3!{E,V!s>0!{E,W!w;;X!uF0!{C,!w81;!{':;!{':;!{':;!{':;!{':;!{':;!{':;!{':;!{':;!{':;!{'7;!{'CS3Y!{%0<!zf/!#Jq0<!zf/[!sA3!zf,\!sA3!zf,]!sA3!zf,^!sA3!zf,!#XH0<!zf/`!sA3!zf,a!sA3!zf,b!sA3!zf,c!sA3!zf,d!s>0!zf,e!vv9f!uD0!zd,!vs1=!zL:=!zL:=!zL:=!zL:=!zL:=!zL:=!zL:=!zL:=!zL:=!zL7=!zLAS3g!zJ0>!z//!#Os0>!z//i!sA3!z/,j!sA3!z/,k!sA3!z/,!#PK0>!z//m!sA3!z/,n!sA3!z/,o!sA3!z/,p!sA3!z/,q!s>0!z/,r!vY7s!uB0!z,,!vV1?!ym:?!ym:?!ym:?!ym:?!ym:?!ym:?!ym:?!ym:?!ym7?!ym?S3t!yk0@!yP/u!t'0@!yP/v!sA3!yP,w!sA3!yP,x!sA2!yP-y!sA3!yP,z!sA3!yP,{!sA3!yP,|!sA3!yP,}!s>0!yP,~!v<440!u@0!yN,!v91A!y6:A!y6:A!y6:A!y6:A!y6:A!y6:A!y6:A!y67A!y6=S41!y40B!xq-4!#Rs0B!xq-43!sA3!xq+4!#Rs0B!xq-45!sA3!xq+46!sA3!xq+47!sA3!xq+48!sA3!xq+49!s>0!xq+4:!uw3;!u>0!xo+!ut2C!xW:C!xW:C!xW:C!xW:C!xW:C!xW:C!xW7C!xW;S4<!xU0D!x:/!#P{0D!x:/!#P{0D!x:/?!sA3!x:,@!sA3!x:,A!sA3!x:,B!sA3!x:,C!s>0!x:,D!uZ1E!u<0!x8,!uW1E!wx:E!wx:E!wx:E!wx:E!wx:E!wx7E!wx9S4F!wv0F!w[/G!s}0F!w[/H!sA3!w[,I!sA3!w[,J!sA3!w[,K!sA3!w[,L!s>0!w[,M!u=/N!u:0!wY,!u:1G!wA:G!wA:G!wA:G!wA:G!wA7G!wA7S4O!w?0H!v|/!#PY0H!v|/Q!sA3!v|,R!sA3!v|,S!sA3!v|,T!s>0!v|,U!tx,!#PF,H!vz/!tu1I!vb:I!vb:I!vb:I!vb7I!vb5S4W!v`0J!vE/!#lL0J!vE/Y!sA3!vE,Z!sA3!vE,[!s>0!vE,\!t[']!sG/!vC-!tX1K!v':K!v':K!v'7K!v'3S4^!v%0L!uf/!#O;0L!uf/`!sA3!uf,a!s>0!uf,b!t>%c!sE/!ud-!t;1M!uL:M!uL7M!uL1S4d!uJ0N!u//!$&00N!u//f!s>0!u/,gO2S4h!sC/!u,-!sv1O!tm7O!tm/S4i!tk0P!tP/j!s>0!tP,k!s>/!tK-!sV-Q!sV/lfMi213H15pB0121i223H13!s3$2f0O5i233H14!s7$3i243H12!s3$4f0O!s[%2i253H11!s3$5!s=+4i263H10!s3$6!s=+5i272H9!s2$7!s<+6i282H8!s2$8!s<+7i292H7!s2$9!s<+8i2:2H6!s2$:!s<+9i2;2H!s2%;!s<+:i2<2H!u5%<!s<+;i2=2H!u\%=!s<+<i2>2H!uT%>!s<+=i2?2H!uS%?!s<+>i2@1H!s1$@!s;+?i2A2H!ug%Af2O5Q1If1Q1Hf0Q1HQ2WQ2XQ2wg00>7S4m!wY$7Q1HQ1HO3S4nQ!s:,Q!s:$!s7-V!s73[!s73`!s73f!s73k!s73q!s73w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7$g00>QS4o!#:_+!s$7S4pO2S4q!vj$x!vs$yQ39Q4q!s/$:Q2WQ3;Q3IQ4q!s/$J!s8$KQ3X!s8$KQ!#^c$3ZQ3f!s8$ZQ!#WQ$3hQ3s!s8$hQ!#Pv$3uQ40!s8$uQ!#Jz$42Q4;Q4q!s/$<!s8$=Q4E!s8$=Q!#@w$4GQ4N!s8$GQ!#<p$4PQ4V!s8$PQ!#9H$4XQ4]!s8$XQ!#6W$4_Q4c!s8$_Q!#4E$4eQ4h!s8$eQ!~j%4jQ4k!s8$jQ4lg00>nS4rQ4nQ4pg00?HS4s!yi%O2O!{E%!zw%2!zb+!s<%!}s-!s+$!}l-!s+$!}e-!s+$!}_-!s+$!}Y-!s+$!}S-!s+$!}M-!s+$!}G-!s+$!}A-!s+$!};-!s+$!}5-!s+$!}/-!s+$!}&-!s+$!||$g00?bS4t!ux%Q1?O!#`\%6Q1@Q1TQ2TQ!$11$2YQ1!$1#,S!vJ&0!}Y+Q2Z!yv32y!yv31!#6P&8!$'_,!z02!sJ+:!sJ/!zB1!sJ+<!sJ/!zT1!sJ+>!sJ/!zf1!sJ+@!sJ/!zx1!sJ+B!sJ-!{22!sJ+D!sJ/!{D1!sJ+F!sJ/!{V1!sJ+H!sJ/!{h1!sJ+J!sJ/!{z1!sJ+L!sJ/!|41!sJ+N!sJ/!|F11!#;`,!sJ,jQ4lfK!xn$!|:~!|:~!|:XQ1Rf1Q1Qf0Q1Q!{],!#:3/QO3S4u!#:30!s:$v!#:60QO!#:61!s71`!s73f!s73k!s73q!s73w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7&!#:1?S4wO2S4xO2S4y!#:43!#3<34y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:43y!#:4'@9S4zQ4uQ4xQ4rQ4vQ4wQ!#:8%QO2O3!#::~!#::~!#::\Q!#:5%Q!#:53YQ2S!#:5&[!#:5/X!#:55\!#:53z!yw33;!#9{>!$5M'!#9{=!sJ,!#9{<!sJ,!#9{<!sJ,!#9{<!sJ+!#9{=!sJ,!#9{<!sJ,!#9{<!sJ,!#9{<!sJ,!#9{<!sJ,!#9{<!sJ,!#9{<!sJ,jQ4lfI!x\$!#9{~!#9{~!#9{WWf1Q1Vf0Q1VQ!#9{8VO3S4{!#9{0!s:$|!#9{0!s:$}!#9~0VO!#9~1!s71f!s73k!s73q!s73w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7&!#9~=S4~O2S50O2S51O2S52!#30252!#30252!#30252!~v352!~d352!~R352!~@352!~-352!}t352!}b352!}P352!}>352!}+352!|r352!|`%Q4zQ4{Q51!s/$|Q50Q4rQ4}Q4~!#:,&V!#:,$!#:/~!#:/~!#:/dV!#:/3_Q2R!#:/&]!#://^!#:/5^!#:/3{!#:/3<!y}33K!#9u>!$?l'!#9u=!sJ,!#9u<!sJ,!#9u<!sJ+!#9u=!sJ,!#9u<!sJ,!#9u<!sJ,!#9u<!sJ,!#9u<!sJ,!#9u<!sJ,!#9u<!sJ,jQ4lfG!xJ$!#9u~!#9u~!#9uW\f1Q1[f0Q1[Q!#9u8[O3S53!#9u0!s:$4!#9u0!s:$5!#9u0!s:$6!#9x0[O!#9x1!s71k!s73q!s73w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7&!#9x;S57O2S58O2S59O2S5:O2S5;!#9{3;!#9{3!#F,35;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{3;!#9{+53Q5:!s/$4Q59!s/$5Q58Q4rQ56Q57!#:+&[!#:+&!#:-~!#:-~!#:-d[!#:-3eQ2Q!#:-&_!#:-/d!#:-5`!#:-3|!#:-3=!#:-3L!z033Z!#9t>!$Ji'!#9t=!sJ,!#9t<!sJ+!#9t=!sJ,!#9t<!sJ,!#9t<!sJ,!#9t<!sJ,!#9t<!sJ,!#9t<!sJ,!#9t<!sJ,jQ4lfE!x8$!#9t~!#9t~!#9tWaf1Q1`f0Q1`Q!#9t8`O3S5<!#9t0!s:$=!#9t0!s:$>!#9t0!s:$?!#9t0!s:$@!#9w0`O!#9w1!s71q!s73w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7&!#9w9S5AO2S5BO2S5CO2S5DO2S5EO2S5F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z3F!#9z,<Q5E!s/$=Q5D!s/$>Q5C!s/$?Q5BQ4rQ5@Q5A!#:'&`!#:'+!#:,~!#:,~!#:,d`!#:,3jQ2P!#:,&a!#:,/i!#:,5b!#:,3}!#:,3>!#:,3M!#:,3[!z;33h!#9s>!$VD'!#9s=!sJ+!#9s=!sJ,!#9s<!sJ,!#9s<!sJ,!#9s<!sJ,!#9s<!sJ,!#9s<!sJ,!#9s<!sJ,jQ4lfC!w~$!#9s~!#9s~!#9sWgf1Q1ff0Q1fQ!#9s8fO3S5G!#9s0!s:$H!#9s0!s:$I!#9s0!s:$J!#9s0!s:$K!#9s0!s:$L!#9v0fO!#9v1!s71w!s73{!s7220!s734!s738!s73<!s73@!s73D!s7&!#9v7S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y3S!#9y,GQ5R!s/$HQ5Q!s/$IQ5P!s/$JQ5O!s/$KQ5NQ4rQ5LQ5M!#:&&f!#:&-!#:+~!#:+~!#:+df!#:+3oQ2O!#:+&c!#:+/n!#:+5d!#:+3~!#:+3?!#:+3N!#:+3\!#:+3i!zF33u!#9r>!$bU'!#9r=!sJ,!#9r<!sJ,!#9r<!sJ,!#9r<!sJ,!#9r<!sJ,!#9r<!sJ,!#9r<!sJ,jQ4lfA!wl$!#9r~!#9r~!#9rWlf1Q1kf0Q1kQ!#9r8kO3S5T!#9r0!s:$U!#9r0!s:$V!#9r0!s:$W!#9r0!s:$X!#9r0!s:$Y!#9r0!s:$Z!#9u0kO!#9u1!s71{!s7220!s734!s738!s73<!s73@!s73D!s7&!#9u5S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5!#E^35b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x3b!#9x,TQ5a!s/$UQ5`!s/$VQ5_!s/$WQ5^!s/$XQ5]!s/$YQ5\Q4rQ5ZQ5[!#:%&k!#:%0!#:'~!#:'~!#:'dk!#:'3vQ2N!#:'&e!#:'/u!#:'5f!zQ330!#:'3@!#:'3O!#:'3]!#:'3j!#:'3v!zQ342!#9q>!$oD'!#9q=!sJ,!#9q<!sJ,!#9q<!sJ,!#9q<!sJ,!#9q<!sJ,!#9q<!sJ,jQ4lf!xC%!#9q~!#9q~!#9qWrf1Q1qf0Q1qQ!#9q8qO3S5c!#9q0!s:$d!#9q0!s:$e!#9q0!s:$f!#9q0!s:$g!#9q0!s:$h!#9q0!s:$i!#9q0!s:$j!#9t0q!#9t2q!#9t2q!#9t2q!#9t2q!#9t2q!#9t2q!#9t2q!#9t7S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w3s!#9w,cQ5r!s/$dQ5q!s/$eQ5p!s/$fQ5o!s/$gQ5n!s/$hQ5m!s/$iQ5lQ4rQ5jQ5k!#:$&q!#:$2!#:&~!#:&~!#:&dq!#:&3zQ2M!#:&&g!#:&/y!#:&5h!#:&31!#:&3A!#:&3P!#:&3^!#:&3k!#:&3w!#:&3!#Lu34=!#9p>!$|i'!#9p=!sJ,!#9p<!sJ,!#9p<!sJ,!#9p<!sJ,!#9p<!sJ,jQ4lf!xQ%!#9p~!#9p~!#9pWxf1Q1wf0Q1wQ!#9p8wO3S5t!#9p0!s:$u!#9p0!s:$v!#9p0!s:$w!#9p0!s:$x!#9p0!s:$y!#9p0!s:$z!#9p0!s:${!#9p0!s:$|!#9s0w!#9s2w!#9s2w!#9s2w!#9s2w!#9s2w!#9s2w!#9s5S5}O2S5~O2S60O2S61O2S62O2S63O2S64O2S65O2S66O2S67!~@367!~@367!~@367!~@367!~@367!~@367!~@367!~@367!~@367!~-367!}t367!}b367!}P367!}>367!#9v,tQ66!s/$uQ65!s/$vQ64!s/$wQ63!s/$xQ62!s/$yQ61!s/$zQ60!s/${Q5~Q4rQ5|Q5}!#:#&w!#:#4!#:%~!#:%~!#:%dw!#:%3~Q2L!#:%&i!#:%/}!#:%5j!#:%3!$HF33B!#:%3Q!#:%3_!#:%3l!#:%3x!#:%34!#:%3>!zg34G!#9o>!%2l'!#9o=!sJ,!#9o<!sJ,!#9o<!sJ,!#9o<!sJ,jQ4lf!x_%!#9o~!#9o~!#9oW|f1Q1{f0Q1{Q!#9o8{O3S68!#9o0!s:$9!#9o0!s:$:!#9o0!s:$;!#9o0!s:$<!#9o0!s:$=!#9o0!s:$>!#9o0!s:$?!#9o0!s:$@!#9o0!s:$A!#9r0{!#9r2{!#9r2{!#9r2{!#9r2{!#9r2{!#9r3S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6L!#9u3L!#9u3L!#9u3!$9M36L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u3L!#9u+68Q6K!s/$9Q6J!s/$:Q6I!s/$;Q6H!s/$<Q6G!s/$=Q6F!s/$>Q6E!s/$?Q6D!s/$@Q6CQ4rQ6AQ6B!#9~&{!#9~6!#:$~!#:$~!#:$d{!#:$223Q2K!#:$&k!#:$-22!#:$5l!#:$33!#:$3C!#:$3R!#:$3`!#:$3m!#:$3!$nK45!#:$3?!#:$3H!zr34P!#9n=!%AM+!#9n<!sJ-!#9n;!sJ-!#9n;!sJ-jQ4lf!xm%!zC~!zC~!zCY21f1Q20f0Q!yk/!#9n-20O3S6M!#9n/!s:%N!#9n/!s:%O!#9n/!s:%P!#9n/!s:%Q!#9n/!s:%R!#9n/!s:%S!#9n/!s:%!#sx-w!s:&!#sx-{!s:&V!#9n/!s:%W!#9q/20!#9q1!s72<!s73@!s73D!s7&!#9q,S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t3c!#9t,MQ6b!s/$NQ6a!s/$OQ6`!s/$PQ6_!s/$QQ6^!s/$RQ6]!s/$SQ6\!s/$TQ6[!s/$UQ6Z!s/$VQ6YQ4rQ6WQ6X!#9}%20!#9}8!#:#~!#:#~!#:#c20!#:#37Q2J!#:#&m!#:#/6!#:#5n!#:#34!#:#3D!#:#3!$5U33a!#:#3n!#:#3z!#:#36!#:#3@!#:#3I!#:#3Q!z}34X!#9m>!%Pd'!#9m=!sJ,!#9m<!sJ,jQ4lf!x{%!#9m~!#9m~!#9mW5f1Q24f0Q24Q!#9m84O3S6d!#9m0!s:$e!#9m0!s:$f!#9m0!s:$g!#9m0!s:$h!#9m0!s:$i!#9m0!s:$j!#9m0!s:$k!#9m0!s:$l!#9m0!s:$m!#9m0!s:$n!#9m0!s:$o!#9p04!#9p24!#9p24!#9p24!#9p/S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|!#9s3!$_836|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s3|!#9s,dQ6{!s/$eQ6z!s/$fQ6y!s/$gQ6x!s/$hQ6w!s/$iQ6v!s/$jQ6u!s/$kQ6t!s/$lQ6s!s/$mQ6r!s/$nQ6qQ4rQ6oQ6p!#9|&4!#9|:!#9~~!#9~~!#9~d4!#9~3;Q2I!#9~&o!#9~/:!#9~5p!#9~35!#9~3E!#9~3T!#9~3!$5[33o!#9~3{!#9~3!#gj34A!#9~3J!#9~3R!#9~3Y!{034_!#9l>!%`Y'!#9l=!sJ,jQ4lf!wG%!#9l~!#9l~!#9lW9f1Q28f0Q28Q!#9l88O3S6}!#9l0!s:$~!#9l08O3S70!#9l0!s:$1!#9l0!s:$2!#9l0!s:$3!#9l0!s:$4!#9l0!s:$5!#9l0!s:$6!#9l0!s:$7!#9l0!s:$8!#9l0!s:$9!#9l0!s:$:!#9o08!#9o28!#9o28!#9o,S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7H!}h37H!}h37H!}h37H!}h37H!}h37H!}h37H!}h37H!}h37H!}h37!#Wi37H!}h37H!}h37H!}h37H!}V37H!#9r,}Q7!#_9$~Q7FQ4zQ70Q7E!s/$1Q7D!s/$2Q7C!s/$3Q7B!s/$4Q7A!s/$5Q7@!s/$6Q7?!s/$7Q7>!s/$8Q7=!s/$9Q7<Q4rQ7:Q7;!#9{&8!#9{<!#9}~!#9}~!#9}d8!#9}3?Q2H!#9}&q!#9}/>!#9}5r!#9}36!#9}3!$nO33U!#9}3!#T|33p!#9}3!#B/348!#9}3B!#9}3K!#9}3!$[T34Z!#9}3`!{;34e!#9k>!%q+'!#9k$!ye~!ye~!ye_2=f1Q2!y=$<Q!#9k8<O3S7I!#9k0!s:$J!#9k0!s:$K!#9k0!s:$L!#9k0!s:$M!#9k0!s:$N!#9k0!s:$O!#9k0!s:$P!#9k0!s:$Q!#9k0!s:$R!#9k0!s:$S!#9k0!s:$T!#9k0!s:$U!#9k0!s:$V!#9n0<!#9n2<!#9n'S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3e!#9q3!}\47e!#9q+7IQ7d!s/$JQ7c!s/$KQ7b!s/$LQ7a!s/$MQ7`!s/$NQ7_!s/$OQ7^!s/$PQ7]!s/$QQ7\!s/$RQ7[!s/$SQ7Z!s/$TQ7Y!s/$UQ7XQ4rQ7VQ7W!#9z&<!#9z>!#9|~!#9|~!#9|d<!#9|3CQ2G!#9|&s!#9|/B!#9|5t!#9|3!$5g33G!#9|3V!#9|3d!#9|3!%uW33}!#9|39!#9|3C!#9|3!#zp34T!#9|3[!#9|3a!#9|3f!{F34j!#9j%!yM%!#9j~!#9j~!#9jWAf1Q2@f0Q2@Q!#9j8@O3S7f!#9j0!s:$g!#9j0!s:$h!#9j0!s:$i!#9j0!s:$j!#9j0!s:$k!#9j0!s:$l!#9j0!s:$m!#9j0!s:$n!#9j0!s:$o!#9j0!s:$p!#9j0!s:$q!#9j0!s:$r!#9j0!s:$s!#9j0!s:$t!#9m0@!#9m%S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85!}P38!#WM385!}P385!}P385!}P385!}P385!}P38!#}N385!}P385!}P385!}P385!}P385!}P385!}P385!#9p,fQ84!s/$gQ83!s/$hQ82!s/$iQ81!s/$jQ80!s/$kQ7~!s/$lQ7}!s/$mQ7|!s/$nQ7{!s/$oQ7z!s/$pQ7y!s/$qQ7x!s/$rQ7w!s/$sQ7vQ4rQ7tQ7u!#9y&@!#9y@!#9{~!#9{~!#9{d@!#9{/!#9r%u!#9r/F!#9r5v!#9r38!#9r3!#U,33W!#9r3!#B:33r!#9r3~!#9r3:!#9r3D!#9r3M!#9r3U!#9r3\!#9r3!$nL34g!#9r3!#9u$lf!&7M$!#9r~!#9r~!#9rWEf1Q2Df0Q2DQ!#9r8DO3S86!#9r0!s:$7!#9r0!s:$8!#9r0!s:$9!#9r0!s:$:!#9r0!s:$;!#9r0!s:$<!#9r0!s:$=!#9r0!s:$>!#9r0!s:$?!#9r0!s:$@!#9r0!s:$A!#9r0!s:$B!#9r0!s:$C!#9r0!s:$D!#9r0!s:$E!#9u$8FO2S8GO2S8HO2S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2S8OO2S8PO2S8QO2S8RO2S8SO2S8TO2S8U!#9u3U!#9u3U!#9u3!#WE38U!#9u3U!#9u3U!#9u3U!#9u3U!#9u3U!#9u3!}S48U!#9u3U!#9u3U!#9u3U!#9u+86Q8T!s/$7Q8S!s/$8Q8R!s/$9Q8Q!s/$:Q8P!s/$;Q8O!s/$<Q8N!s/$=Q8M!s/$>Q8L!s/$?Q8K!s/$@Q8J!s/$AQ8I!s/$BQ8H!s/$CQ8G!s/$DQ8FQ4rQ!xP$!#9~&D!#9~B!#:$~!#:$~!#:$dD!#:$-O4!s$?Q1>f3O1ei2B2Hi!sq$Bi2C1!&7'$!%CR$@i2D2r!vF%Di2E2r!vr%Ei2F1l!s1$Fo").
Qed.

(* [comment removed for export] *)
Lemma ucnt_S : forall k : nat, (1 <= k <= 400)%nat ->
  sx32 ((two64 - Z.of_nat (S k) + 1) mod two32) = two64 - Z.of_nat k.
Proof.
  intros k Hk. unfold sx32.
  replace (two64 - Z.of_nat (S k) + 1) with ((two32 - Z.of_nat k) + 4294967295 * two32) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia.
  destruct (Z.ltb_spec (two32 - Z.of_nat k) 2147483648); lia.
Qed.
Lemma ucnt_O : sx32 ((two64 - Z.of_nat 1 + 1) mod two32) = 0.
Proof. reflexivity. Qed.

Section UADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v USEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (* [comment removed for export] *)
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma ua1_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ lkeeps ULH regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U6AdlerA ()) [] "#-0Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g003@g0013S10g001QS11g0026S12g002[S13O1O1S14O1S15g000PS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g00@SS1>g0088S1?Q1<g008RS1@f1g009TS1AQ!t=$:7S1B!t'$!tP$CO1S1Dg00:US1Eg00A1S1FQ15Q1DO2dO3S1GO2g00;1S1HQ1;f0O2S1IO3Q!t5$Q1@f2Q!t'$Q1BQ11!s~&JO1S1KQ1EQ!st&K!st&LO2Q!so$p,4adr!st$M!st/3!st-!u|%1!v#+NO1S1OO1S1P!t%-P!t%&Q!t%'!sb$3O1O2S1RO3g00<aS1Sg00ATS1Tg00B0S1Uf3!uP$BNS1Vf3!t?-!s%~!s%p:!v4%WO1!s$1S1X!s93!sI5Y!sIC!s$ES1ZO2O2S1[Q1T!w;'p,4len0O2!s:1!xZ%g00Bj!s4&Q1>Q!zq$D9S1\g00DYS1]O1g0000S1^Q!s3&EES1_!sP%EcS1`Q1>f2O2!{?$FAS1aQ1>O1O4S1bg00F_S1c!s8$g00G=S1dg00GaS1e!s;'HLS1fg00HkS1gQ1gg00IKS1hg00IkS1iQ!sQ&Q1fQ!sG$Q!sB$JOS1j!tU%K:S1k!u5$!y~,lg00K]S1mg00LDS1n!sF$2!sF+oO4g00LgS1pO7S1qg00MGS1rQ1g!td$MiS1s!tI7Q!t`9Q!t[$Q!t6&3O2S1tQ1mQ1tO4Q1pO7!s^Btg00NMS1ug00O4S1v!s<%Q1oO3S1w!sk&O7O8g00OW!sq,hO2S1xg00P9f0f2g00?HS1yg00PkS1zg00QKS1{O2S1|!~4$!s9$kf0f2O2Q1{O3dg00RW!t>$Uf1O3O4S1}i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!yo%!z=-f!wH$~Q1SQ1Tf!s5$Q1V!yW$S6S20f1f2O!s$$pB1000pB1123!s+$4f0!{7&!zt&f2O3i257__arith!t\$5!{?$SSS21Q!#7r%8O1S22O1S23Q23!tH$?g00SmS24Q1^Q23O1S25O1S26g00TOS27g00UPS28p,1mQ1Mg00W:S29g00WYS2:!{J$2;g00X8S2<Q25g00XZS2=Q23f0Q1\!s|&>O3O2!#6Q+HQ1;g00Y:S2?Q22f0O2!#6#&g00YdQ!t@%!}Z'3S2@O2S2AO3O2S2Bi261b!vw$6S2CO2Q21Q23Q2CQ21Q1=!s%$Sg00ZhS2DQ28g00[lS2Ep,2fxf:Q1A!#78&!#4f'1!s%$!s/>NO1S2FO1S2G!#3p%2H!s/'I!s/'J!#45'2KQ1EO3S2L!u?%3romO5Q!tR'0!tR72!t@'!tC+!tO'!tB'!s$7S2M!t9&N!t9/S2OO!xS&!#:d%0!#:d&D!sV&PO2S2Q!w=+\nS2Rf9Q2=Q1>Q2@Q1\!#4u$3S2S!zJ$3g0057S2Tg00^>S2Uf:f0!xH$2i271r!wY$7O2f0!wU$B!tM&26Q2;Q!y5$Q!y0%1Q!y$7Q!x{%1!x{$2AO3!x=/Q!x8$!v_+>Q!vx3!ue0!uM'Q2Rf=Q!u5'Q2TQ2Uf>!u''!t~-!tu83!tu?4!tu+g00_H!zj'1!~1%Q1UQ!zs%VQ1V!vl$BQ1WO1S2WO2S2X!}V$`\f@!sX-g00acS2Yf@O!~n$TQ!s2%!#@U&!s%M!#@'$2ZO1S2[!y@,\!s1,]!s1,^O1S2_O2!ta$bhfA!ta1coS2`fA!ta+!s2$Q!sW+e4!wj;D!wjMC!wj&S2a!wm+D!wm1g00eNS2bQ!s%dfC!#CV+!~1%c!{x&d!t`'`fBO1O2S2eO3S2f!#D-/2Z!vU%g!s[&h!|P+fRS2ifBg00foS2j!~<'!wS&k!~L-O!wB'lO2S2m!uq%nO3S2oQ2PQ1RO3S2pQ!t&'Q2Y!t_'qO3S2rQ2P!z9$S2s!tj'!#3w&t!#EG,XO1S2uO2S2vO3S2w!sR'P!sR&x!sR-2!s%R1!s%~11Q2^O1!s$IS2y!sKE!s$1S2z!s3/{O2S2|O3S2}Q!v^0!uf-!|?'S2~!s,$30O2S31O3S32Q!vg0!u;/!t5/33O2S34O3S35!xS$!xH%0!xK&!#35$36O2S37O3S38!xm,1z!#Cl$gLS39Q30Q!sM%:!#?4&Q1Un010!s#$20000S3;O2S3<O3S3=Q!za-giS3>Q1UQ3;!z3$3?O3S3@!u8-zQ1>Q3:Q33Q1Ui281cn01128!t%$10!um$AO3S3B!tn-B!yJU!sVF!xGU!s$'S3CO1S3DO2S3EO3S3F!w8+g00hFS3GQ36O1S3HO2S3IO3S3JQ!~^,0Q3H!~d,3KO2S3LO3S3M!y7-!vH%!wV%!sH$N!wV>OO2S3PO3S3Q!t6-iQ3KQ2jQ!~{&9O1S3RO2S3SO2S3TO2S3UO3S3V!tE,!x,&O!x,%WO3S3X!wP<3C!v2/YO2S3ZO3S3[!u=4NQ3Y!u,%!xZ2\O3S3]!sV,2iQ3GQ3KO1Q!tt%^O2S3_O3S3`!w'/iKS3aQ3^Q3H!ty%bO3S3cg007]S3d!#8z1C!#8z1S3e!sB'Q3cQ!#@j13f!#@j0!sI$PO2S3g!tt'RfBQ2!tn$hO2O3S3i!#9M%CQ3cO3S3jO2g00ihS3kQ28Q!t>-1zQ1=g00jlS3lQ15!#64%2c!#U7+2c!#U7$3m!#6Q&U!#UT,U!sC&nO3S3ofC!#9j$3mg00kYS3pQ1@fCQ1GO2Q2?!t/,3R!sj,3R!sj&q!#@I$!ye01g00l^S3r!#Dt%2!#W|';Q2!#W|%3s!xz$7O1S3tO2S3u!#<y/3fQ1yQ24Q1<O1S3vQ1r!s1$O2S3wg00mb!v&%28fCQ3s!sb,g00njS3xQ3mQ1GQ3qg010@Q1yQ1zg011VS3yQ3xO1O2g012VO=g013lS3zQ16f0O1Q16f1!#?H%?Q16f2O1f1f0!#BC%>Q2?f3f2!v:$f3f1!x+%{!#Lu$!sI,2f1!sI%!#J\$!sc%6f3O1!sA$3!sV%S3|Q3{!sB&4O1!t$$!sB&g014Jf2!tJ%f0n20!w&'1!}j$000i292b!#?f$9i2:2b!#OC$:i2;1n!s1$;S3}Q!uR43|pB1129!s+$:!s+$;S3~f0!}#$!#Ip11Q!#JV,40!#=1$41Q3rQ2LQ!x'$42!w#$>Q40O2!uz+Q1;Q4!u|%!s1$!y?$dO4i2<1HpB212<!|0'!tA$!t&$!y=&40!y=%43Q3uO3g014nS44Q1<Q41Q1<!}U1Q2bfEQ2dQ!zz%E!|{%45!z}5!#C8$O3f0!#Lf6!#C3U!s%5!tX%!~E&`fD!zs$46O3S47!#Ah,ifDQ!#B8%48O3S49!#B8&!#B5/!se$O3!#B/&Q2tQ2vO3Q2xQ2|!s6%31!s6%34!sN%!#8r'!se%!#=O$4:!sm%h!#8l54:O2S4;!#8l<4<!sc1!#82$!s<$!s>$!#=304;!#=3$!#7R2!sh%3E!tt/3GQ4:O1S4=!sF%!#;$,4=!v]->!sE%!#:z64>O2S4?!u4>@!t&2iQ4>Q3!#N3'!#:X0!sT$!tz'Z!tC54?!#:$8!sP/!#9z$4>!#9z&4A!x2'!t8&aQ4AQ!uj$!s>$!#9404BO3!#V<$g00=<S4C!#OB'fCO2S4D!{g?f0Q3R!s}$41!{J0!s},Q!sx-g015JS4Eg015jS4FfC!vg$YO1S4GO2!sr$S4HO2!tB<f0!t:D>Q2`fCO1!s0$!u-81I!sk9i2=1z!sp$=Q!#;O$!s`-D!|w0C!|8%S4I!so3!#<#/Q!#;z/g!#;z,g!#3y%JQ3nO3S4KQ4IQ2bQ4IQ4Jg016JS4LQ1@Q4I!#;c+0!#Yq$4MQ1AQ4MQ2l!sx&!s2$!sx&NO2S4OO!#;n3Q3rQ43!#6B%P!#4@y4I!#3|/C!#3|%!zN&!#3v2C!#3v`C!#3v'QO!#3v<QO2S4R!}h>SO!#3v6S!#3v9R!#3vPQO1S4TO!#3v3T!y\+S4UO!#3v<UO2S4V!u4>WO!#3v3U!#3v<W!#3vAV!#3vKU!#3v'XO!#3v3XQ!uj$2S4YO!#3y2Q3wg017NS4Z!#B5&!{\$3!#B6-18US4[Q4JQ1GQ4Ng019k!#B6$Q3yQ4[!#B1%;AO=Q3}Q!#?5:2!#?>,IO1S4\O1S4]O1S4!#SY'S4_!#?M%`!|1$1!|1&a!#?M&_!#?M2`!#?M+aO!#?M$!#?H6_!#?H,_!}S&bQ4PO3Q!#?C%`!#5>6Q2bfF!#3s/E!y=%cO3S4dQ2hQ!~x&dQ2P!tY%!~p1O3O2S4eO!#?a~!tW%!~G+E!#?E'fO3S4g!#ZW'4h!~P0E!~PaE!~P+i!~P>iO2S4j!|B>k!~P8k!~P:j!~PQiO1S4l!~P5l!x9-m!~P>mO2S4n!u4>o!~P5m!~P=o!~PBn!~PLm!~P+p!~P5pQ!uj$!s>$!#?H1q!#>I145!{]8!{A'f0Q!zz%Q4`!#=90q!#?:6fDO2S4r!syC2l!syH48!so=!#?b$!sg<!#>p049!sQ3!#>W7G!#>=%sQ49!t7$9!s:$r!~>$9Q3nO2g01<WS4tQ10Q1OO1S4u!~K$u!y9,!#>B$!s7+!#3r%vO!#S421!#>D%b!#59%w!#A91!#7A$=?!#7>+9Q4b!#7>/>FS4x!u-%Q4vg01?\!#7>,!#RI&A2!#7>@1Q!#6~-y!#6~%z!tk$`!tk&{!#6~&y!#6~2z!#6~+{O!#6~<y!#6~,y!v2&|Q4w!#6~+z!#6~9Q2bfG!#7%/F!}n%}!#3=-2ifFQ2!}e$~O2S50O3S51Q2P!x-&51!#X^-O3S52O2Q4tQ!x/6O3O2S53O!#7Y{!tg%1RO3S54!#79/!uQ%55O3S56!#7?ZF!#7?&57O!#7?;57O2S58!#51<59O!#7?5!s<$!#7?558!#7?O57O1S5:!#6;10Q5:!xO,5;O!#7?;5;O2S5<!u4>!#Pe2iQ5;!#7?;5=!#7?@5<!#7?J5;!#7?&5!#Qp%!#7?,5>Q!uj$!#7?55?!#6N2@fFQ52O2S5@!|$8!{D'f0Q!zj%Q4z!zk0!sy,S5A!#7L-Q1UO2S5BQ!s=220!|+$!#4f&!#O`8!tF%!#6}$!t>;!#6}2h!sQ3!#6}04KQ4hQ2b!sO$Jg01BHS5CQ1@!s7%O2Q!#MY3!#6;&|!#4N$5D!#8W1!#6;$CL!#6;+hQ4|!#6;/DSS5EQ4J!s%$Ng01Ei!#6;+5E!#6;%G?!#FSC1Q4]O1S5F!#6C'5G!#3j%H!ts$z!ts&I!#6C%5G!#6C15H!#6C'5I!#6C<!s}$!#6C%5GO2dO3Q5D!#6@'5H!#6@<Q2bfH!#6C/G!#D'&!#6@,G!#P03S5JQ2hQ!wT%!s2$O2Q!#FL{!t;%!t]&Y!tq'S5K!#5`&S5L!#5cRG!#5c'MO!#5c<MO2S5!#p4=5OO!#5c6O!#5c9N!#5cPMO1S5PO!#5c3P!wo+S5QO!#5c<QO2S5!#S\=5SO!#5c3Q!#5c<S!#5cAR!#5cKQ!#5c'TO!#5c3TQ!uj$!#5c6U!#5c150!#498!z[&!#E|+5H!#4A0U!#E|6Q4EQ4FQ4~Q1ZO2Q2lO2S5V!#5E:J!#ED&!t&A>!#<h&!#^$5!{?'I!sl>!#]|256!sQ3!s@-!#CI4!#4+-W!#3,,W!#BJ$5X!#7Q1!#5w$HU!#5w'!t>2g01I`Q1QQ1G!t<$0!$,g$5Y!#5R0!#m6+5Z!tD&5YQ5Z!#4K%Xg01K6!#q:'LLS5[O2S5\g01Ll!#;0+GQ2xO2S5]!s6$!$@V$1NBS5^f0Q1@Q!~`$O!$@b&!x@1R!sZ+Q5^Q1@fH!ss$f0!sTEf0Q1R!sM5zg01ODS5_Q4F!|c,ZO2S5`Q5`O2!{o$?Q1zf0!sb3!$E~'!s1$!t6%_f0!t\1=Q!$Al%S!sI,1f0O2S5a!sL$!#8l$!#s6$S5b!#si-!#rt$S5c!sa,2f1O2S5d!t/&1!~Q$eQ5b!sI,3f2O2S5f!sI-g01Oa!tE%!#sj:>1m!t~$>!s+$;!u+&5epB1!s;$112;f0!uh,!s-'\Q1]O1Q!$Ju%Q!$JT%Q!$JJ%!$GSAlg01PAS5gQ1l!$H,'xQ1}!$F+$!$Ex$!$Eo$!#<3%!tN2O3f!sL%5O3!#<4%5`g01PhS5h!tsM!$J?V!$Ko$UO2S5iQ1m!u8/!ujAQ1u!sd'!y~$j!$J2'!ur=!$<|&!#C7'Q1V!zm0O2!v#+2O6!|+$R!{W$g01QoS5k!vX4!sM$]fCO6!}+$6!}+$g01S3S5lfGQ2=g01T@Q16Q15O1S5mQ1<O2S5ng01T`S5oQ!s9$Q2hQ55O4Q2=Q5nQ!s=,PQ1RO4S5p!s@4hQ50!sW6dQ4}O4Q1\Q5nO1S5qO3O3O3S5rO3S5s!sx%Q5\Q1yQ3vQ2<!~D%O2O2O6!u=,x!u=$U@S5tfGQ5sQ2xQ3wO4O6!#Cc-3rQ5H!#C3%u!#BS&W!#CR%v!#CD&W!#CD2u!#CD+vO!#CD-O@!#7{5v!#7{J!#E4'\O1S5wO1S5x!#6m+!#SW,5!#SW%5z!#837VN!#83/v!#83/WYQ1LQ3nQ1AQ!#8'2!tO'!s%&7!tK'!s$,S5{!#8D,{!#8D%zg01XoQ5\g01ZE!#84/!vy$|!#7&2@Q5KQ52O2O2Q5[!#Lw4G!#Lw%}!#895t!#89%!s^,S5~!#>u&BQ!s2+1M!tD25B!t<5zQ5_Q4F!$Y''ZO2S60Q4F!|v$!s4$1!#8M0!sg2>!$Yf-!#8L'Q!s\$!sQ+=!#8x&U!sM/!$RR&!uC0!#8x4a!sC$g01[[S62Q5bO1S6!#7y%Q62Q5cO1!sR'd!so&1000S64Q63!s@'f!s@-g01\4!#8W@?1y!t]$?i2@1x!s1$@!th&64pB112?!s+$@f!$Ti&!uS'!#6d2`Q1>f1O2S65!#6i+d!#6iUl!$Yw1!$Z{&1\U!stVtQ5gQ5i!#6t&6O8!#6v:!us$3!s[$!$XB+!$-{'f1Q1UO3g00>Q!$X-'!$X4'!v<+fBO2!#:A161Q5h!vT$!#:7u!#:+$!uV+!sSEuQ!#9yPU!#9t%U!#9o660Q5h!$bg/Q2=Q1]g01]9S66g01]eS67Q1>g01^NS68!sJ$9!s%'!$eR$69O1S6:O2S6;Q!sT$Q!sO,:O1O2!s6'!sJ$<O3S6=!|9$_7S6>O2!vy'O3S6?!v~,b!zGDq!yu'!ziX!#>I%!zi'S6@!su`1w!we0S6A!su,!y196@!{dD!x_1O8O8!{hC!s+$!$a5'~!xw%!~8%BQ1VQ20f2f3O2S6C!#68%DQ1[!{z2!$a6BBp,3Ha0p,3HnwO5!#@[1M!#7j%k!#3z+!sB%|fDO6Q5}g01_cS6EfGO1!#>J'52O2Q!#>E&52!#>E&!#>g%tO2S6F!sF+2t!sF$S6G!#>h4v!#>h$6H!#>h&!#jY%6!#[-'!#jK26!#[-+6I!#>hC6I!#^r=!#nq'52O3!u0$bQ56Q1G!#T/&?Q22f<!#n4:6I!u3&J!#>q7`i!#>q-!tW/g01ao!t5$L!#jV&U!#oZ,!$DO$f<g01cE!#>@$d[!#<|&!#>6&26Q27!$d8%!#cG$!#kN/U!$<\'!~8+4!$]T/=!$]T%S6K!#>j2M!t1<1U!sv0!sa5!#Yl%!yb/S6L!#Ul$!sx2f0!sp9!#;75!#;,-!#9xD!$m0'5iO3!#LkA!#:#,?Q1>f0Q20!u^&O3!#9f1O!sZ%5!sQ%!uY'6L!#ar%!#@D1!v[01I!wL:>!$az'!#@8$f9Q6Lf0O6!#:o%3r!wU$UO2g01f1S6M!}]96FQ6GO6O?!#tR@!#Fz,6N!|w&OQ6J!|z&6N!|z3O!|z,JO!#e&;!sr$!#Gn%6N!#Gn$6PQ6J!#e,'6OQ!#e,>Q2bfI!#e0/H!#e05H!$6:@!sY&S6Q!#cE,!}x$>!s\%!#eCr!t7%!#sc-S6R!#e%JH!#e%&6!$6l1!#bs-6SO2S6!#AY'!#bs46UO!#e%5!s<$!#e%56T!#e%O6SO1S6VO!#e%26V!wh+S6!$6l%!#e%66WO2S6X!u4>Y!t&2iQ6W!#e%;!sT$!#e%=6X!#e%J6W!#e%&6ZO!#e%26ZQ!uj$!#e%56!#Mm22A!{=8!y/$f0O3Q6O!z10!sg-!#:H1L!sQ3!#:H7L!$&;$6\Q5LQ2bQ5LQ1Lg01g3S6]g01h6S6^Q!$&8%2Q1C!~I%_Q1AQ6_!$VA+!s2$!}^&`O2Q1PO2O1!#;&7P!#;&%a!#;&0U!#;&$hVS6!$Ub'!u<$P!#;,/i\S6cQ1LQ6`g01k2!#r{+6c!#r{%lHO<!#r{C5wO1S6d!#4l+e!#4l%f!ts$O!ts&g!#4w&e!#4w2f!#4w+gO!#4w<e!#4w,e!v?&hQ6a!#4w+f!#4wBQ2bf!$ac-`fI!#4z5I!#4z@!sY+!#qi%6iQ2tQ6]Q!xM%!x@1O3!x1-!#5;o!tE%!#s0-S6j!#50BI!#50'k!#50=kO2S6l!~z>m!#507m!#509l!#50PkO1S6n!#504n!wv+S6o!#50=oO2S6p!u4>q!#504o!#50<q!#50Ap!#50Ko!#50'r!#504rQ!uj$!#506s!#CP74FQ6^!y{$PO2S6t!#QO%!#5K8iQ2t!#5K$f!#5K0s!#5K96R!sQ3!#5K7Q!#5K%uQ6R!t7$RQ1Q!{r6!#_]1!$s%-S6v!#5P+6v!~7&w!#5P@h!#3[%x!#7i1Q3wQ!#5K,6RQ6h!#5K/m^S6y!tr$wg01o4!#5K,y!#5K$20J!#5K@1Q!#5C-z!#5C%{!tf$f!tf&|!#5C&z!#5C2{!#5C+|!#5C=z!#5C,z!v2&}Q6x!#5C+{!#5CEQ2bfK!#5F/J!|N%~O!#5I0J!$G8&70O!#5L8!s_%71O3!#B7372Q2x!xc6!xG$!#5Wy!tB%2|O3S7!#CV'S74!#5O:J!#5O&75!#5O<75O2S76!#3A<77!#5O6!s<$!#5O576!#5OO75O1S78!#5O378!x#,79!#5O<79O2S7!$yP=7;!#5O379!#5O;!sT$!#5O=7:!#5OJ79!#5O&7<!#5O37<Q!uj$!#5O57=!#5O<g021`S7>!$vx$7?!#5\$7@!#5\>!yJ$!#5\${!zF0!t7-!#5\1j!sQ3!#5\06\Q6jQ2bQ6jQ1Lg022>S7AQ1@!s7%!$Aw5!#5[-\!#5[,7B!#Vc+7B!~O%7CO!#X+:}!#3n$7!$7}06sQ3wg023CS7E!#5[+jQ6}!#5[-24KS7FQ1LQ1LQ7Cg025a!#5^+7F!#5^%77!$WUI!#D:,!%;`'7GO1S7HO1S7IO1S7!$%~+7!%-m%7L!u@${!u@&M!#60%7K!#6017L!#60'7M!#60<7!$vH,7!$vH%7NQ7!$8M+7L!#60HQ2bfL!#63/K!}2%OO!#630K!#63'PO!#638!s_&QO!#633!#4l+RQ2tQ!yK%!s2$!yK2!y/$O3O2S7SO!#S/l!tE%!#63$T!#63&S7U!#662K!#66'V!#66=VO2S7W!#4$=X!#667X!#669W!#66PVO1S7Y!#664Y!x&-Z!#66=ZO2S7[!u4>\!#664Z!#66<\!#66A[!#66KZ!#66']!#664]Q7Y!#669^!#Ri2v!#5f8!z9&f0Q!yr%Q7!%=L0!so4!tL$g028MS7_Q4FQ3>Q2uQ3RO2Q4GO2O1!#6y:R!#EW&!t1=!#6y074!sQ3!#6y1uQ74!t%$4Q1Q!|O'4Q1Q!#6t42[O1S7`!#6`,`!#3#%a!#6`:7N!#4F%b!#8x1Q3wQ!#6[,74Q7N!#6[/9LS7cQ1Q!td$ag02:b!#6[,!#S`%2<8!$VrB!#61-d!#61%e!ti$!%#A%7f!#61&d!#612e!#61+f!#61=d!#61,d!v0&gQ7b!#61+e!#61KQ2bfM!#64/L!}0%hO!#640L!#64'iO!#648!s_&jO!#64;!#4j+kQ2x!xk'kQ2x!#6<2`!#6<'l!#6<j!tB%!#6-$m!#6-2L!#6-'nO2S7oO3S7p!#649!sH$q!#3~=r!#647r!#649q!#64PnO1S7s!#644s!x&-t!#64=!zA$u!u4>v!#644t!#64<v!#64Au!#64Kt!#64'w!#644wQ!uj$!#646x!#642|!#4y8!z1&f0Q!yj%Q7e!#3&0x!#F57!#6/$20Q2{Q7`!#6/Ck!#F&&!t+=!#6/1U!sQ3!#6/04sQ7U!t%$UQ1Gg02=NS7y!|G$U!$VC$!s1%1G!#5j;g!#4#%!$6E07^!#EL$>QS7{!#5o+UQ7g!#5o/?WS7|Q1G!$u~$g02@m!#5o,|!#5o%BC!$VNE!#E&$}!#5w+~!#5w$80!tv$e!tv%81!#5w&~!#5w180!#5w'81!#5w=~!#5w,~!#5w$82Q7z!#5w'80!#5wNQ2bfN!#5z/M!|v$83O!#5z0M!#5z&8!#R%&!#5z2!s_&5O!#5zC!#4['86Q2PQ!xa%86!$WP$!s1&PO2S87!#5wg!t4%!#5i-M!#5i&88O2S89O3S8:!#5i8!sH%!%6,=8<O2S8=O3S8>!#5o28!%6398!%63P88O1S8?!#5o38?!ww-@!#5o<8!ua$A!u:>B!#5o38@!#5o;!sT$!#5o=8A!#5oJ8@!#5o&8C!#5o38CQ!uj$!#5o58D!#4~17j!{[8!yv'f0Q!yb%Q8!yc1!so4!#qY9!zg+85!%Ch%!soC7o!so=f0!sg@!#6C1p!sQ3!#6C1KQ7pQ2bQ7pQ4Jg02CYS8EQ1@Q7p!#UG$!s1&!#6C;82!#4K%F!#7}1!#6C$D]S8G!#6C+pQ82!#6C/EdS8HQ4JQ1L!#6C$G:!#6C+8H!#6C%HP!#E4C!#6;+8I!#6;%J!tn$0!tn&K!#6;%8I!#6;2J!#6;+K!#6;<!s}$!#6;%8I!#6;%LQ8F!#6;+J!#6;QQ2bfO!#6>/N!}E%MO!#6>0N!#6>'NO!#6>8!s_&OO!#6>K!#5,2N!#5,'PO2S8QO3S8RQ2hQ!x~%8!#Tz%!s1&!sJ$!#Toe!t1%!#3|5!t/$!$#t=8UO2S8VO3S8W!#683U!vK%XO3S8Y!#6>3!$$$P8PO1S8Z!#6>4Z!ww-[!#6>=[O2S8\!u@>]!#6>4[!#6><]!#6>A\!#6>K[!#6>'^!#6>4^Q!uj$!#6>6_!#4\13!%M}7!xI&8Ef0Q!y@%Q8!$9s0!so489!so@Q3!$^r$8`!srG=!sr=!#6A$!sg<!#6A08>!sQ3!#6A38>!t%$>!#6A$IfS8a!|6$>Q3n!|A&>Q4J!#6A;!#R_%8!#TJ08D!#6A$JiS8c!#6A'8>Q8L!#6A/KoS8dQ4JQ3n!tO%ME!#6A,d!#6A%N[!#d+F1Q7HO1S8eO1S8f!#6Q+!%m8%8h!t~$J!t~&i!#6Q&g!#6Q2h!#6Q+i!#6Q=g!#6Q,!%Gz%8jQ8!#T_+8h!#6QTQ2bfP!#6T/O!}[%kO!#6T0O!#6T'lO!#6T8!s_&mO!#6T[O!#6T'nO2S8o!t//!#3+/!sE$!#}|=8qO2S8rO3S8s!{u$!yy%s!$F]$!s1%2hO2S8t!#7<a!t-%!#3z/!tJ$uO2S8vO3S8w!#6Q3p!#6Q6S8xO2O3S8y!#6W8nO1S8z!#6W4z!wz-{!#6W={O2S8|!vQ>}!#6W4{!#6W<}!#6WA|!#6WK{!#6W'~!#6W4~Q!uj$!#6W590!#So2@fO!$^H$9!#6a9!xy&f0Q!xe%Q8h!xf0!sy48V!so@Q1@fP!tA$!#F$&!svB5B!tgDr!tgIX!so=!#7V$!sg<!#7V1Y!sQ3!#7V06uQ8Y!t%$YQ1Qg02P1S9!|P%Y!#V6'!sB$!#7V;j!#5V$93!#981!#7V$Q4S94!#7V+YQ8j!#7V/R:S95Q1QQ4J!tO%SP!#7V+95!#7V%Tf!#FqB!#7F,96!#7F$97!tn$!$+|%98!#7F%96!#7F197!#7F'98!#7F<!s}$!#7F%96!#7F$99Q93!#7F'97!#7FWQ2bf!%sC-`fPO!$9n4P!$9n@!sY+!#7@XP!#7@&9!%cv=9:O2S9!#To=9!%cv7!s<$2S9=O3S9>Q2xQ!yx%9>!#WM'!s=$O2S9?O!#7U]!t'%!u-/9!#UtCS9@!#7-/9:O1S9!%bV%!#7-,9A!w_+S9B!#5?0!vB0BO2S9C!vB>D!t&2iQ9B!#7-;!sT$!t}'!#7-59C!#7-J9B!#7-&9E!y\+!#7-&9EQ!uj$!s>$!#7-1F!#4J2!#sv8!xH'f0Q!x4%Q97!#4R0!so334!so@Q9=!#6u%!soC!u=$g02V<S9GQ8uQ3!$Y6$!t+<f0!s|D>Q8xQ!%-K6!y{&I!sh>!%-K28y!sQ3!#G[4yQ2bQ8yQ4J!$;g9!&&BR!&8,'!s$=S9H!$<K+9H!#5%%IO!$<K>99!#6M%!#I|090!$<K18yQ99!#88/VZS9KQ4JQ9Ig02X0!#85,K!#85%YF!$JpE8eO1S9L!u;,!&@v%9N!tn$7!tn&O!#8=&M!#8=2N!#8=+OO!#8=<M!#8=,M!v:&PQ9!$Xi+9N!#8=ZQ2bfR!#8@/Q!#3_$QO!#8C0Q!#Hc&9RO!#8F8!s_&SO!#8I[Q!#8I'TO2S9UO!#8L:!sE$!%f>=9WO2S9XO!#8O4W!u:%YO!#f=39V!#GR79ZO2S9[O3S9\Q2h!{y6!zy$!$>}d!t,%!#8W$]!#8W0TO1S9^O2S9_O3S9`!#8]0^!w|-a!#8]=aO2S9b!vS>c!#8]4a!#8]<c!#8]Ab!#8]Ka!#8]'d!#8]4dQ9^!#8]9e!#6{6!$K6%7>Q11Q2~O1S9fO1!$<e$9g!$<e>!wG$!#76$!%jy0!t7-!#6L09@!sQ3!#6L1sQ9@!t%$@Q1G!#oy%!s2$!#?R%@!#FL=9!$Y+%9!#H-1FQ3wQ!#uW,9@Q9!$Y#/2Z\S9iQ1G!s%$Qg02\!$Y&,9i!#58%]H!#FGB!#50-j!#50%k!ti$!$-3%9l!#50&j!#502k!#50+l!#50=j!#50,j!#50%mQ9h!#50+k!#50]Q2bfS!#53/R!|5%nO!#530R!#53'oO!#538!s_&pO!#53[R!#53'qO2S9rO!#53:!sE$s!}^>!wA$uO!#534t!u:%!tc&!}D0s!#ET8S9wO!#EW,xQ!#w`'!s2$!ze&x!#G9%yO!#G9W!s}%!#4}+qO1S9zO2S9{O3S9|!#4}0z!wn-}O2S9~O!#5$:}O2S:0!vH=:1!#5$4}!#5$;!sT$!#5$=:0!#5$K}!#5$&:2!#5$3:2Q9!#Vg9:3!#5$19U!#4X8!wn&f0Q!wZ%Q9k!w[0!so5[!so@Q9r!#F_&!soB!wn,TQ9!#6J=x!#uh&!sw<S:4!tk'_Q:4!#6Y2`!s`3!#6Y03oQ9`!t8$`Q3m!zr'`!#6Y+`Q3m!#6Y;m!#4n$:5!#861!#6Y2`Q9m!#6Y/^^S:6!&??&mg02`!$Z8,:6!#6Y%aJ!%|/K7GO1S:7O1S:8O1S:9!#6q'::!#6q$:;!u%$k!u%&<!#6q%::!#6q1:;!#6q':<!#6q<!s}$!#6q%::!#6q$:=Q:5!#6q':;!#6q`Q2bfT!#6t/S!#VC5S!#VC@S!#VC`S!#6k&:>!tH1!#3F-:>O2S:!&9,=:@!sc1!#3-%!&8m'!#6b0:?!#tnO:>O1S:AO2S:BO3S:CQ2d!{-&:C!#6z'!s=$O2S:DO!#6zT!sz%!v6+:A!wS+S:EO2O3S:F!#6Y8:EO2S:G!v9>HO!#6Y2:E!#6Y<H!#6YAG!#6YJ:E!#6Y'IO!#6Y3IQ:!#V:9:J!#5h2!$bv8!wM'f0Q!w9%Q:;!#4o0!so4n!so@Q:B!#6Y%!soD~!so=f0!sg?g02b`Q9qp-0p-!%=0/Q66!%<P/69O2S:KQ6=O3S:LQ!%<<0!%<9N!%:@:g02cmS:M!sE7f4O6!%Ci+!t%R!%=1Fo!%<:&:NQ!tQ:5!tQ1!s{F!&w}&S:O!%<<Ji2A4__p!&NJ$Ai2B4__p!sH%BS:P!wn0!%BZ&f0O2S:Q!&x?$!s:'2O2S:Rf4O!&~W$UQ6CO2S:S!%<g:!s+$A!s+$BS:Tf0Q2X!&kl%SO!&j1$Q2@!s5&fBfC!%2D%5!tC-Q9z!t=%9zQ9qO2O2!#=21:F!zI3!#=206\Q:F!zy$FQ1L!$,~%!s2$!#5&%F!#=2=:=!#;/%U!{S2Q3wQ!$3y,:FQ:=!#=2/dQS:V!$ad%3mg02eg!#=2,V!#=2%g=!#LeB!#<r-!%V2%:X!ti$;!ti&Y!#<r&!%V@2:X!#<r+YO!#<r<!%fW,:!%fW%:ZQ:U!#<r+X!#<rcQ2bfV!#<u/U!#8H$[O!#<x0U!#Lk&:\O!#<{8!s_&]O!#<~[U!#<~'^O2S:_O!#=%:!sE$`!#9n=aO2S:bO!#=+4a!u:%cO!#=/4`!#Lk9:dO!#=29^O1S:eO2S:fO!#kD0:e!vi-gO2S:hO3S:iQ2t!{P'i!$6P':i!#=T%j!#=TR!sw%!v?6!tA$k!v?>lO2S:mO3S:n!#=50g!#=5%S:oO3S:p!#=;3l!#=;Ak!#=;Kg!#=;'q!#=;4qQ:e!#=;9r!#k^2!#|M8!w4'f0Q!vx%Q:!%o}0!so4!x,+3G!zP&T!zP+sO1S:tQ2`fT!xD%uO2S:v!tH?`!tAL!x&0!t#$w!x&>xO2S:y!tH=!#>E$!tG<!#7M0!~|C!s%5fU!#36/!v,&zO!#360T!#36'{O!#368!s_&!~v$!#36R:sO2S:!&7y/!vb0!sE$~!vb=;0O2S;1O!#3#3;0!u'$;!#I06~!#3#9;!$RO%!#3#0:tO2S;!u+$dQ:vO3S;5Q2tQ:yO3S;6!wg3!#Qo3;6Q2bQ;6Q3m!&JS%!s2$!#91$!&JS'!%;o'!s2$!#8s$;7!#;};Z!#::$;8!#3jI;6!~|1u!#I3<x!~vBw!~vLu!~v';9!~v4;9!vw$!~v6Q3wQ!&QM,;6Q:Z!#>8/hSS;:Q3mQ3mQ;7g02i!&1x,;:!#>8%k!&1xF:8O1S;;!#>@';<!#>@$;=!w+$X!w+&>!#>@%;<!#>@1;=!#>@';>!#>@<!s}$!#>@%;<!xK&?Q;8!#>@';=!#>@fQ2bfW!~30V!}R$;@O!~31V!~3';AO!~39!s_&BO!#>C[V!#6q&;CO2S;DO!~B:!sE%E!~B>FO2S;GO!~B5F!u:%HO!~B4;E!~B;IO!#>C8;CO1S;JO2S;KO!#>C0;J!vi-LO2S;MO3!#=G8!sE%!&3X=;OO2S;PO3S;QQ2d!~p'QQ2d!~p7O3O2S;R!#?6O;!&}g0;L!#>H&;SO3S;T!~P3;!&}Q$;UO3S;V!~V;;N!~VK;L!~V+W!~V5WQ;J!#>N8;X!#<B1:!$De8!vW'f0Q!v8%Q;=!v90!so5o!so=f0!sg@!#Lz1p!sQ3!#Lz4pQ2bQ:pQ1L!$Cd%:p!$J_'!s=$!#7{:;?!#3u%Y!#>01Q3wQ!$JZ,:pQ;?!#5h/lUS;Z!%x_&Lg02m!&`7,;Z!#5h%o!&`7A1Q!#5`-[!#5`%\!ti$!#Ne%;]!#5`&[!#5`2\!#5`+]!#5`=[!#5`,[!#5`%^Q;Y!#5`+\!#5`iQ2bfX!#5c/W!}x%!#KU/2ifW!#5c'`O!#5c8!s_&aO!#5c[W!#5c'bO2S;cO!#5c:!sE$d!#3F=eO2S;fO!#5c4e!u:%gO!#5c4d!#5c:!${L%!#5c4bO1S;iO2S;jO!#5c1i!vi-kO2S;lO!#5c:!sE$m!uC>nO2S;o!t00iQ;k!#4_'pO3S;qQ2t!|Y&;q!$M?'!s=$O2S;r!#5sL!sq%!vT0n!t7%sO3S;t!#5R&S;u!#5U3m!#5UKk!#5U'v!#5U4vQ;i!#5U9w!#Jq2@fW!$JV$;x!#4n8!v8&f0Q!u|%Q;\!#4v0!sy3;P!so@Q1@fX!$JV-!svC!$JV9!tg/o!tgIU!so=!#7H$!sg<!#7H0;V!sQ3!#7H04KQ;V!t%$VQ4J!#<m&V!$JQ$!#<m/t!#H_,t!#4X%y!#7b;^!#5w%!$y{0;X!#FL2VQ;^!#7b-30WS;{!&QF%;yg031!$yv,;{!#7b$33C!$[>H:7O1S;|O1S;!$ji+;!$y~%<0!ty$\!ty%<!$y~&;!$y~2<!$y~+<!$y~=;!$y~,;!$y~%<2Q;!$y~+<0!#7rlQ2bfY!#7u/XO1O2S<!$zD2X!#7u&<!$zD:!s_&!$zDM!#7u2X!#7u&<6O2S<7O!#7u9!sE%!&_T=<9O2S<:O!#7u3<9!u:%;O!#7u3<!&_Z9S<<O!#7u8<6O1S<=O2S<>O!#7u0<=!vi-?O2S<@O!#7u9!sE%!$y9=<BO2S<C!t00iQ<?!#7u&<DO!#P}3!sZ%EO2S<FO3S<GQ!&vZ'!s2$!}L7O3O2S<H!#8FI!sy%3ZO3S<I!uP3<!$zF7S<JO2O3S<K!#8'2<?!#8'&<L!#8'3<LQ<!'1Y9<M!#^&2E!|%8!uv'f0Q!uW%Q<!uX1!so4!tl,D!'HG%3!#S^$2!t/=f0!t#@!#6P1u!sQ3!#Fr3;uQ2bQ;uQ1L!$S%%!s2$!#=?%u!$jS=<!$yn%<!#UY0;wQ3wQ!$Yv,;uQ<!$yi/34YS<O!#ln%4Jg035o!#66+<O!#66%7E!#FrC!#5~+<!'VE%<Q!ti$!$yi%<R!#5~%<P!#5~2Q!#5~+R!#5~<<!'vG';!sj$dO3S<SQ<N!#5~+Q!#5~oQ2bfZ!#6%/Y!~>%TO!#6%0Y!#6%'UO!#6%8!s_&VO!#6%[Y!#6%'WO2S<!$H4/!#3d/!sE$Y!#3d=ZO2S<!#o5/!#3I%!'ux$<\O!#6%4Y!#6%:]O!#6%9WO1S<^O2S<_O!#6%1^!vi-`O2S<aO!#6%:!sE$!$Gd=<cO2S<dO!#6%1`!#3b%eO2S<fO!#6+4c!ua%g!u4&ZO3S<hQ2t!},&!s2$O!s1+hO2S<i!#5~F!sk%!vY0!$H`7S<jO2S<kO3S<l!#5s3`!#5s'mO2S<nO3S<o!#5y0mQ<!$Ho9<p!#501<F!#4p8!uf&f0Q!uR%Q<Q!#4x0!so33Z!so@Q<g!#Fm%!soC!u=%9GQ<EQ3Y!#6b<h!#F4&!swA>Q<JQ!$ZI6!wT&I!sh>!$ZI2<K!sQ3!#7L3<K!t&$KQ1L!$3@%<K!#hW$!s1%!#W@<<S!#5a%q!#9%1!$;H1<KQ<S!#7L/8[S<r!#}9$Q1Lg03:1!#7L,r!#7L%;G!#f&E;|O1S<s!#7T+!#>I$S<u!tq$Q!tq&!&T^&<t!#7T2!&T^+<v!#7T=t!#7T,!#In%<wQ<q!#7T+u!#7TrQ2bf[!#7W/Z!#3l$xO!#7W0Z!#7W'yO!#7W8!s_&zO!#7W[Z!#7W'{O2S<|O!#7W:!sE$}!#5:=~O2S=0O!#7W4~!u:$=!tS&!#3|/}!#7W9=2O!#7W9{O1S=3O2S=!#qZ%!uC+=3!vi,=5O2S=6O!#7W9!sE%7!uC==8O2S=9!t00iQ=5!#FZ&=:O!#7T3=8!sA%;O!#7T'!tL3=7!#VU8S=<O3S==Q2t!}b&==!#gI$!s1&tO2S=>!#8%C!sh%!#7K-=5!#7K&=?O2S=@O3S=A!#7K/=?Q=3!u1%BO3S=C!#7Q2=!%@82<!&,z8!u6'f0Q!tz%Q<!'`D0!so5k!so@Q=:!#7Q&!soB!xs+<eQ<j!#7Q;!t#$!#7Q$!sw;S=!&]b&<nQ=E!#6v2o!s`3!#6v04sQ<oQ2bQ<oQ1Gg03<]S=FQ1@!s7$!#GI%!sB$!#6{;w!#50$=G!#8X1Q3wg03=_!#6}+oQ<w!#6}/>dS=H!&I,&Gg03@!%B6,=!%B6%3A!%B6C!#6u,=!%B6%=J!tk$u!tk&!%B6&=!%B62=!%B6+=!%B6==!%B6,=!%B6%=LQ=G!#6u'=J!#6uuQ2bf\!#6x/[O!$KD4[!$KD@!sY+!#6oX[!#6o&=!'$9==MO2S=!#s_==!'$97=!'$99=!'$9P=MO1S=!'$94=P!vQ+S=!'$9==QO2S=!'$9==S!t&2iQ=!'$9<=!s>+!#6T9!'$9K=!'$9'=TO2S=UO3S=VQ2PQ!}[%=V!#Gw'!s=$O2S=WO!#6t?!se%!#6K+TQ=!'$~9=!#tV2=!'7Y8!t_'f0Q!tK%Q=!$ts0!so54!so@Q=U!#6E%!soDB!so=f0!sg@!#5~0=C!sQ3!s@,g03BfS=YQ=L!&D8&1!&D8&=ZQ1AQ=Z!#4=/!s+08!#4I&!#4Q+!#sk&=ZQ=!#sk%=\!#:o$]!#841!#6C$Ch!#6C'=CQ=!%B8/3E1S=^Q=\g03FG!#6=,^!#6=%G]O;!#6=-2NQ=YQ=JQ4tQ!u5+!tb$!&X,$S=_!#6'%2!$x122!$x1+=_O!#6';2!$x1,2!$x1$Q=]!#6$'2N!#6$y]!#6$/\!#6$5\!#6$@\!#6$`\!#6$'`O!#6$<`O2S=a!#3r=bO!#6$6b!#6$9a!#6$P`O1S=!$ur20Q=c!vQ+S=dO!#6$<dO2S=e!u4>fO!#6$3d!#6$<f!#6$Ae!#6$Kd!#6$'g!xN+!#5;'gQ=!$x0%S=h!#5r9=h!#5W1!#31&g03I3!}2$XO2Q=_!&\<+O7Q=FQ=@Q=4!|y$J7!#Es'6Q1@Q=A!$^9$5lf[!'#&3tQ=@!'#A5tQ=<!s=6!v>$4S=i!sW7;!'$17=:!t,99!sT96!'%O7=4!t[9EO4S=j!s@4xQ=2!sW8=1!s=9!'&<6PQ<|!s=6!}'$4S=k!uK631O4S=l!sZ62|O4S=m!sZ62vO4S=n!tM62AO4S=o!t~6<z!tg,!'+\6<y!v{8<xO4Q!'+T&!s$IS=p!wF%!'+u2=4!{0$6!yy,t!yy'=p!ym%!sY4@!sY+=K!z}0!~_+<eQ!#_?3!~6'!}%%2g03K7Q<`Q3YQ:PQ:Tf0!+E7%Z!$Z+&1TQ=3Q<{O2!s='=3f7fH!$Z7&!#9O%3>Q1ZQ2iQ1BQ9fO1S=q!}r&!%|U$4O6Q7yQ<fQ<k!tF$LGS=s!#MB'!uo$<l!uo+Z!xK6<k!wO+!|B8<g!wo9f!|B8<d!sT9a!z|9_!tJ,!|17<]!{r8<\!s=9[!t39X!t3,!{x'!{g+!{V+!{E+!{49V!{4BU!um9T!{4RS=t!wZ%!zW3<k!{2/<l!#VB$!xA$=t!wV%!sY4f!sY+<v!{209G!#9L%!{/&!#xY1!#97&000O2Q3Y!yo$MHS=u!#ve$!yo$92Q<FQ3Z!sC$NVS=v!#d{'!tq%I!#xC$5lfY!vx'!yu8F!vX9D!yu9C!sT9@!xh9>!yuB!#968<;!s=9:!t397!yuf5!yuB4!um93!yuPS=w!#;e$!y@33Z!ys0I!#36'YQ=w!wk%!ys4F!ys,R!ys04LQ3EQ3t!y/$OWS=xQ3DQ3t!'DE`!$k[%kQ1>!#{^$!'DHBTQ1U!sP$!'D;+!uU%;t!zW+X!vr4tQ;s!w18;p!zN8;o!sT9l!yA8;j!zNA;h!z78;g!s=9f!t39c!zNe;a!zNA;`!um9_!zNN!zI$E!zI4E!yn,1!yn08aQ5BQ;P!yn$PYS=y!$Kz'6Q;xQ6EfW!'+U&;T!{%+W!tv7S!x;9P!uL9M!w-9K!x;BI!w|9H!s=9G!t39D!x;fB!x;BA!um9@!x;LS=z!v^%!x<3;P!#3_-;T!'13'WQ=z!'13,;]!#3I2:h!&HE$=xQ:gQ3R!#3DmRO2S={!#3GIR!#3G4:n!#<k'V!vV4tQ:m!vm8:!~:7PQ:f!y\A:!#B-6hQ:c!s=9b!t39_!y\e:]!y\A:\!um9[!y\J!vB%!yW3:h!yW+;>!~m1EQ31Q:v!~m$QZS=|!$k2$!'Av}!yV&0O2S=}!'B%G=}!'B%S30O2Q1VQ30!'B%1S=~!%##0!%'u<!'Ap'6:O1S>0O1S>1O1O2!sL0>0O2S>2Q6<!wF$6>O2!su9>!s`-;Q:L!sU,!%+q'!%+s-_!ti$!s+%!wB%f2!'Io%3O2O4f1!sD24!sD&4O2O4O4!%,Z[!'@tDm!'6`&n!vE$ZO2S>3!+}n&NO2S>4!'6v'!%-0[:N!tWBo!yc,2_O2S>5!tAd!%-s86O6!tYA>3Q1mQ!tN|7!tND4!'^7+2WO2S>6!tY6!tB:OQ6AO7S>!'F,%!%0qJC4__x!s4%Ci2D4__x4!s4$D!s+$A!s+$B!|y61SQ:QQ1T!'<X$3!,$U&!s>$RQ1Tf2!+sB%Q1Sf6Q1Tf5!s7-8Q1Vf5!u\$O!~M-20f4f5O2S>8!~V%>8!~V&!'GQ7!%1n6C!s+$D!%1z-f0Q2V!t0'!%'O%Q!%&n'Q!%$X$Q:ef2fCfDfEO:!#;%%!'G0%;5!#;%'U!#7{6v!#@;84!#:j@;3!#A18!#^F8;1!#:j8}!#:je|!#:jA{!#:j8z!#:jGS>9!vC%!#:k3v!#AD/5!#Ez'UQ>9!#`&$!#G531O2O2S>:!s\$:Y!#;I-i2E3Hc!{J%EQ7yQ9{Q9nO2Q=s!%Rm-!t<%9|!x@+S!vt69{!x%A9w!wj89v!s=9u!x%89r!x%e9p!x%A9!#NO89n!x%FS>;!sR%!wL39n!x#/9|!#hz'SQ>;!v]%!sY4{!sY+:<!#b#89T!#Yv%!%gi,!#b#4R\Q9TQ33!#b#'!%=0'R!%=00RO1fAfB!#aw7=!'1\$!#ad%9UQ9[!y>&!%T=%!uO%]!&b@$5lfR!x{@[!xd9Y!s=9X!x{9U!x{fS!x{BR!x{9Q!x{DS>!u`&!xF4[!xy0]!xy+RQ>!uN&!sY4U!sY+9l!xy06]Q9gO1g03SjS>=!s3$O6Q9O!#`<>!&8d2!#`<13O2Q=u!&7%$!#`7&8vQ34O2Q=v!%yR'!u5$8w!x_+P!v]68!~<98r!x?88o!x?e8m!x?A8!#YN6dQ8k!x?@S>>!#oz$!#6\3!#m7/8w!#[_'PQ>>!ux%!sY38!#7j+98!#WF58VO2Q!#WA$8!'RE$91Q6EfO!#WA&8W!t4+O!uX7V!v{9Q!v{fO!v{BN!v{9M!v{>S>?!u+%!vF4V!vy0W!#UP'OQ>?!#UP,8i!#O<589O2Q!#O7$88Q=~Q!#LZ7>!#K[&:K!#L2/6?!%QIh!#JmF!#Gae!#JLEuQ!#G>6!#Fw$!'e|N!#F?,_!#F9-Vf2!#Eo,:SQ6D!#EV3!'e{,!#9g%NO1f=f>!$-W%!#Dj'8:!#5j'N!{079!{0f!#jMA8!#jM88!#jM<S>@!tk%!{-49!{-0:!#C:'NQ>@!#C:+!#C#%8!#y&07yQ7jQ2A!#<Z$!&v=,!st%7m!vH+M!v1c7j!v1A7i!v187h!v1:S>AQ2PQ2A!v/32A!v//7m!#4|'MQ>A!tX%!sY37j!sY+8!#fR07AQ2|Q7`O2g03Tk!&sB&!t&&T!#:<'L!v4[Q!v4B!#fp87O!v48!$%[$!v/4|!uT+7f!uT4vQ7?!uT$UnQ2uQ7?Q3!$gm&20!s5%!#By'1@Q73!yw+K!uaR1!uaB!+0+86~!ua6!$'z$!u_4!#;A+7M!#@V27@O1Q>=!s-$O6Q6|!sG36t!sG%6t!sG%g!#G;6?Q22f=O2O2f8O6Q6J!sK/O7O7Q5Vg03W5fF!#TL&!'k6=!#8>R!#Wl93!%a1/6@!#6rGAS>B!tq'SQ:Qf1O2Q6B!#6M3AS>Cf0Q1VfGQ1ZO2fGfCO!'~R$!'u?%CQ5!+cx$g03XCQ4~!+d,$!yE$54!}5+GQ5rQ2hQ50!w~350!w~+5I!w<03rQ5B!#D|&O2Q6MQ!+To/6Q5@Q6EfF!#@K&4g!#=^'F!yz64!#t@6dQ4c!yz+!#>8,4{!#lb24r!uQ$Q=xfDQ2l!#lal!vO$!#l^G2l!#l^145!+:l&47!#7T%tfE!u[76!u[&Q2P!uY+a!uY1Hg03YIfCQ>BQ!xe'D!xe%Df@!xe03pQ4D!~{$g03ZWfC!#ojguQ!#o_EV!#o_9fD!uw$fBO6Q42!y_1dQ3iQ3j!$k-&bQ1!$F#%f0Q2a!$Jj+4Q1>Q3aQ3>Q2iQ20Q3>Q36!$A/&:Q=q!$@w3O2S>DQ!,EI'>!%s5$!$Ab/>EO2Q=r!sa6Q>DO2S>F!}>$?Q1<Q4YQ1I!$jZ'!t_&H!sF1!$@\&!tt'f0Q!+}w'>G!tN6G!tN;f!}2%!t=2^!t=8f0!+|W%!sU+1y!vl%O2!vF$!#V-&3N!t;9g03[ZQ3K!}d$>Dg03\kQ36!}s%?!w_'!t<$>FO2O3eQ3hg03^4fBQ!+77%!#6Mm!+,JE!#FU,S>H!#FX+H!+6>G!#FM$Vf0!#F;,6BQ1Vf1!s8&!+6;0Q2@f3!+67+O6Q3gQ5lfC!~,4PQ3!#vH6tQ3_!s=9!#uS+!$4S73W!#5o73U!st9!#?|83L!s=6PQ3!$#N+!#ZL73!#}u6hQ3?!s=9<!t39!$4Se2q!#@0@2n!um82e!$;JQO3!#7'%b!#UF3b!#;P&g03_CS>I!,Lf%`!sV&!s7+]!x[%!s7,[!xU%!s7,X!vL$Z!s7,V!xW%!s7,Q!xQ%!s7,M!xK%!s7,J!xE%!s7,F!x?%!s7,B!t4$E!s7,@!xA%!s7,=!x;%!s7,8!x5%!s7,5!x/%!s7,2!#X\%!s7'!,Z{$31!s7,w!#Fi%!s7+s!#DA%!s7+!,_O%!s7,p!xQ%!s7,!,`>%!s7,f!xS%!s7'fC!xL%g03`J!s8$O2g03aRS>!v6$2UQ1|O3S>KO7Q>J!sc$!s9'L!s9&P!s9,MO7Q!s>%M!sC&t!sC,N!s9&x!s9,OO7Q!s>%O!s[+L!s'+O!st1K!sS+!s0,L!s0+N!sN&O4O4O4i2F3HhipB212Fi2G3Hlo!s3$Gi2H2Hb!s2$Hi2I3Eb0pB012Ii2J3H!s3&J!+Gp$n211100001012!#85%!sF$<i2K2!sR&K!sR'0!sR-12@000i2L1e!t9$Li2M4Had!,nC$Mi2N2Hl!s2$Ni2O2Ha!s2$Oi2P3R1!#6]$Pi2Q3R1!&#n$Qi2R3R1!t@%Ri2S1!sX%Si2T4regs!s4$To").
Qed.

  (* [comment removed for export] *)
  Lemma uhalves_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    0 <= a < two64 -> 0 <= len0 -> len0 <> 1 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a) /\ getr r 10 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
      /\ lkeeps ULH regs r.
  Proof.
    intros regs a R10 R11 R12 Ha Hl H1 Hadr.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split.
    - stepz F_adler32_z_x38 D_adler32_z_x38. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x3c D_adler32_z_x3c.
      stepz F_adler32_z_x40 D_adler32_z_x40.
      stepi F_adler32_z_x44 D_adler32_z_x44; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_adler32_z_x48 D_adler32_z_x48 ltac:(condZ).
      stepb_ft F_adler32_z_xa0 D_adler32_z_xa0 ltac:(condZ).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Ltac ck16 H := pose proof H as CK; unfold CK16 in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  (* [comment removed for export] *)
  Lemma ud16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 11 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R11 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x368 D_adler32_z_x368 ltac:(condZ). stepb_ft F_adler32_z_x36c D_adler32_z_x36c ltac:(condZ).
    stepb_ft F_adler32_z_x370 D_adler32_z_x370 ltac:(condZ). stepb_ft F_adler32_z_x374 D_adler32_z_x374 ltac:(condZ).
    stepb_ft F_adler32_z_x378 D_adler32_z_x378 ltac:(condZ). stepb_ft F_adler32_z_x37c D_adler32_z_x37c ltac:(condZ).
    stepb_ft F_adler32_z_x380 D_adler32_z_x380 ltac:(condZ). stepb_ft F_adler32_z_x384 D_adler32_z_x384 ltac:(condZ).
    stepb_ft F_adler32_z_x388 D_adler32_z_x388 ltac:(condZ). stepb_ft F_adler32_z_x38c D_adler32_z_x38c ltac:(condZ).
    stepb_ft F_adler32_z_x390 D_adler32_z_x390 ltac:(condZ). stepb_ft F_adler32_z_x394 D_adler32_z_x394 ltac:(condZ).
    stepb_ft F_adler32_z_x398 D_adler32_z_x398 ltac:(condZ). stepb_ft F_adler32_z_x39c D_adler32_z_x39c ltac:(condZ).
    stepb_ft F_adler32_z_x3a0 D_adler32_z_x3a0 ltac:(condZ). stepb_ft F_adler32_z_x3a4 D_adler32_z_x3a4 ltac:(condZ).
    apply mst_refl.
  Qed.

  (* [comment removed for export] *)
  Lemma ub16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 26 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R26 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x1c8 D_adler32_z_x1c8 ltac:(condZ). stepb_ft F_adler32_z_x1cc D_adler32_z_x1cc ltac:(condZ).
    stepb_ft F_adler32_z_x1d0 D_adler32_z_x1d0 ltac:(condZ). stepb_ft F_adler32_z_x1d4 D_adler32_z_x1d4 ltac:(condZ).
    stepb_ft F_adler32_z_x1d8 D_adler32_z_x1d8 ltac:(condZ). stepb_ft F_adler32_z_x1dc D_adler32_z_x1dc ltac:(condZ).
    stepb_ft F_adler32_z_x1e0 D_adler32_z_x1e0 ltac:(condZ). stepb_ft F_adler32_z_x1e4 D_adler32_z_x1e4 ltac:(condZ).
    stepb_ft F_adler32_z_x1e8 D_adler32_z_x1e8 ltac:(condZ). stepb_ft F_adler32_z_x1ec D_adler32_z_x1ec ltac:(condZ).
    stepb_ft F_adler32_z_x1f0 D_adler32_z_x1f0 ltac:(condZ). stepb_ft F_adler32_z_x1f4 D_adler32_z_x1f4 ltac:(condZ).
    stepb_ft F_adler32_z_x1f8 D_adler32_z_x1f8 ltac:(condZ). stepb_ft F_adler32_z_x1fc D_adler32_z_x1fc ltac:(condZ).
    stepb_ft F_adler32_z_x200 D_adler32_z_x200 ltac:(condZ). stepb_ft F_adler32_z_x204 D_adler32_z_x204 ltac:(condZ).
    apply mst_refl.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma ud16_seg0 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x3a8 D_adler32_z_x3a8 Hb0 Eb0.
      lbu_pl F_adler32_z_x3ac D_adler32_z_x3ac Hb1 Eb1.
      lbu_pl F_adler32_z_x3b0 D_adler32_z_x3b0 Hb2 Eb2.
      lbu_pl F_adler32_z_x3b4 D_adler32_z_x3b4 Hb3 Eb3.
      stepz F_adler32_z_x3b8 D_adler32_z_x3b8.
      stepz F_adler32_z_x3bc D_adler32_z_x3bc.
      stepz F_adler32_z_x3c0 D_adler32_z_x3c0.
      stepz F_adler32_z_x3c4 D_adler32_z_x3c4.
      stepz F_adler32_z_x3c8 D_adler32_z_x3c8.
      stepz F_adler32_z_x3cc D_adler32_z_x3cc.
      stepz F_adler32_z_x3d0 D_adler32_z_x3d0.
      lbu_pl F_adler32_z_x3d4 D_adler32_z_x3d4 Hb4 Eb4.
      lbu_pl F_adler32_z_x3d8 D_adler32_z_x3d8 Hb5 Eb5.
      lbu_pl F_adler32_z_x3dc D_adler32_z_x3dc Hb6 Eb6.
      lbu_pl F_adler32_z_x3e0 D_adler32_z_x3e0 Hb7 Eb7.
      stepz F_adler32_z_x3e4 D_adler32_z_x3e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg1 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x3e8 D_adler32_z_x3e8.
      stepz F_adler32_z_x3ec D_adler32_z_x3ec.
      stepz F_adler32_z_x3f0 D_adler32_z_x3f0.
      stepz F_adler32_z_x3f4 D_adler32_z_x3f4.
      stepz F_adler32_z_x3f8 D_adler32_z_x3f8.
      stepz F_adler32_z_x3fc D_adler32_z_x3fc.
      stepz F_adler32_z_x400 D_adler32_z_x400.
      lbu_pl F_adler32_z_x404 D_adler32_z_x404 Hb8 Eb8.
      lbu_pl F_adler32_z_x408 D_adler32_z_x408 Hb9 Eb9.
      lbu_pl F_adler32_z_x40c D_adler32_z_x40c Hb10 Eb10.
      lbu_pl F_adler32_z_x410 D_adler32_z_x410 Hb11 Eb11.
      stepz F_adler32_z_x414 D_adler32_z_x414.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg2 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x418 D_adler32_z_x418.
      stepz F_adler32_z_x41c D_adler32_z_x41c.
      stepz F_adler32_z_x420 D_adler32_z_x420.
      stepz F_adler32_z_x424 D_adler32_z_x424.
      stepz F_adler32_z_x428 D_adler32_z_x428.
      stepz F_adler32_z_x42c D_adler32_z_x42c.
      stepz F_adler32_z_x430 D_adler32_z_x430.
      lbu_pl F_adler32_z_x434 D_adler32_z_x434 Hb12 Eb12.
      lbu_pl F_adler32_z_x438 D_adler32_z_x438 Hb13 Eb13.
      lbu_pl F_adler32_z_x43c D_adler32_z_x43c Hb14 Eb14.
      lbu_pl F_adler32_z_x440 D_adler32_z_x440 Hb15 Eb15.
      stepz F_adler32_z_x444 D_adler32_z_x444.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg3 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x448 D_adler32_z_x448.
      stepz F_adler32_z_x44c D_adler32_z_x44c.
      stepz F_adler32_z_x450 D_adler32_z_x450.
      stepz F_adler32_z_x454 D_adler32_z_x454.
      stepz F_adler32_z_x458 D_adler32_z_x458.
      stepz F_adler32_z_x45c D_adler32_z_x45c.
      stepz F_adler32_z_x460 D_adler32_z_x460.
      stepz F_adler32_z_x464 D_adler32_z_x464.
      stepz F_adler32_z_x468 D_adler32_z_x468.
      stepz F_adler32_z_x46c D_adler32_z_x46c.
      stepz F_adler32_z_x470 D_adler32_z_x470.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg0 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RK Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x208 D_adler32_z_x208 Hb0 Eb0.
      lbu_pl F_adler32_z_x20c D_adler32_z_x20c Hb1 Eb1.
      lbu_pl F_adler32_z_x210 D_adler32_z_x210 Hb2 Eb2.
      lbu_pl F_adler32_z_x214 D_adler32_z_x214 Hb3 Eb3.
      stepz F_adler32_z_x218 D_adler32_z_x218.
      stepz F_adler32_z_x21c D_adler32_z_x21c.
      stepz F_adler32_z_x220 D_adler32_z_x220.
      stepz F_adler32_z_x224 D_adler32_z_x224.
      stepz F_adler32_z_x228 D_adler32_z_x228.
      stepz F_adler32_z_x22c D_adler32_z_x22c.
      stepz F_adler32_z_x230 D_adler32_z_x230.
      lbu_pl F_adler32_z_x234 D_adler32_z_x234 Hb4 Eb4.
      lbu_pl F_adler32_z_x238 D_adler32_z_x238 Hb5 Eb5.
      lbu_pl F_adler32_z_x23c D_adler32_z_x23c Hb6 Eb6.
      lbu_pl F_adler32_z_x240 D_adler32_z_x240 Hb7 Eb7.
      stepz F_adler32_z_x244 D_adler32_z_x244.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg1 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x248 D_adler32_z_x248.
      stepz F_adler32_z_x24c D_adler32_z_x24c.
      stepz F_adler32_z_x250 D_adler32_z_x250.
      stepz F_adler32_z_x254 D_adler32_z_x254.
      stepz F_adler32_z_x258 D_adler32_z_x258.
      stepz F_adler32_z_x25c D_adler32_z_x25c.
      stepz F_adler32_z_x260 D_adler32_z_x260.
      lbu_pl F_adler32_z_x264 D_adler32_z_x264 Hb8 Eb8.
      lbu_pl F_adler32_z_x268 D_adler32_z_x268 Hb9 Eb9.
      lbu_pl F_adler32_z_x26c D_adler32_z_x26c Hb10 Eb10.
      lbu_pl F_adler32_z_x270 D_adler32_z_x270 Hb11 Eb11.
      stepz F_adler32_z_x274 D_adler32_z_x274.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg2 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x278 D_adler32_z_x278.
      stepz F_adler32_z_x27c D_adler32_z_x27c.
      stepz F_adler32_z_x280 D_adler32_z_x280.
      stepz F_adler32_z_x284 D_adler32_z_x284.
      stepz F_adler32_z_x288 D_adler32_z_x288.
      stepz F_adler32_z_x28c D_adler32_z_x28c.
      stepz F_adler32_z_x290 D_adler32_z_x290.
      lbu_pl F_adler32_z_x294 D_adler32_z_x294 Hb12 Eb12.
      lbu_pl F_adler32_z_x298 D_adler32_z_x298 Hb13 Eb13.
      lbu_pl F_adler32_z_x29c D_adler32_z_x29c Hb14 Eb14.
      lbu_pl F_adler32_z_x2a0 D_adler32_z_x2a0 Hb15 Eb15.
      stepz F_adler32_z_x2a4 D_adler32_z_x2a4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg3 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x2a8 D_adler32_z_x2a8.
      stepz F_adler32_z_x2ac D_adler32_z_x2ac.
      stepz F_adler32_z_x2b0 D_adler32_z_x2b0.
      stepz F_adler32_z_x2b4 D_adler32_z_x2b4.
      stepz F_adler32_z_x2b8 D_adler32_z_x2b8.
      stepz F_adler32_z_x2bc D_adler32_z_x2bc.
      stepz F_adler32_z_x2c0 D_adler32_z_x2c0.
      stepz F_adler32_z_x2c4 D_adler32_z_x2c4.
      stepz F_adler32_z_x2c8 D_adler32_z_x2c8.
      stepz F_adler32_z_x2cc D_adler32_z_x2cc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma CKR_ULD : incl CKR ULD. Proof. incl_dec. Qed.
  Lemma CKR_ULB : incl CKR ULB. Proof. incl_dec. Qed.

  (* [comment removed for export] *)
  Lemma ud16_body : forall regs (A B p c : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c HCK RC R14 R13 RN Hp1 Hp2.
    destruct (ud16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ud16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ud16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ud16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ud16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & S4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma ub16_body : forall regs (A B p cnt : Z),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt HCK RC R14 R13 RK Hp1 Hp2.
    destruct (ub16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ub16_seg0 regs A B p cnt RC R14 R13 RK Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ub16_seg1 r1 _ _ p cnt C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ub16_seg2 r2 _ _ p cnt C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ub16_seg3 r3 _ _ p cnt C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma ud16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 21 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x478)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 22 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 21 = Z_to_bv 64 15
      /\ lkeeps ULD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest HCK RC R14 R13 RN R21 Hrest Hq Hfit.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; tauto); exact R21).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite S1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E21.
      + solve_ka.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; tauto); exact R21).
      pose proof (CK16_kept ULD regs r1 HCK K1 CKR_ULD) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest HCK1 C1 A1 B1 N1 E21 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & S2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + rewrite S2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma ub16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 27 = Z_to_bv 64 (two64 - Z.of_nat (S k)) ->
    (S k <= 347)%nat ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 26 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps ULB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n HCK RC R14 R13 RK Hk Hq Hfit.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite ucnt_O in N1.
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite (ucnt_S (S k)) in N1 by lia.
      pose proof (CK16_kept ULB regs r1 HCK K1 CKR_ULB) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      destruct (IH r1 ab q (n + 16)%nat HCK1 C1 A1 B1 N1 ltac:(lia) Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma usb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 12 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 10 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R12 R11 R10 R14 R13 Hq Hfit; unfold NEG in R12.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
        lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
        stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
        stepb_ft F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 10 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULS regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
          lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
          stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
          stepb_tk F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S12 S11 S10 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma utb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 10 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R10 R11 R12 R14 R13 Hq Hfit; unfold NEG in R10.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
        lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
        stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
        stepb_ft F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULT regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
          lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
          stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
          stepb_tk F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S10 S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma usmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps ULM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_adler32_z_xe8 D_adler32_z_xe8. stepz F_adler32_z_xec D_adler32_z_xec. step_auipc F_adler32_z_xf0 D_adler32_z_xf0. stepz F_adler32_z_xf4 D_adler32_z_xf4.
      stepz F_adler32_z_xf8 D_adler32_z_xf8.
      ld_amag F_adler32_z_xfc D_adler32_z_xfc.
      stepi F_adler32_z_x100 D_adler32_z_x100; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_adler32_z_x104 D_adler32_z_x104.
      stepz F_adler32_z_x108 D_adler32_z_x108. rewrite land_negflag.
      stepz F_adler32_z_x10c D_adler32_z_x10c. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_adler32_z_x110 D_adler32_z_x110 B.
      stepz F_adler32_z_x114 D_adler32_z_x114.
      srli_z F_adler32_z_x118 D_adler32_z_x118 (B - amag_t B).
      stepz F_adler32_z_x11c D_adler32_z_x11c.
      srli_z F_adler32_z_x120 D_adler32_z_x120 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x124 D_adler32_z_x124.
      stepz F_adler32_z_x128 D_adler32_z_x128.
      stepz F_adler32_z_x12c D_adler32_z_x12c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x130 D_adler32_z_x130.
      stepz F_adler32_z_x134 D_adler32_z_x134.
      stepz F_adler32_z_x138 D_adler32_z_x138.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma utmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - step_auipc F_adler32_z_x4a0 D_adler32_z_x4a0.
      ld_amag F_adler32_z_x4a4 D_adler32_z_x4a4.
      mulhu_z F_adler32_z_x4a8 D_adler32_z_x4a8 A.
      mulhu_z F_adler32_z_x4ac D_adler32_z_x4ac B.
      stepz F_adler32_z_x4b0 D_adler32_z_x4b0.
      srli_z F_adler32_z_x4b4 D_adler32_z_x4b4 (A - amag_t A).
      stepz F_adler32_z_x4b8 D_adler32_z_x4b8.
      stepz F_adler32_z_x4bc D_adler32_z_x4bc.
      srli_z F_adler32_z_x4c0 D_adler32_z_x4c0 (B - amag_t B).
      stepz F_adler32_z_x4c4 D_adler32_z_x4c4.
      stepz F_adler32_z_x4c8 D_adler32_z_x4c8. stepz F_adler32_z_x4cc D_adler32_z_x4cc.
      srli_z F_adler32_z_x4d0 D_adler32_z_x4d0 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_adler32_z_x4d4 D_adler32_z_x4d4 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x4d8 D_adler32_z_x4d8. stepz F_adler32_z_x4dc D_adler32_z_x4dc.
      stepz F_adler32_z_x4e0 D_adler32_z_x4e0. rewrite (amag_mod A HA).
      stepz F_adler32_z_x4e4 D_adler32_z_x4e4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma ucomb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_adler32_z_x4e8 D_adler32_z_x4e8. stepz F_adler32_z_x4ec D_adler32_z_x4ec. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma ubmod_run : forall regs (A B rem : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 23 = Z_to_bv 64 4223091239536077 -> getr regs 24 = Z_to_bv 64 65521 ->
    getr regs 12 = Z_to_bv 64 rem ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x314)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 21 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 22 = Z_to_bv 64 346
      /\ lkeeps ULE regs r.
  Proof.
    intros regs A B rem R14 R13 R23 R24 R12 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split]]]].
    - mulhu_z F_adler32_z_x2d4 D_adler32_z_x2d4 A.
      mulhu_z F_adler32_z_x2d8 D_adler32_z_x2d8 B.
      stepz F_adler32_z_x2dc D_adler32_z_x2dc.
      srli_z F_adler32_z_x2e0 D_adler32_z_x2e0 (A - amag_t A).
      stepz F_adler32_z_x2e4 D_adler32_z_x2e4.
      stepz F_adler32_z_x2e8 D_adler32_z_x2e8.
      srli_z F_adler32_z_x2ec D_adler32_z_x2ec (B - amag_t B).
      stepz F_adler32_z_x2f0 D_adler32_z_x2f0.
      srli_z F_adler32_z_x2f4 D_adler32_z_x2f4 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_adler32_z_x2f8 D_adler32_z_x2f8.
      stepz F_adler32_z_x2fc D_adler32_z_x2fc. rewrite (amag_mod A HA).
      srli_z F_adler32_z_x300 D_adler32_z_x300 rem.
      srli_z F_adler32_z_x304 D_adler32_z_x304 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x308 D_adler32_z_x308.
      stepz F_adler32_z_x30c D_adler32_z_x30c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x310 D_adler32_z_x310.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End UADL.
End FXG.
