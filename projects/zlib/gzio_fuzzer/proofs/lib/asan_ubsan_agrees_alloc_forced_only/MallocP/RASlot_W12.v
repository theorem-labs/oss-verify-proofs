(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/MallocP/RASlot_W12.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* reloc-zl14g5 703df48931598ec07dd970839c2f0bf9 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocNat MallocFacts_AS ASlot_W0 ASlot_W1 ASlot_I ASlot_W12.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2 RMallocKit_B3 RMallocKit_A RMallocKit_A2 RMalloc_fp RF_malloc_entry RAllocSlot_iface RASlot_I RMallocKit_A3 RASlot_W2 RASlot_W4.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RASlot_W12 () := KReplay.lz_vm "#$-jC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!w'o3Lib3Mem7mem_inv!t&s5Image5pseg!y3w9!s,%Rep@size_class_range!vf25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yN>Z02!u9o4Spec!u>&:!u4,!wHs4Exec8evt_stepI!zm:?!s<2>!z}$!sE+=machine_state00!v{82eq!z[u6MState2MS!zYtFrame3mkRC!#3U?7Z_to_bv!yL<3add!sC=mul!{_~ep2wzK!#39B!zvp6Common8PropExec7seg_romK!#5`G4tree02!sSO1!uVD1!wE<6shiftl!xPA;bv_unsignedK!#3=;1C!|JY>ms_svc_pending!}8Z>!}8'result00!t\Z4stepK!tRi1K!~e;1C!s@78eq_ind_r!#3'y;lift!tk&!t1z:interp_eff!#>8@3Sem4exec!{PA5Instr5instr09!sRHaluop03K!#A:C1!{\AD!#5-%_obligation_1K!uKEcore01!#3X~6v_slli!u5A6bv_add!wLE5alu64!#C-H4zext!uQ~c8alu!uS%!z^y8step_gen!~}Z:fetch_word!#E_;4bool!#H0-!sF82!tPZ8is_ecall!tN=prod00I!|gM!#@>,!#C\5!u@>!t8$1!yRBDecodeC:d!s-$_any!#CJw3evt!#?M<pow!#={~7v_auipc!}JA9bv_!#<5$!uxtStepF!#=;&_!#4i&add_r!~9Jsext!u5Econcat!#I|?!#5R~c7b!w/&!v_r8!v_$ast;sf_!#J+&!#::M2!t_|8sf_congT!t\N8!#;pM!#?r<trans!#8<~8alu_addi!{uxD!{u7!uE~c5!t0~!t0%7!vO&!xyN:!t^o7!#Mm$P:R!#Mv'Br!#TJ+es_rea!#;`=lis!#Hi\=ov!t,$_byte!#U^s3Mem2wa!vL~cRep=RSIZE_CLASSES!#<G;3nat!#_G-!sE71!uxw3le!tE=!x,%1I4!#<S%9micromega:ZM!s1';!#<h$!t^$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!zs>uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF5!sIE2!u,D3Op2!#Va=!v<%1!v{<8B!um&C!yL@CZ!sT$Checker_sound!#GgA1!sxA=!sx0C!z$<4fin!#7Z~c6v!#;%$!#B9?:bv_extrac!#B:>N!#Y[L6BvBase@le!#6,$_to_word!#3;v4zx16!t#w@zext!v6'_le2!#IV;7add_0!#Y0p!x739b_adds!#R`q!#Cr/<sf_load_goal!#={M6!sRHmsize!#F$}?sf_install!u<$I!#X{I0!#KhH9bvmap_se!wF}7sf_ref!wAO3!t[|:sf!#HQ$MR!t2|!#J{&1!vq~f_btg!wzt!#qn+done!~Vp!#mY27zx16_wz!#?wE8!sJF5!#<bH3!sMI5!#wT=!#X^<?!#lf$_mul_pow2!#C-?!y3t!#_s%<!#N_'li!ty=>pow_pos_nonneg!#vY74True!#zW=:pow!sf&!#AJD7!#Izv9RASlot_W48rt1_r!#~-q!#K15Ar!sL%meta_entry".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section AG1.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.

Lemma rag_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (rt1_regs sc (Z_to_bv 64 0x25850) sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (RSIZE_CLASSES + sc * 2)) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (sc * 2))
                   (wz (size_class sc)) (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom psegs))
    (MS (rt1_regs sc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x25838) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RASlot_W12 ()) [] "#$lQp%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001]!s4/3DS10g003gS11g004ES12Q!s%1g004jS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%mg005OQ!te$6;S1;!t\$!tT&<O1S1=Q1:O2Q10Q11Q!tX%>O1S1?!sc%6`S1@!sD'5!s^%AO1pB1000S1Bg007Bg008^S1Cf0O2g00::!v<&p,2scp,2SCO3g00;hS1Dg00<CS1Eg00<_S1F!t\$g00==S1G!sW$O1O2Q1EQ!s5+Q1FQ1;!s%F!uN$!s$%S1H!s/'I!s:,JO1S1KO2!tu$>`Q1Cg00@>S1Lg00AES1MQ1Lf0g00A_S1Ng00C9S1Og00DSS1PQ19!tZ$!xH/;!s+-!s;/!s>+!xZ$Q!tN%R!to/S!s,%T!s:,O1O2S1UfNfMfLfKfJfIQ!tD$!v#%2S1VfH!s8%g00E9S1W!t^';!tR1;!tg1!s5%QO1S1XO1S1YO1S1Z!tG0!tg-[g00EVS1\!tE$!t0'!yK&]O2S1^O2S1_O2S1`fFfEfDfCfBfAf@f?!tm%Q!sI%aQ!vS6;!t|1;!u#4!s%%<!tc1b!s,%c!u%62S1d!t7'WQ!v2,2!t17!sg&S1e!sj/!sY4!|&$fO1S1gO1S1hO1S1i!zX%\!sS$!}t$j!w_+kO2O2S1l!ug:2Q!t>1S1mO2S1n!u,-mQ!sk'og00F3!{f,O1S1p!sP'[O2S1qf;f:f9f8f7f6OOf5Q!z[?!s%5!zF-!s$3S1rO2S1sf4g00GSS1tQ1:O1S1uf3g00H5S1vQ1CO1O7O3i203ms'pB0120Q1NQ1O!z{/fHQ1VfG!y93f>f=Q1dQ1lQ1nQ1of<!uE/f5OOS1wf4!yRCS!u%,x!u6+2S1yf3Q1uf2Q!tw+S1zQ!~+$IYS1{Q1:Q!s+@g00JF!ul&|g00K3S1}Q1:f5O2Q1|O4Q!s5%AO2S1~!s8/HO2S20!sr'|!s<%Q1o!s^&S21!sQ+LO2S22!tK1!sW+!~@&KUS23g00L5S24!v&$VO2S25Q!#65%O2O2!t%+6!t#&EO2S27!sy2f9!sN+8O4!tS+NO2S29!u~7!s^'?!s^+:!s8&GO2S2;!sN3;!sN+<O4S2=!s=&JO2S2>!u\>!}e7!zw2;Q!~[%!s$5!|@'2!tt,@!tG&CO2S2A!tt37!sN+BO4!u~%u!xz=!s\'@!s\+C!u1'!wN$D!sO3<!sO+E!w%+KO2S2F!ux:d!sW+G!sU&DO2S2H!t#38!sN+I!x+-MO2S2J!u0?>!s^+K!s8&FO2S2L!sN3:!sN+M!t++IO2S2N!u/:n!sW+O!sU&BO2S2P!t#36!sN+Q!w7%O4!~76;Q!}x,S2RO2S2S!}{52Tg00L_Q1MQ1@!}U%2Ug00M:Q1zO1Q1uO3Q1Mg00N@S2VQ1LO1g00OHQ1CQ1zO2S2Wg00PDS2XQ1LQ2TO2S2YO3g00QLS2ZQ2UQ1uO2g00QfS2[Q!sk,RD!tW'g00Sg!#>w$UI!u@-4O1S2\O2S2]g00V0g00V\S2^g00WHS2_Q1=!sN$XO1S2`g00WkS2a!s<'!#;W1!s2%i!{T1S2b!~Q$3Q!st&jQ!sg,h!sA-1!sm'!#=I$2cO1S2d!#3;&Q2aQ!s4,O2O3S2eO4S2fg00X^S2gQ!#6|$!#6F$O5O3f2O3O2!v,'Q1M!s1'f0Q!vj%1N!|U=!s+$2QQ2P!#6%$2NQ21O4S2hQ!z|+26Q2LQ2M!{D-OO2S2i!sk1CQ20Q2EO4S2jQ!|d+2@Q2HQ2IO4S2kO4S2l!~7E!#7]$S2mQ!}}5=!zs+nO4Q!#7K'2GQ27Q!#6>$S2oQ!#67'2=Q!#5:'2OQ2AQ2BO4S2p!sP%qO4f5Q2Sf4Q1uf3!{8,O2S2rO3i211mpB0121Q2[!#9v$YGQ1VQ24Q2dQ2e!#84$:!w?-!w=?!vv/!uP20O2S2s!uS&t!w9-!w/+!vv/!sc1Q1l!v6&!w4'!#6?&!uX%g00ZjS2u!{w$yQ2]O3!uh6Q!uh%21b!uh$2Q2Z!uJ,Y!}2$[OS2vQ2^Q1Vg00\7S2w!zo$9Q2eO3!}e$\b!v=$eO2O6Q!~4$^G!~D$!zw-!#3B+!{{$>!|v7!s/$2!#9T3S2x!|i$>Q2x!|/%yQ2fQ2\Q2ZQ1@Q1?O1S2z!v6$?Q2yO2S2{O2!wf$zg00_gS2|!t^$yO2Q2{O3dQ2Zg00`iS2}g00aIS2~O2S30!sZ$!s9$iS31Q2yO1Q2~!sW%Q1@g00biS32g00cIS33g00d5S34O2S35O1S36Q1}Q35g00dSS37Q33Q34!t{%O!sL$8!tf%36g00e3S39!t2%38O3dO>O6O4Q2[Q34!#Ib$34g00edS3:!u5$LQ!#M$%!#Cb$Q1Uf!#Cg,Q1VfIQ1`!#Ch2Q1aQ1dQ2?!#Ce$Q1pQ1q!#Ck-OOf6Q1sf5Q1uf4!y5-3!#Dx$S3;!{AS!#70%23f0!#AT5!{P1!~~'!}P>3i231z!t\$3!v>%Q!#L}%g00g=S3<Q1]!t7/Q34Q!vS%!u2[!}S$3=!u$\!t{,1:g00gZQ2SQ23g00i>S3>Q11Q1gO1S3?Q2_Q3?!#<n&!#Gy-!s/%J!{t23@O1S3AQ2aQ3?Q3A!{y$3BO2!si&2cO1S3CO1O2S3D!#4Y'1:f0!#>%6!#Of1!s%%!#QC:3EO2S3F!uU&2S3G!uX%!#Dl+3DQ2R!wI%G!|C$:Q3FO2!sG14!y3$S!y%%g00ifS3HQ2RQ3D!#3J$u!sG%g00kRS3IQ1>!#HQ$l=Q1>!vL$1Q3CO1S3JQ3BQ1PQ3Jg00leS3KO2O5O3O3S3Lg00mCQ2SQ3B!s~$!u}$Q3LQ3FQ1:eO3g00ngS3M!y@'!y=Pa!#:7&3N!y6,S3O!y9'S3P!y<?!#5^3!#Uy-!#5j-!s+$3@!wM/Q!w`5R!#5z%3R!y#%Sg010LQ!#@y+fO1S3T!#@3+!sk$2O3!v;$S3UQ2\!|9,!u1%!uz&!#<K,!s8&!#KD%!xI$S3VQ2<O4Q2>Q!#<S%3WO4S3X!#Rg;2Q1TO1S3YO1S3!z&,2S3[!|Y4Q2ZQ!#8''3SO2S3\!#8'&Q!#7~$2SO2Q3\O3dQ!#7i&Q31Q3S!#7d-!#7B&Q!#7='!ui$!#7=$]!#7=&Q39!s^%3]O3dg0118S3^!up$:!#B;KBQ2A!#3=%>Q21O4!v^,3NQ2;!vM$O4S3_!#>G%PO2S3`!sk1mQ2NQ!#A%1@!#A%&S3a!#MFE!#Ci%S3bQ2DQ2KO4!#Ci,G!zr/cQ!#Cb5sQ2EO4!#C_,O!#C_'3d!#J\%6Q3[!#9/42i241tpB0124!|}%f0O5Q!|v+!y1$!xZ4!#>WA1!#Ha4!|77!s50h!|-,!#[7,S3fO!|N4g!s95h!|a'h!|a%ig012Zg013FS3j!|i-;Q3C!sY%k!|n-g!#J>/!}10f!sA,3J!s8$eO1S3lQ2aQ3JQ3l!t?%mO4S3n!}O0!y]&O!ww7!#X94q!#4Q'o!x8%2k!yN'3WO4!}W6;Q!}G1p!}GBiO2S3q!}G23[O2Q3q!}G4i!}GBn!}G+r!}G0iO1Q3r!su$!}B@3_Q!|U9t!|U%!|D3!{^83V!{^+!{M%S3s!{P%p!{P6!{K&2vQ3jQ3FQ3I!x@$9Q3m!#9{$tQ1qg0142!t?$t!#;O+!#;L$3FO2!x^%!#;j-E!s9&g014P!s}$J!sw$g0165S3u!sH+6O5!#?J&17_Q1q!#:5%!#>1,`!#=D+v!#=D21[!tU&1aO2S3wO2O2S3xQ!sP,`!s2$Z!s2%O2Q3xQ3HQ1^Q1[!#<A$!uE1!z0$!sn%Q3uQ1[!s3%6!v?&!tn%3S3yg019A!t~'!#=1+yQ1`!#=1$!#34%!#Fs6P!#Fu+Q1VfJQ1`fH!#Fu0!#Fs8=!#Fu+OOf7Q1sf6Q1uf5!#Fs4!ynH!|d%!yn'S3z!|g$!yD:!#55<;!#4u9!#5M4Y!#4K+{!#4^4|!s95}!#4q&}!#3X$~g01:eQ!#4l'!#4D/|!#4_0!#4z-{!sA02`!sA&2`O2O3O4S40!#>}0z!|sB!#4N%`O2S41!|~2!v]$!#h<73YO1S42!uW+2S43!}J4!#4N0~O2S44!#4N2pO2Q44!#4N3~!#4N@!u[$O4O2S45!#4N/~O1Q45!#4ND!s+52IQ2H!#>j%F!#>j%!vK'3N!#YV&!#Y|'QO2S46!zZ1bQ2>!zH&!#=s'@!#=s+!#>dD!#@:$S47Q2DQ2:!#@=-2G!#@=+!{i7s!#@02O!#Z3+!x7$7Q43!|r5!#64&!~M$f0O5g01;Q!#zE%f!#R[$f3!#zI$5!~^$@g01=CS48Q1AO1S49O1S4:g01=cS4;Q1Cf4g01>hS4<Q1Wg01@?S4=Q1\Q1]!#rt&4>O2O1g01AlS4?Q4?g01BK!|6$4@!w%%49g01BjQ1pO1S4AO2S4BO3Q34g01DBS4Cg01DbS4DO1Q48Q4D!sv$ENQ34f!zM$Eg01ElS4FQ34!sB$FJS4Gg01FnS4H!s;'GYS4Ig01H8S4JQ4Jg01HXS4Kg01I8S4L!t?%IcS4M!s1%JFS4NQ34!#sw$4Og01JiS4P!sD%KL!sA$3O2S4QQ!sO&]O2S4R!#Z@$1KoQ!sq$Q4OQ!s\$Q4RQ4QO3O3O4g01LVS4SO7g01M6Q!tv&Q4KO2S4Tg01MXf0f!#[c$}g01NJS4U!|a&!s6$jf0f2O2Q4U!#G[$OVQ34Q3Kf1!~{%Vi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y=$8!uE$!u4$!#:P$1\f0!uV$O2!s8+Q1]f0O2O2O3pB1128f0!#wU%i297__arith!t'$9!sr'_!sc&4>O2S4WO!#VX&4W!t?&4:Q!yq%7Q4<f0O1Q!y=$4B!#U4&f1Q1_f0!#:\$!sT+6Q4<Q1_!sU/!#=9'P5Q1`Q3>Q3J!#D&%3K!#Cz&KO2O3S4XO2S4Y!#=Z'2UQ1@Q49Q2U!t-&8f0Q!zn'1:Q2wQ11Q16O1S4ZQ19g01QXS4[!s1%RAS4\Q4Zg01R_S4]f0O1O4O3S4^O2S4_Q1ui2:1xi2;2bsn10112:00021112;00!t3%g01S_!{{&`O2S4a!#?:'4b!#?:3_Q4Y!wc$!sB%!w2%!vq%!uD6Q3=!vG&_Q1u!tP6!t;+!ve$4:Q4BQ4!v:3f0!sf@i2<1o!sk$<!t}&4`!w#,2s!t3,!{L%UQ4aO2Q2wQ!vr$Q!vm$Q!vh$Q4]Q4A!vd%g01U8!v6$O6!yB+1`!uF$!y-%!v,$3KO2g01V]!y,$!#Ak5`O2!vR'3u!v_+!#XV&1`!#E++4XO3O3S4cg01W>!sA$J!s;%!zC$2Ug01Xd!zs&cQ4!v=$4^!uQ$;S4dO5S4e!ud$e!us&!s5$Q2U!#BQ@TfSfRfQfPfOQ1VfNQ1`!$#=+!#BY$!#BQ8!$#I'f<OOf;Q1sf:Q1uf9!#BQA!s+52<Q2;!#;q%9Q!#}R,RO2S4f!#;U&NQ2FQ2:!#;{,TO2S4g!#;C97!#;C%hQ2J!#<4$!#;,'2@!#T1&O4O4S4i!#<7BL!sr&jQ2DQ3bO4Q!#=B'2GQ2>Q2KO4S4k!th+SO2S4l!st:!#>U%41Q2C!#>U-2O!#>U+S4mO4O4f:Q43f9Q1uf8!#EEA!s%5!#\k1fO1S4n!#Dv14oO!#E124p!#E1%4p!#4g$qg01ZJg01[6Q2~!#R|,2!#`9$4r!#uD$!s<%!sx$!s^$s!#Ea23TO2O3Q4XO5S4t!#E-/!wJ;!w9%!vZ+4a!vZ$!wG%!w6$4lQ!vI+!#RQ4!#E%+S4uO2S4v!vk2O7S4w!#E//4qO2S4x!#E/143O2Q4x!#E/24q!#E/At!#E/'y!#E/-!s^$4y!#<C$[b!}S$!t_%f8!~='d!#4y%2XQ32g01]KS4zQ1BO2Q37Q!s1$Q2gg01^4!wA$:Q4sf!|zDEQ20!|z&i!|z%!zf+3NQ22!zR$O4S4{!{1&UO2S4|!w[49!|b%!{n,@!{n'O4S4}O4S4~!|eC!~S%S50Q2DQ47O4Q!~L+2G!~L'S5!ts$!~E14h!|M$m!~40O!~4,S52!~;$5f;!#6j%43!#v%$:Q1uO5f9O4!#F'%!#IH&4wO2S53f0g01^dQ53O1O;!#;I&p!v>$!#qc6!uU;!ta%nQ2N!w4%3`!w4&!u?'3NQ2J!u9$O4S5!#>3&1UO2S55!sl050Q2i!w5&!v>+@!#5d+S56!#J&D!xc'!#|t2Q1p!#\9&57!x|/2G!x|,Q!xo541!#5_2O!xo,O4S58O4S59f<Q1sf;Q1uf:!#8g4S5:!~a-!yF:!y5%2t!uu%!x|'!xO%f;Q4v!#9n:2!#X,&!#FQ%1:!xz'v!xz$S5;Q1U!#W;/5:!t[H!vH%!t[1S5<!t^9!#l}6;!#7G3!#7\4;!sV4!#VA1H!#7a2!s$9S5=!s95>!#82%5>O2O3S5?g01`E!#8&,3!#7z-!sh$!$-u+4nO1S5@!#6h/!u7<2Q!$IP+!s$5S5AQ2aQ5@Q5!#uF$5BO2S5C!#dI54{Q55Q4}!{R%5<O4S5D!#?_8S5E!#7z/5?O2S5F!#7z2vO2Q5F!#7z25?!#7z@!tk$O4O2S5G!#7z-!s^$5G!#7z$a!$+i9!#6U&Q5;O2!uC0!#4X+vQ3IQ5@Q19Q5BO3O3S5H!{J52!t/,!u}$!sJ?5EO2!#WhA54Q2sQ!#3P&58O4f<Q5H!}q5!#U9&!|K$!#U9%bU!s~059f<f0!sa6i2=1y!sf$=Q5HQ1sg01d7Q4uQ1r!xr$B!w9$4Q1rO2O5O4!t+$eX!}Q&!xD%!uF&O4OBi2>3sfEpB212>Q4`g01g6!#Vl%!$QN,34Q4CQ!#U2-Q4EQ!#Ty+h[S5I!#R|+IQ4J!s%$Kg01i?S5J!sB7Q4G!s=9L!t>$!#TZ$!$$G&S5!sr$cS5LQ4QO4Q4SO7!shBQQ5L!sn'KO2!s[&O7Q1tQ4JO1Q!tf]3KO2S5MQ!t\/S5N!t_Cg01jJS5O!uT-2!s%@8!~S;P!uF-O8Q4TQ4V!#VA$!#V5$!#V+$!#U|,DQ1E!vm'f0O2Q1Ef0!v6%2!sD&3Kf!w0$Qg01k1S5Rf1Q!t7$2!$XT$!#V=&!y/,f!{4$2129O3O6OB!y^%i2?4SCRD!s4$?i2@1H!s1$@!s7%!sM'OB!s0'Q23!$T0+!x]$g01kM!s:0!z?3g01l6!w0&!zF%!wCA!ws%5K!yQ+!vP9!u~%!tW,f0!uV,Q25g01lT!$0,%1n8!$0&&8O1S5SO2Q5R!sd$]!v~$Q3KQ!s<-!$0Y$5SO2S5T!vr-000!tD']O2S5Ug01n`S5Vg01o!sZ&f1O3pB0000i2A2Ha!xG$AQ5UQ5V!t8'!sz/12A!}kAQ!}f9!{y;!{AEQ!{<24r!zg%W!}/N!t4Hg01o`!s4$RQ19O3!{mV3K!{h$5Rf0Q!to$!{h$5QQ!{Y%T!{Y5!xa$!#eL$!{W&i2B7__sat1!s7%Bi2C!s7&3!s7$CO2O6O6i2D3SZR!s9$D!#G$6g020CS5X!{T&U!$VT-fG!#X_+4=Q1^O2O2!$Vb2Q1aQ!$Y,'4=O2!$Va/K!$KM&g021jO2!$K53!#Vb+NQ!tT&!tQ1!$W|6!$Wp2f4OKf3Q1yf2Q1uf1!t,/ei2E2MI!t4$E!s+$1i2F2fc!s2$Fi2G1F!s1$Gi2H2t6!s2$Hi2I2t5!s2$Ii2J2t4!s2$Ji2K2t!u%%Ki2L3s1!#d:$Li2M3s10!s3$Mi2N2s9!s2$Ni2O2s8!s2$Oi2P2s!sd%Pi2Q2s!#<{$Qi2R2a!y>%Ri2S2a!tT%Si2T2a!tT%Ti2U2a!tT%Ui2V2a!sn%Vi2W2a!sn%Wi2X2a!t_%Xi2Y2a!t^%Yi2Z2s!s>%Zi2[2t!sV%[i2\2t!s>%\i2]2t!sV%]i2^2tp!s2$^i2_2g!s2%_i2`2s!s2%`i2a2r!~h%ai2b<CEIL_RANGE__!z,$bo").
Qed.
End AG1.

Lemma rag_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (gm : Z),
  0 <= gm < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 gm) (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (if gm =? 0 then 0x25eb8 else 0x2585c)) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 gm) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x25850) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until gm. intros GR MI.
  step. step. step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - subst gm. cbn [Z.eqb]. apply evt_done. reflexivity.
  - replace (gm =? 0) with false by (symmetry; apply Z.eqb_neq; exact K). apply evt_done. reflexivity.
Qed.

Section STC.
Variables (szc cnt : Z).
Hypothesis SZC : 1 <= szc <= 8191.
Hypothesis CR : 1 <= cnt <= 32.
Hypothesis SMALL : szc * 16 * cnt + 16 <= 2048.
Let n' := szc * 16 * cnt + 12.
Let j := size_to_class n'.

Lemma rstc_q_eq : j = stc_q (szc * cnt).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold j, n'. rewrite size_to_class_q by nia. f_equal. Z.div_mod_to_equations. nia.
Qed.

Lemma rnest_call_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' a3' a4',
      ms' = MS (mkR (Z_to_bv 64 0x25a38) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2' a3' a4' a5 a6 a7 (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (wz (szc * 16 * cnt)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64 RSIZE_CLASSES) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x25968) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until m. intros MI.
  assert (PR : 16 <= szc * 16 * cnt <= 2032) by nia.
  set (q := szc * cnt). assert (QR : 1 <= q <= 127) by (subst q; nia).
  pose proof rstc_q_eq as STC. fold q in STC.
  unfold RSIZE_CLASSES, ralloc_slot_entry in *.

  assert (CALL : forall (a0' a2' a3' : word) (jv : Z), jv = j ->
    evt psegs (fun ms' => exists a2'' a3'' a4'',
      ms' = MS (mkR (Z_to_bv 64 0x25a38) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2'' a3'' a4'' a5 a6 a7 (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 80582) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 153176) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' (wz n') a2' a3' (Z_to_bv 64 jv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64 80582) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x25a2c) fc None m (seg_rom psegs))).
  { intros a0' a2' a3' jv ->.
    pose proof (size_to_class_props n' ltac:(unfold n', MMAP_THRESHOLD; lia)) as (SCRj & _).
    step. rewrite SysStep.sextw_small by lia. step. step.
    apply evt_done. do 3 eexists. reflexivity. }

  step. rewrite (wz_unsigned (szc * 16 * cnt)) by lia. fold n'. change (Z_to_bv 64 n') with (wz n').
  step. step. rewrite (wz_unsigned (szc * 16 * cnt)), Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
  replace (szc * 16 * cnt / 16) with q by (subst q; Z.div_mod_to_equations; nia).

  step. if_cases K; zify_cond K; rewrite ?(wz_unsigned n'), ?unsigned_lit in K by (unfold n'; lia).
  -
    apply CALL. rewrite STC. unfold stc_q. replace (q <? 10) with true by (symmetry; apply Z.ltb_lt; unfold n' in K; Z.div_mod_to_equations; nia). reflexivity.
  -
    assert (Q10 : 10 <= q) by (unfold n' in K; nia).
    step. rewrite ?(unsigned_lit q) by lia. set (x := q + 1) in *. assert (XR : 11 <= x < 8192) by lia.
    destruct (rclz_pow_eq x XR) as [PW RV4].

    step.
    step. rewrite (unsigned_lit x), srliw_small by lia.
    pose proof (shiftr_small 13 x 1 ltac:(lia) ltac:(lia)) as R1. pose proof (shiftr_small 13 x 2 ltac:(lia) ltac:(lia)) as R2.
    step. rewrite (unsigned_lit (Z.shiftr x 2)), (unsigned_lit x) by lia.
    set (v1 := Z.lor (Z.shiftr x 2) x). assert (RX : 0 <= x < 2 ^ 13) by lia. pose proof (lor_small 13 _ _ ltac:(lia) R2 RX) as RV1. fold v1 in RV1.
    step. rewrite (unsigned_lit x), srliw_small by lia.
    step. rewrite (unsigned_lit v1), (unsigned_lit (Z.shiftr x 1)) by lia.
    set (v2 := Z.lor v1 (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(lia) RV1 R1) as RV2. fold v2 in RV2.

    step. rewrite (unsigned_lit v2), srliw_small by lia. pose proof (shiftr_small 13 v2 2 RV2 ltac:(lia)) as R3.
    step. rewrite (unsigned_lit (Z.shiftr v2 2)), (unsigned_lit (Z.shiftr x 1)) by lia.
    set (w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(lia) R3 R1) as RW2. fold w2 in RW2.

    step. rewrite (unsigned_lit w2) by lia. pose proof (shiftr_small 13 w2 4 RW2 ltac:(lia)) as R4.
    step. rewrite (unsigned_lit (Z.shiftr w2 4)), (unsigned_lit w2) by lia.
    set (w3 := Z.lor (Z.shiftr w2 4) w2). pose proof (lor_small 13 _ _ ltac:(lia) R4 RW2) as RW3. fold w3 in RW3.

    step. rewrite (unsigned_lit w3) by lia. pose proof (shiftr_small 13 w3 8 RW3 ltac:(lia)) as R5.
    step. rewrite (unsigned_lit (Z.shiftr w3 8)), (unsigned_lit w3) by lia.
    set (w4 := Z.lor (Z.shiftr w3 8) w3). pose proof (lor_small 13 _ _ ltac:(lia) R5 RW3) as RW4. fold w4 in RW4.
    assert (EW4 : w4 = rclz_v4 x) by reflexivity.

    step. step. step.
    rewrite (unsigned_lit w4), Z.shiftl_mul_pow2 by lia. rewrite (unsigned_lit (w4 * 2 ^ 33)) by lia.
    replace ((w4 * 2 ^ 33) ≫ 49) with 0 by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
    rewrite (unsigned_lit 0), Z.lor_0_l by lia.

    step. step. rewrite (unsigned_lit w4) by lia.
    step. rewrite (unsigned_lit (w4 + 1)) by lia. rewrite (unsigned_lit (Z.lxor w4 18446744073709551615)) by (rewrite zb_lxor_ones by lia; lia).
    change (Z.land (w4 + 1) (Z.lxor w4 18446744073709551615)) with (rclz_pow x). rewrite PW.
    set (k := Z.log2 x) in *.
    pose proof (size_to_class_props n' ltac:(unfold n', MMAP_THRESHOLD; lia)) as (SCRj & SFIT & LG).
    assert (K13 : 3 <= k <= 12).
    { unfold n' in LG. replace ((szc * 16 * cnt + 12 + 3) / 16) with q in LG by (subst q; Z.div_mod_to_equations; nia). subst k x. lia. }
    assert (P2 : 0 < 2 ^ k < 2 ^ 13) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
    assert (EK : k = Z.log2 x) by reflexivity. clearbody k. clear PW RV4 EW4 RW4 R5 RW3 R4 RW2 R3 RV2 RV1 R1 R2. subst w4 w3 w2 v2 v1.
    assert (EX : x = q + 1) by reflexivity. clearbody x.

    step. step. step.
    step. rewrite (unsigned_lit (2 ^ k)) by lia. change 125613361 with rDB32.
    step. rewrite (mul_srliw27 k) by lia.
    pose proof (rdbi_range k) as DR.
    step. rewrite ?(unsigned_lit (rdbi k)) by lia.
    pose proof (rdebruijn_read m k MI ltac:(lia)) as DBR. unfold RDEBRUIJN in DBR.
    step. rewrite ?zxb_b8 by lia. clear DBR.

    step. rewrite (wz_unsigned k), Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    step. rewrite (unsigned_lit (k * 4)), lxor_4k_124 by lia.
    set (i := 4 * k - 4). assert (IR : 8 <= i <= 44) by lia.
    replace (124 - 4 * k) with (120 - i) by lia.
    assert (STQ : j = (let i1 := if size_class (i + 1) <? x then i + 2 else i in if size_class i1 <? x then i1 + 1 else i1)).
    { rewrite STC. unfold stc_q. replace (q <? 10) with false by (symmetry; apply Z.ltb_ge; lia). rewrite <- EX, <- EK. reflexivity. }
    assert (IEV : Z.even i = true) by (subst i; rewrite Z.even_sub, Z.even_mul; reflexivity).
    clearbody i. clear EK.
    pose proof (size_class_range (i + 1) ltac:(lia)) as SR1.
    step. step. rewrite (unsigned_lit (120 - i)) by lia. replace (121 + - (120 - i)) with (i + 1) by lia.
    step. rewrite (unsigned_lit (i + 1)), Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    step. replace (80582 + (i + 1) * 2) with (80582 + 2 * (i + 1)) by lia.
    pose proof (rsize_classes_read m (i + 1) MI ltac:(lia)) as RS1. unfold RSIZE_CLASSES in RS1.
    step. rewrite ?zx16_wz by lia. clear RS1.

    assert (J1 : forall (i1 c : Z),
      i1 = (if size_class (i + 1) <? x then i + 2 else i) -> c = i1 - i + 120 ->
      evt psegs (fun ms' => exists a2'' a3'' a4'',
        ms' = MS (mkR (Z_to_bv 64 0x25a38) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2'' a3'' a4'' a5 a6 a7 (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 80582) s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 153176) fc None m (seg_rom psegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (120 - i)) (wz n') (Z_to_bv 64 c) (Z_to_bv 64 80550) (Z_to_bv 64 q) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64 80582) s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x25a10) fc None m (seg_rom psegs))).
    { intros i1 c Hi1 Hc.
      assert (I1R : 8 <= i1 <= 46 /\ Z.even i1 = true).
      { subst i1. destruct (size_class (i + 1) <? x); (split; [lia|]); rewrite ?Z.even_add, ?IEV; reflexivity. }
      destruct I1R as [I1R I1E].
      pose proof (size_class_range i1 ltac:(lia)) as SR2.

      step. rewrite ?(unsigned_lit c), ?(unsigned_lit (120 - i)) by lia. replace (c + - (120 - i)) with i1 by lia.
      step. rewrite (unsigned_lit i1), Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
      step. replace (80582 + i1 * 2) with (80582 + 2 * i1) by lia.
      pose proof (rsize_classes_read m i1 MI ltac:(lia)) as RS2. unfold RSIZE_CLASSES in RS2.
      step. rewrite ?zx16_wz by lia. clear RS2.

      step. rewrite v_sltu_b2z, (unsigned_lit q), (wz_unsigned (size_class i1)) by lia.
      step. step.
      destruct (Z.ltb_spec q (size_class i1)) as [LT|GE]; cbn [Z.b2z].
      * rewrite (unsigned_lit 1), (unsigned_lit i1) by lia. change (Z.lxor 1 1) with 0. rewrite (unsigned_lit 0), Z.lor_0_r by lia.
        apply CALL. rewrite STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      * rewrite (unsigned_lit 0), (unsigned_lit i1) by lia. change (Z.lxor 0 1) with 1. rewrite (unsigned_lit 1), (lor_even_1 i1 ltac:(lia) I1E) by lia.
        apply CALL. rewrite STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    step. if_cases K3; zify_cond K3; rewrite ?(unsigned_lit q), ?(wz_unsigned (size_class (i + 1))) in K3 by lia.
    +
      step. eapply J1; [reflexivity|]. replace (size_class (i + 1) <? x) with false by (symmetry; apply Z.ltb_ge; lia). lia.
    +
      step. step. eapply J1; [reflexivity|]. replace (size_class (i + 1) <? x) with true by (symmetry; apply Z.ltb_lt; lia). lia.
Qed.
End STC.

Lemma rnest_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (idx : Z),
  -1 <= idx < 32 -> mem_inv psegs m ->
  evt psegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (if idx =? -1 then 0x25ab0 else 0x25a3c)) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x25a38) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until idx. intros IR MI.
  step. if_cases K; zify_cond K.
  - replace (idx =? -1) with true.
    2:{ symmetry. apply Z.eqb_eq. destruct (Z.eq_dec idx (-1)) as [E|NE]; [exact E|]. exfalso.
        change 18446744073709551615 with (Z.ones 64) in K. rewrite Z.land_ones, Z.mod_small in K by lia. lia. }
    apply evt_done. reflexivity.
  - replace (idx =? -1) with false.
    2:{ symmetry. apply Z.eqb_neq. intros ->. rewrite Z.land_m1_l in K. cbn in K. lia. }
    apply evt_done. reflexivity.
Qed.
End WithCeiling0.
