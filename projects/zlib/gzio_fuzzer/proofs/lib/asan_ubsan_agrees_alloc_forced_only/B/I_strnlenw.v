(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/I_strnlenw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 224 lines of code is new or changed and 2 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck X_atexit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import IcptSpec. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import F_memchr D_kit I_ikit I_memchrw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_I_strnlenw () := KReplay.lz_vm "#$4TI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vX<6option00!sH25Logic2eq00C56Stdlib6ZArith6BinInt1Z3sub!sC<6of_natK!wy@2!se<2le!w3>Z01!s`>t!u$=pow!s}@2!u}83and!v@<x00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem8bytes_at!t's6ImageA5bsegs!we<4list!zl/!sF81!upw7mem_inv!t&s4Exec3evtI!|l:?!s<2>!||$!sE+=machine_state!xdu6MState2MS!t$s5Frame3mkRC!#5:?7Z_to_bvK!#34B2!tpo6Common8PropExec7seg_rom!#3A@1C4!~C&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!~978iff_reflK!#5q:1!t'Eapp!#4<;>pow_pos_nonneg!#3f74True!#7&=:pow!sf+!t[4:ZM!tf,!s_$!wr$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#7J?3!t6K2!u\N!#;h<!#5@$!vP76VarMap1t!ta8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#AX/!u|3uni!t\?4kind01!t|F4K!t|L1!y?>5PExpr!yb@!sI&!{#E3Op2!t;G1K!v=A!uuG5!t\I3!sMI5!x><8B!t@&!sH6!{k-CZ!sT$Checker_sou!xs?bool!#G+-!sF81!t@A=!t@0!sR6!{c&4find!#9^n1B5I_qck>ro_C1_of_bytes!#?MsStep8ro_cellsI!#=arCells4cell00K!t'~4!#?kx:munch_refl!#@tyiv!t$z5!u1$!v5zwmono!v5~5!t/$!#F1y<unsigned_lit!#6ED7!#E\@;bv_!sw'!#O0<add!t8E3!#C_8eq_ind_r!#FD~6v_addi!uaA9bv_!u_%K!#V{C1!sqAD!#I2%_obligation_1C!#LXYov_read!#5w$!#J+C1!#WUH4zext!u;A:bv_extract!#Ya?!uOL6BvBase@le!uB%_to_wordC!#68w6c!#9Hw3Mem3zxb!s~wAzext!w:'!vB$!#;Vw@!#;V&!yn%!#W|t!wG%7cell!t+|5csize!#3Y76eq_sym!whw2wa!wYx=wa_of_!#3=%!#6#;trans!#7,;7add_0!#6Hp!tp+D!#9M'!#52&add!#3G@6!sK'!#4?Gsext!#8R~9b_add!t4s3Lib8StepFast<sf_load_goal!t4|;sf_evt_stepK!vz@5Instr5instr06!sRHmsize!#Mr>bool02K!xBItree!sSQ!#;lZ:fetch!#9E$!shY8is_ecall!#N0<prod00I!w:M!#N\=!sr$!#=CBDecodeC:d!s-$_any!yl|?sf_install!{&$K!vdY>!#en&result01!vLA3Sem4core00K!sOJ!#@oI9bvmap_se!~M}7s!#bq$C!u0D5alu64!}7Haluop!#l:p!#5`28alu_addi!#3DM8!vd|8sf_congT!#y$;3fst!sC=s!#W?p!vK34v_or!#Lh<lo!#<]s7ZBridgeBinr64_!#O5-!t9{5zr_bv!#5O;:comparison!#5%=!sL/2!sLH3!#CE;!#d+4!sB%5False!tS4!#ke-1!s{89!s_$_in!#Q|,N!x:+Nat1N2le!}XN9!z3~c6alu_or!}VN:!sRN5!sRG;branch_cond02!}5<4negb!#78H6bv_eqb!#3O~_cong1!#Cf~_!v5&pc!y}85proj!$&#<3eqb!#e;'4Bool!s'$>negb_f!z`%ff!$'M<eqb_eq!#IVsExec8evt_done!#v_9x!$'l44Znat5Nat2Z8inj_succ!sJ>9i!#v[&!uy6=!uy$tru!ux%!tR73no!$+{<7eqb_neq!#lcE7!#xwA;!#zK%_rev".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Ltac showpc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.

Notation ISTRNLEN_DEPTH := 2240%Z (only parsing).
Notation ISTRNLEN_IDEPTH := 4384%Z (only parsing).

Definition icells_sn (m : mem) : Prop :=
  ro_cells bsegs m 0xc8a60 [C8 (Z_to_bv 64 0x1638a8); C8 (Z_to_bv 64 0xcf578)]
  /\ ro_cells bsegs m 0xc8a70 [C8 (Z_to_bv 64 0xd1d78)]
  /\ ro_cells bsegs m 0xca7a0 [C8 (Z_to_bv 64 0xc19dc)]
  /\ ro_cells bsegs m 0xca890 [C8 (Z_to_bv 64 0xc2394)]
  /\ ro_cells bsegs m 0xd1d78 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m 0xd2a58 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0x1639a3 [C1 (Z_to_bv 8 1)].

Lemma istrnlen_loop : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at bsegs m x [b]) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 e) (Z_to_bv 64 e) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x47854) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 c) (Z_to_bv 64 e) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x47844) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_I_strnlenw ()) [] "#&4wp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000OQ!s-$10S11Q11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;Q!s%vg003YQ!tk$4ES1<!tb$!tZ&=O1S1>Q1;O2S1?Q12Q13Q!td%@O1S1A!sf%4jS1B!sD'7O1S1CO1S1DO1pB1!v<$Eg005LS1F!v4%5fS1GfPfQO2S1Hg006CS1Ig006cS1JfRO1O1O3g007BS1Kg007^S1LfRO2S1Mg008<S1NfRg008Xg0095S1O!u-/PQ1OQ!vW%!t1$!s_$S!tJ%9SS1TQ1KfUf0O2Q1Nf0fTO2O2g009nS1UQ1DQ1Dg00:HS1Vg00;eS1Wf6f2g00=BS1XQ1Df0g00=bS1YQ1DO1S1ZO3S1[O4i201bpB0120O2!uu%i211xpB1121S1\g00>BQ1Wf4O2S1]g00?^S1^Q1Wg00A7S1_Q1U!wd'!s/+FQ1_!tO$B>S1`g00CXS1afWfVfUfTfSfRfQfPfOfNg00E2S1bQ1:fXO2S1cQ1cf1f0fKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;OOf:Q!s`$Q!vn&4Q!y#&!s+/4!sA-!s%+!zp$!s$3S1d!s,%e!s8,fO2S1gf9g00EXS1hQ1;O1S1if8g00F:S1jQ1WO1O7O3i223a4'!vl$2O2i233a3!s5%3O2i243ms!s5%4Q1`Q1a!v$1fMfLfK!uG%fVO2!s0&UO2!v#Cf:f9f8OOf7!v,:4Q1dO1S1k!ub/lO2S1mf6Q1if5Q!u>-!xu%!s+;i251m!y5$5i262fc!s2$6i271F!s1$7i282t6!s2$8i292t5!s2$9i2:2t4!s2$:i2;2t3!s2$;i2<3s11!s3$<i2=3s10!s3$=i2>2s9!s2$>i2?2s8!s2$?i2@2s7!s2$@i2A2s!t<%Ai2B2s!t<%Bi2C2s!t<%Ci2D2s!t<%Di2E2s2!s2$Ei2F2a!sn%Fi2G2a!sn%Gi2H2a!sn%Hi2I2a!sn%Ii2J2a!sn%Ji2K2a!tv%Ki2L2s!u7%Li2M2s!s>%Mi2N2t!t:%Ni2O2t!sJ%Oi2P2t!sJ%Pi2Q2tp!s2$Qi2R2g!s2%Ri2S2s!s2%Si2T2ra!s2$Ti2U1e!s1$Ui2V1!wE%VS1ni2W1k!yu$WQ11!s%$;!s%y?Q1AQ1E!~E$1Q1HQ1IQ1Jg00G^S1o!yt%pO3Q1MQ1SQ1\Q1]f1fVg00H=S1q!s^'GfUfVO2S1rQ!sU%!s=%r!z}$5O1O3S1sg00HdS1t!uI'FQ11O1Q11f0!ub$!s9/!#60$II!s9%f1f0O3S1uO1i2X1y!sU$X!s[%S1v!t7$rg00IgS1w!tH%O2S1xQ1p!t,0O!#7N'yg00JAS1zQ10!t^'1!us$I!sX0!s1-0Q!t&&If0O1O2!tM'{Q1JQ1oO!t-+!sN'!t<&2O<S1|O<f4O4Q!u|$JfQ1PQ!#8o$}Q1NQ1LQ1PO2Q1K!s1$QO2!s<'R!#7q&!#:n&~!sK'PO2S20g00KNS21g00Kj!s|%f1O3pB0!~>$Y2Ha!tv$YS22Q20Q21!sf'!t$/!sF$3!u{'Xg00LNS24g00M:S25g00MfS26!w[%NOS27!s1%O8!s-&Y!ua&S28g00P7S29!sq$!v7%O2S2:O3S2;Q!s>&oO2S2<O3S2=g00P`S2>O2Q1YQ24!yC$2?g00QLS2@!s8$g00QlS2A!t<%RJS2BQ11f2O2S2Cf!s:$hS2D!yS$O4S2Eg00SFS2!ye%g00SdS2Gg00THS2H!s;'U3S2Ig00URS2JQ2Jg00V2S2Kg00VRS2LQ!sQ&Q2IQ!sG$Q!sB$W6S2M!tX%WaS2N!s1%XDS2O!uR$4!v&+PQ!s9&5O2S2QO3S2Rg00XgS2Sg00YNS2T!y@0S2UO4g00Z1S2VO7S2WQ1hQ2J!t}$ZQS2X!tb7Q!ty9Q!tt$Q2Qg00[5S2YQ2QO4Q2VO7!sXG\S2ZQ2P!sX&O7S2[O8g00\C!sa,KO2S2\g00\ef0f2Q1wg00]WS2]g00^7S2^O2Q1FQ!s6%Wf0f2O2Q2^O3dg00_C!us$Lf1O3O4S2_i2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x1!{G$]i2^4__x!}M%^!{2'!#4M&1!#BQ$!#4<'2`Q!#Bj$1f1!#Bj$!ye&a!{}0]!s+$^f0fYfZf3O3i2_7__arith!tS$_i2`7__sat12!s7$`i2a!s7&3!s7$ai2b3Hk0!s3$bO2Q!#Cn&Q1VQ1Wf6fWQ1[O4!#C@&S2b!sI37fX!sI-S2cQ1^Q1WQ!#C7>!#?}%YfX!#C12!#?s%ZO2S2dQ2df1f0!#@?$!#@'>OOf<Q1gf;Q1if:!#?J0!#A[$!#AT&!#AM/!#DS3fMQ1c!tQ&WO2!tEC!#AJ$OOf9Q1mf8Q1if7!tK/S2ef0!vH,9fZ!vH$S2fg00_bf:f[!xj$4S2gg00aEQ1Wf:f[!#5<$bcS2hg00d@S2if1O1Q1YQ2hO!zO&jg00e]Q1Yg00g>S2kO1f;O2S2lg00hX!sS$!s:$f;O3S2mg00j4Q1Wf<O2S2ng00kU!s5$f<O3S2og00m1S2pf^Q!#<%-]f^O2S2q!#<%-2q!zk/rQ!#;|GvQ2q!s`$w!si%O2S2sQ1pQ1yQ1|O<f<O4Q2rQ1}Q1~Q22Q!#8B,Q24Q25Q26!sa$7!s+$8Q!#7m+J!#7s'1S2tO1S2uO2S2vO3S2w!s]'!sT$2tO2S2xQ2<O3O3S2yQ!#8'2zQ!#7~%Q2EQ!#7K%Q2G!#4A8!#5Y'!sH<!#4z?PQ2Zg00nU!s4$!#6m$PO2Q1:O3S2{!#55%S2|!t5a!t#%LO2S2}Q!#6i-S2~!t$,!#7e9~!#76BQ2ZQ!tz,30O7S31O8O8S32O8Q2\Q2_!#63$!#6#$!#5v$!#5n$!#5f/2`Q1Nf2Q1RO2S33!#>J$f2O2S34!#5g$Q1Lf3O2S35Q1Nf3!sP&6O2S37!#Jf7!#5{-afbf3f>f?O5!#5t$!#5i$!#5^$!#5W+!#T:%o8S38Q1!#O_%f^O2O2f^O3S39Q!|34^f_O2S3:!|3/3:!|3-3;!|3K3:!s`$!|3$3:O2S3<!|3/=O4Q3;!|3F!{]+:!{R$S3=O3S3>!{U2!{RO!xt@N!xz'PO3S3?Q2SQ2U!#=g&!z{B30!{Ea!{:%P!t<3!zC'@!zCP!xB+0f1O2S3A!x4,Q1Nf1!z2&BQ35Q!z3Fc!z3$?f@!z3@!yj$g00obS3Cf`!#BR,3D!z#0_f`O2S3E!z#0E!z#/F!z#LE!s`$!z#%EO2S3G!z#/>O4Q3F!z#6!#5wr!#52D!#4RD!y5Dg010?S3H!zd'UO3S3I!#4b'J!siA3I!#5:/O7!yo%K!#54R33Q!#4x,Q3Cf3!xY/L!#Mp$3!#Ln$!#Mr0!ys:df3f@fA!#5$DQ!#4{,Q3DO2O2Q3DO3S3Mg010bS3NQ1;g011@S3O!#5K%aO2S3Pg012cS3QQ13!#[4,!#Qa$3RO1S3SO1S3Tg013KS3UQ3TQ1Lg013nS3V!s4%O2O3S3WO2S3XO2!#D8&B!#]{$3YQ1BQ2@!#ai$3ZQ3Yg014aS3[Q1WfAf0!#=u'4g015fS3\!t{%6HS3]Q1CQ1:g0173S3^!s1&\S3_Q1Cg018:S3`f0O1O4O3S3!uJ$bQ1ii2c2bsn10112100021112c00Q!t'$!vH'8Q1Cf8O2O2S3cO2S3d!#E&%0S3eQ!vS$!sQ'CfaQ3X!vx%!sA%1fa!}>&!uY%!uQ$Q!uL&!w&&0O2S3f!uW,Q!tk$!te7dO3i2d1z!tM$d!t/$BQ3ZO1S3gQ3\Q3Zg019:Q2if!#bT$2Q3g!tK2f0!t-Be1o!t-$!uR&g01:WS3hf7O!#[,$!st$!v@$!u0%iQ!v0,Q1w!sD+!v^07O2!v`%j!zM%!sK+!t#%O2Q3jO3eQ!x:'Q!x5$Q!x0$Q3`Q!#h%$7Q1ZO3!x6%g01;o!sb$6!vn&@Q3P!y=0=U!s=$faQ1XQ2h!v5&!#Gj+S3kQ1o!s=+!#Xt%3Pf5Q1w!zO$hO1Q3\!sb,O2S3l!|_&!sE%g01?;Q!so$O2Q3lO3e!sc$!zo,!sT%!s6+g01@Y!wh,3eg01B5S3m!w2%BQ!y]%1I!#WA&3n!tc$g01ChfaQ3ng01EK!yq%!sQ%LO2S3oQ3nQ3m!~G$ofag01EiS3pfa!yi%!s?%nQ3o!#8?&nO2O4O6O3O4O<O6Q3oQ!sU&6!{6+!#3:%3PO2!{?&g01FJS3q!{P'6g01H4S3r!sN%g01HYS3s!~R$:Q3WO3S3tO3S3ug01IDQ3PQ3T!s>$O6!xw%g01Jj!x-&u!wL,ZQ3!#[a$cS3vO5S3w!y9%S3x!yW'wQ3jQ3YeO3S3yg01LPS3z!#Q/Icfbfaf`f_f^f]f\f[fZ!}E&dO2S3{Q3{f1f0!#m^6!#QC0OOfFQ1gfEQ1ifD!#Q/DS3|Q1!tH2!#Re$!tN&bO2S3}Q3P!tHC!#QF$OOS3~fCQ1mfBQ1ifA!tQ'Q3UQ1@Q1O!#nG&!#v\2!#nb,!s82=O1S40O!#nr241!s952Q3VQ1@Q42O2O3S43g01N5g01Nag01OMS44!tW$>!#m@&<!#92,4!s,&6!sk$!sI$!t2$!sp$7!s^,40O1S48!sL&48O2O3Q3WO5S49!s~$6O1S4:Q1`g01OmS4!x_$!s+@g01PZ!#9s$4<!#4}%DO2Q4<O4!s5&TO2S4=!s8/ZO2S4>!sm'!s]'L!s]&S4?!sP+^O2S4@!tE1!sV'P!sV+A!#5[&}O2!sL3H!sL+BO4S4C!t%+`O2S4D!uN7!sa'R!sa+E!s8&XO2S4F!sN3J!sN+GO4S4H!s=&\O2S4I!t%9N!sY+J!s8&VO2S4K!sN3F!sN+LO4O4S4MO4Q1i!wZ=!s_'S!s_+N!s8&YO2S4O!sN3K!sN+PO4S4Q!s=&]O2S4R!t%9O!sY+S!w>'P!w>5G!sL+TO4!w;+_O2S4U!u/?Q!s^+V!s8&WO2S4W!sN3I!sN+X!t++[O2S4Y!s~9M!sV+Z!u+&1D!#<I/0O!#3j&0S4[f8O1S4\!uN5E!sn+]O4!s$%fC!#wk3!}W%kO1S4^!~E+2S4_!#3c1O7S4`!#;l%1AO1S4a!t6$AQ43O2S4!#EL%4ag01QGS4cQ1WQ1mO2Q4bO3dS4dQ1wQ2]Q44O2S4eQ!#e\%1RIS4fQ43O1Q44!sP$g!t5%g01SIS4hg01SiS4iQ1!tg$jO1S4kQ3\Q4jg01TUS4lQ!sD$Q49Q4:O!t-$m!t]&kg01U5S4n!t0&m!t0$og01Uf!tp$!uT%fAQ!#:o%}Q3tO3!#:4+vQ4\!#3D$WOS4pQ!t^$XWS4qQ1!w$$lQ!s1$g01Y@g01YiQ1>!wN$7f0!{d=!s+%]!wq&UO2S4r!#4#$4YQ4ZO4S4sQ!z>,!yx&!#9#%cO2S4tO2Q4XO4S4u!ym+aO2S4v!s['QQ!|#,SQ4WQ!{G%S4wO4S4x!}TB!#5_%S4yQ4>Q4?O4S4zQ4@Q4CO4S4{Q4DQ4M!yn$5fD!v]&1m!yw&4:O2S4|O3fCQ1iO5fBO4!#tP&Q4pQ1_Q4`O2S4}f0g01ZYQ4}O1O;S4~!#H0%3O!wS$QQ3TQ!#K#%!#t|%!#K#%!#t|'3S50O2S51!#K+'4h!s/$;O2S5!wi$!s4$f0!|U09O2S53O2S54O4!sK+!#IP+c!t1-2S55Q54O4S56!#J''57!#J'2bQ5!sT$Q57Q1wQ!tJ-!sJ/!s}-Q3cO4S58!zl%52Q58Q58O3e!#Bo3}O2!t''3q!t7'6g01\:S59g01\bS5!z~%!#Bj&50O3S5;O3S5<g01]N!sD$T!s>$O6S5=!tB&!tr+5<!t^$!tS$2eO3S5>Q!#B>H!{NBBQ4F!{D&@Q4AO4S5?!zq&bO2S5!#;~'y!{N0e!w@%A!z<$O4S5B!s[&dO2S5C!zv:K!zv%5DQ4IQ4JO4S5EQ!#<-+!#;h&1O2S5FQ4G!#5q$!{tCW!s|&G!|c$SO4S5HQ!|z,NQ5AQ4P!tu%I!t1&cO2S5J!sw:!~M%S5K!~P+5L!~P1i!~>$O4S5MO4S5NO4fGQ1gfFQ1ifE!#EOE5!#<3'!~K/{!v'-HQ!#>6+!#=v%Q4[f9O1O2Q!#=`$!tP%PfDQ4_!~'$fB!#EGA<!#E20!$5C:4Q1=!#E'%5Q!#E>35R!s95S!#EQ%5S!~T%Tg01_3Q5:!#Dg%!#D_'1OQ!sf$2O3!sA7Q!sA&50O4S5UQ4:!{&:!#7%655!#6w%O4!xn$w!yR0!v{C54!vw0fD!#=#3<Q!#<w/5V!w;2O7S5WQ1wQ!#<o'5TO2S5X!#<o&Q!#<j$4_O2Q5XO3dS5YQ!#<_&Q4fQ5T!#<Z'5Z!sp$!#<=%Q!#<8'!v3$O4O2S5[!#<8&Q4n!sa%5[!sa$\g01__S5]Q52Q52!#7|%!~kEL!}Y'!}V,^!}V5g01aAQ!#7^%O3O2!}`&Q!#33+!#:+$!s2%AQ4FQ4B!zk%_!~,5!|j&uO4S5`Q!#;j:!tH+^!tH1T!wv+EQ5VfDQ1ifC!}7-2i2f1t!}+$f!#6M,9Q5:Q4tQ5;O3Q5!u3$6f0O5S5a!#Ya'b;Q54fW!#^_+!#:E'g01c\S5b!#:M%:O2S5c!#8]$fXO2S5d!#5u$e!#Z&'3N!x&$!#f4$FQ!#9l'5bf0Q!sU%Q!sU+dQ1w!sI/Q53!t'&WO2S5f!t'%gO2!#9x%5!x|$hg01d9Q53g01edQ1Cf9Q1Fg01gBS5ig01ghS5jg01hNS5kO3S5lf0Q5lg01i4S5mQ5iQ5j!s+$ip-0f0g01iPS5nQ21Q5nn0112V00030!s#$i2g2e!#i?$gg01imQ5kf0O6Q5ng01jIQ5nf0O2i2h1HpB212hi2i3Heq!s3$i!#?V$g01jh!#\T$O2dO3O2!#W0$!us0hQ!ui%Q5gO3eQ59g01kDS5o!we%3S5pg01l0!wt&O6S5!#kj$;Q5pQ5gQ1;eO3S5r!#;xhXQ4O!|3&UQ4VO4S5sQ!#9B'5K!#;n/!wr&tQ4ZO!#L0+eO2S5u!sX'!#:K1F!#:K%!#;?D!#=O2v!}8-yQ5t!#=3'wQ!#=%'!#<_2i!#<U'O4fHQ1gfGQ1ifF!#5&-x!#:e<y!ti6!#3:6!#BC+d!#CB0z!#3E'S5{Q5@Q!#3%0!~pC!y='cO2S5|!~o-S5}O4S5~!~u7!#;c<!$I}1!sA8!s2-3RO1S6!#Z;,S61!#;b362!s953!#;u%63O2O3S64g01mSQ5o!#Y^+60O1S65!#;b+!sn$!#;},!#ZG,!tD$!sA,!s\+65O2O3O4S66!#<85!w6%!s8&!#7X0!#;X%eO2!#7`%!wZ%!vr$67fE!#;a34Q!$Ll,68O2S69!#733S6:!#;d/64O2S6;!#;d15VO2Q6;O3dS6<!#;d/64!#;d'6=!#;d8!u_$O!s~$>!#;d-!sa$6>!sa$?Q5]!yQ$;!#;_KT!#E<&!#E9&!}i0!{H2e!{H,S6@O2S6AO2!#EX&6BQ5JQ5!#Yy5!#G16Q3{!#<MD!tM08Q1Cf;O2S6CO2S6D!x0-S6EO4fFQ69!#dO4!~/%fQ59Q5oQ5|fXO3Q5ef0O5S6F!#67%5yQ!xk$!xI4!#ce<<!|eL4!|z=<Q!#b{$!ys%G!|W/H!s3/IO1!s$AS6J!}/'J!}/%Kg01n?g01nk!#Ee5!sx$!|f,1OQ3S!#RD$!sF&H!sF-3!}i&L!#D`/!u?+!u-/!tZ%MQ3VQ6LQ6M!tZ%NO4S6O!}_&!w/$2]!#?p$o]S6Pg020;S6QQ1:Q5zQ4tO3O1S6RQ1mQ1gn01!#=-$20000S6S!}46T!}41KO2S6U!}4269O2Q6U!|7$V!}41K!}4,W!}4:O!}4+X!}40KO1Q6X!sa$Yg020h!}3<!|-%!{x&L!#Y^:Q5bQ6!#T/%fY!#t~%6Z!#Iu'!|l%6EO4S6[fFf0!{X;X!w&%Q6R!#Xu%69Q3sQ6L!s2$NO3O3!s?,4|O3!w--101Q6Sg022JQ6RQ68Q1lQ1fQ4:!xD$N!#r;%1lO2!s1'fO2O9O4S6\Q3mQ2]Q6RQ44g0240S6]!w2&!xY$4KS6^!#Cf&z!#Cq'4t!ua%_O1S6`!wU$S6a!s_'!sW'6AO2S6b!#WG&{O2S6cO2S6dQ2^!$ZH&!s['_!s:$!tJ+Q6dO1S6e!t&$!sP%g024hQ6_!$S4&Q1T!t@+!$Fl$S6f!sl+11f2f1O3S6g!t7'u!sU,2f1O2S6h!tW-S6iQ6g!sI,3f!uY$j!sI-g025J!t9%f0n20!wK'1!{T$00!#E^$5i2j1n!s1$j!tx&6ipB112!$Z3$jf0Q6bQ6c!$1;/dfeO2S6k!$1;-6k!#7j'3S6l!$1;J6k!s`$!xZ$6kO2S6m!$1;-CO4S6nQ6l!$8?6!$8E@xQ2=O3S6oO3!$8B%!sP2v!$B,3xO3Q3=!{$$!$8t0!$8v-A!sT$!s+%BQ11f!}s$pf2Q!$RA'f!sA'3O2S6qO4!$9Qf!$Qb$6O2S6r!s4'<!#;{'sO3S6t!$9lO!$@dCSQ!$36$6s!$36$6u!$36&6v!$C}cSQ6r!su+w!su,!tcE!$;/'S6xO8O8!$43Hi2k4__x!#He$ki2l4__x!$Nr$lQ!yg0!{L'!|c$!{;,!}_&1Q3L!s3+3f5!s2-4!$fP9!$4`'!s+$k!s+$lf0fhfi!#3v%!#Lh$hO2S6y!#4g'!#AT'i!#Iv-O2f3f8f9O7!$5H;!$R8$hO4Q6a!#:+&6RQ44O3eO4!s7&44Q6RO3Q5m!s4&2]!$QnI!#D#APQ4Y!#D#%vQ4NO4Q!#Nv+G!#:0%6yO2S6zQ4SO!#OI+gO2!sv7<!#PK36{!#PK/5F!#P9%!#OeD>!so&DQ4EO4!#OI,DQ6zQ4J!t\-fO2S6|!sF'!#P603i!#P6%O4O4fJQ1gfIQ1ifH!#cMD!v_95?Q!#g]9Q3Cff!#GD-}!#:l$~!tP&!#Q]<!#>90!#Fd$<O2S70!#>C%Z!ye%!#P\+71O4S72!#PY,I!#?@G70!sl%!#f^$73!s,%4fG!#>h$f0!#BN6!#fw:0S75g025j!zIfG!x`@!u9-fg!vt$76!xr'!xh;5F!xh+!z&3!zT276!#Wg&!#W]:3i!#W]'O4fIQ1gfHQ1ifG!y\I6[!$108g027HS77Q!vU7!z=:!#Z+;Q3Cfg!#4,0!uMD!z77=O2S78!z7&[!z7,!#OH$79O4S7:!z7-w!{>H78!z}0;O!#Z0;Q!#Z04Q6ZQ!vD,!v;'7!#nU9!#U`3BQ5CQ71!#U<%!#o5CQ6DQ!#@W:2?!$JoY!$I%B!#;r,!$W-S!$GZ$Cf!$iv-7<f2!#;&,!$HX-hfif3!#9p%!#:25!#DS&@fd!#9j$11Q6}!#<]&!zU-!xt/!w0&v!#5r53fO2S7=!#5[,7;O4S7>!xo<!{_G7=!{C-79!xJ%!sz=!xJ&UQ1w!u:12!u:4!|116~!{`&Q5JQ!#6-$!yT:2fef0O6!#=g&!#4J$PQ!#R1$6AQ3{O3O1S7?!sL-BOBi2m3sfE!s7$mOB!s-1i2n4EUc1!s4$ni2o3EUe!s3$oi2p3EUc!s3$pi2q2WM!s2$qi2r2MU!s2$ri2s3CB!$jP$si2t2H!%-V$!#mI$0!#K:$!#K8'1012!$H8%!sX$gi2u2MI!sR$ui2v2HB!s2$vi2w2He!s2$wi2x2Hc!s2$xi2y2H!$|]$!$yP$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!tL%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!u&%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$VQ10Q1n!#EK&;!s%y!%##8Q1JfS!#YL%!$~{3!#OP,r!sU,XO1O1S7@O1S7A!%#%-3CQ3CQ1IfX!$|Q+!#G],2O3S7B!#OtJ1r!s%$xQ7A!$}~0Q3Cf0!#48-!ww%1S7DQ7D!tM&O1S7EO1S7FO1Q!$~zN{Q7@Q7F!sZ'!s]+J!s]&7Dg027bS7G!v%&Q7E!sS>Q7GfX!v1+!%#|&X!v+$<!s$%f4O4Q7Bg028FS7HfYO!$~8'IfY!v`%!#RO7!#Qz&6o!$cO;!#QQ$Cf1Q6qO4S7I!#Q4`}Q2YQ6s!#N2&7J!#Oa`R!#Pf,u!#Pf$7K!t'+L!t',[!#O@J!s+$k!vB,34!z\'G!#Y2$!zb$L!yT/MO3S7N!$yZ%2!#ON$Nf2f3O2S7O!$\g3!#O#1f0Q1If]O1fZf[f3f4!$\l6i2z4cstr!s4$z!s+$bO2Q!$y5'2cQ!$us&2fQ2gQ2jQ2lQ2mQ2nQ2o!$k%12q!}A,`!{P%PO1S7Q!$tA-!}A+`!}A=R!$tZP2sQ7Q!sH/!|~+!tT&SO1S7T!|~UPQ7T!|QA!ua&Q7S!|yB`!ui+!|y'`!|y0<O4Q7RQ7Hfa!|t/a!|tF!$v7-1JQ2u!yU%UQ2y!#[j3S7V!}:+!}&E!|UE!{r-32!{r^7NQ36Q35!$sG+4O2S7WQ1Nf4!$e?%S7X!#W`7!{e>eO1fbfcf3f4f?f@!#W5;!{a,!$s>33:!{;,a!ye%YO1S7Z!$sI-!{;+a!{;=[!$sbP3<Q7Z!{;8!tT&\O1S7]!{;UYQ7]!{;EaO1Q7\!{;Ba!ui+!{;'a!{;0=O4Q7[Q7Hfb!{;/b!{;L7UQ3>!{'4!#cm76q!#cc2!s2'!#9Pfr!#c5f!$vo$!#9M$!#9S%rQ2UO3!s'$!$uo3@!#9Rf1f2O2Q7MO3Q33Q7WQ!|SUfO1fd!|S&@fA!|SKQ!$uk-3E!|T,b!z~%^O1S7_!$uv-!|T+b!|T=`!$v7P3GQ7_!|T8!tT&aO1S7b!|TU^Q7b!|TEbO1Q7a!|TBb!ui+!|T'b!|T0>O4Q7`Q7Hfc!|T/c!|T=!#83,!#BG,!|6+3!|&,!|+h!#lV%=O2S7c!#lFgR!|737c!|7>K!#9onQ3Cf4!#Be-dO2Q1NQ7d!$x>>!|M>g!|M$e!|M$AfB!|MGMQ3xQ3y!$&}%3|Q!$gd943!$Y7$Q4`Q4dQ4gQ4oQ4~Q5=Q!$On'5OQ!$J%95T!$Dc$Q5WQ5YQ5ZQ5\Q5aQ5qQ!$;Z'5yQ!$6&964!$0c$Q6:Q6<Q6=Q6?Q!$,%E6K!$#5$Q6TQ6VQ6WQ6YQ!#{~-2^Q!#{y+`Q2^O3S7!#m8'd!#z^,!s:'_!s:$!s4'e!#yV08k!#{$8f!s[$g029LS7fQ6gO1S7!#zx&7fQ1uO1!sR'h!tC-S7hQ7!#zt'j!#|=09e!#zkCX!#3V'!{>$h!yA$X!s+$1!#zf46k!#66+g!#4`$iO1S7j!#zq-!#66'g!#66-S7k!#690!#{5Q6mQ7j!#697!tW&mO1S7n!#69TiQ7n!#69DgO1Q7m!#69Ag!ul+!#69&g!#69$S7o!#6<%CO4S7pQ7lQ7Hfh!#6?-h!vD%q!#}L<!#?v6!#}X5!s/%;!#}:,<O3!s$'!#@JGpf2!#|{%5O2O4!#Rt%!#7Ak3RO2S7!#@Rg!#}U$!#7A/!#@R=!t0:!#}0D!#|[+g02:F!sJ9xO6!#|I$!#8LN!s+$li2{4__x!#`4${!xa11Q7W!#Aw+4f3!#TK%Cf5!#?|8!sS%f2Q7d!s3+4f6!s2-5O3Q5n!#90=!#967!s+$l!s+${!#9B$lO1fifj!#}#/iO2!#||4j!tn-!#||$4f9f:O9!#9sA!#}++7e!#}+,2^!#}+-2^!#}+-2^Q75ffQ6@fd!$}I76ZQ6D!$};D!${q$g02:j!wD,dQ6@O2S7s!#5]$!#4%&t!#5U'7sQ7kO3!#51J7sQ7s!#34%7sO2Q7tQ7k!#4pQ!#4L&kQ!#3l$Q!#3f/!#3W:!#pO,!#^+a!#Jf$!#]#'!$,mI!%CB&!%;e%P!}g%3Q2SQ!$/Z'!#A}X!#I7%A!|4&!|&-S7u!|75Q1Gf1Q7uO2Q3L!#q`6!#At-lO1fjfif4O4!zyB4!wMD!#7&$!#7$+BQ11f!tt$v!wVD!%@++3J!vDC!t;$KQ1L!%[7$KQ1LQ7<O!%Zs/f0fjfGO2!uKA!uIS!u?E!%HT,30!u?HNf0Q1RO2Q3B!u72ifF!u7D1!#BR$KQ6}!%yh+eO2O2fBf1!$<_/ffgO2S7w!#A$+i!~L%xO1S7y!~Q,w!#A$+i!#P8<z!~rLwQ7w!~r'wO2Q7y!#A,7!t\&{O1S7|!#A,TxQ7|!#A,DiO1Q7{!#A,Ai!uq+!#A,&i!#P@/EO4Q7zQ7Hfj!#A#-j!#P@<!y_4!#4PD!%HsU3I!%O&0!$<-CZ!#lB-}!#5A-!%hTW!tL17}!#5G[!{8$7Cf1O2Q2aO2!%fG'2O2Q!#kb/!#5'3fkf6flf5!#4~C2i2|2Hx!tJ$|!y^%f?OWQ!#|52!s0$!#|-3!s+$n!s+$o!s+$!%i6$!$e<$!#l^$s!s{$!#{WI!sL$u!s+$v!s+$w!s+$!tm%!#{9~!#{9~!#{97i2}2I!t$%}!s+$Wf0!%in%Wo").
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Definition mstrnlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (r : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - ISTRNLEN_DEPTH, bv_unsigned sp)] m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp).

Theorem musl_strnlen_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (s n : Z) (buf : list byte) (lo : Z),
  a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 n ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ISTRNLEN_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp < 2^63 ->
  0 < s <= 2^47 -> 0 <= n < 2^40 -> s + memchr_chk 0 n buf <= 2^47 ->
  bytes_at bsegs m s buf -> memchr_ok s 0 n buf -> (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s) ->
  chk_ok m s (memchr_chk 0 n buf) -> m2s_cells m -> icells_mc m -> mem_inv bsegs m ->
  evt bsegs (mstrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (strnlen_res n buf) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc2394) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros -> -> ST LO LOLO SPH S0 N0 SH BUF OK SEPS CS M2S IC MI.
  unfold kHighShadowEnd in *.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(usp - 2240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU32 : bv_unsigned (Z_to_bv 64 (usp + -32)) = usp + -32) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  do 10 lstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CS1 : chk_ok mm s (memchr_chk 0 n buf))
      by (apply (chk_ok_agree m mm s _ CS ltac:(lia) SH);
          apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [lia| exact I]);
    assert (M2S1 : m2s_cells mm) by (destruct M2S as (M1 & M2 & M3); split; [| split];
      [ apply (rw_cells_agree bsegs m mm _ _ M1); [| exact WM]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M2); [| exact WM]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M3); [| exact WM]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia ]);
    assert (IC1 : icells_mc mm) by (destruct IC as (G2 & RM & SHC & AI); split; [| split; [| split]];
      [ apply (ro_cells_agree bsegs m mm _ _ G2); apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (ro_cells_agree bsegs m mm _ _ RM); apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (ro_cells_agree bsegs m mm _ _ SHC); apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ AI); [| exact WM]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia ])
  end.
  call (imemchr_spec RIP); [reflexivity| reflexivity| reflexivity| rewrite EU32; exact ST| lia
        | unfold kHighShadowEnd; lia| lia| lia| lia| lia| exact SH| exact BUF| exact OK| lia| exact CS1| exact M2S1| exact IC1| assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU32 in H; rename H into ST1 end.
  unfold strnlen_res.
  destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [i|] eqn:FB.
  - destruct (find_byte_Some _ _ _ FB) as (Hi & _). rewrite length_firstn in Hi.
    assert (Er : memchr_res s 0 n buf = s + Z.of_nat i) by (unfold memchr_res; rewrite FB; reflexivity).
    rewrite Er.
    assert (EUr : bv_unsigned (Z_to_bv 64 (s + Z.of_nat i)) = s + Z.of_nat i) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
    lstep. if_false. lstep.
    replace (s + Z.of_nat i - s) with (Z.of_nat i) by lia.
    do 5 lstep. release_frame FR ST1 usp. lstep.
    unfold mstrnlen_post. sys_finish.
    + rewrite EU. eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
    + rewrite EU. assumption.
  - assert (Er : memchr_res s 0 n buf = 0) by (unfold memchr_res; rewrite FB; reflexivity).
    rewrite Er.
    lstep. if_true.
    do 5 lstep. release_frame FR ST1 usp. lstep.
    unfold mstrnlen_post. sys_finish.
    + rewrite EU. eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
    + rewrite EU. assumption.
Qed.

Lemma istrnlen_rip : forall (sp p len : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - ISTRNLEN_DEPTH -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= p -> 0 < len -> p + len < 2^63 ->
  acc bsegs m p len -> rng_ok p len -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' a0 a1' a2' a3' a4' a5' a6' a7'
                    s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 0x47770) fc None m' (seg_rom bsegs)
      /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -2144))
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 len) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 p) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4785c) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN AC RO M2S MI.
  idtac.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2144)) = sp + -2144) by (apply unsigned_lit; unfold kHighShadowEnd in *; lia).
  destruct (RO N0) as (RIM & N40).
  do 4 lstep.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  do 2 lstep. lstep. if_true.
  apply evt_done. do 22 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST1].
Qed.

Lemma istrnlen_chk : forall (sp p len : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - ISTRNLEN_DEPTH -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= p -> 0 <= len -> p + len < 2^63 ->
  chk_ok m p len -> m2s_cells m -> icells_sn m -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' a0 a1' a2' a3' a4' a5' a6' a7'
                    s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 0x47770) fc None m' (seg_rom bsegs)
      /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -2144))
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 len) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 p) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x47728) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST LO LOLO SPH D0 N0 DN (AC & QW & RO) M2S (G70 & G2 & RM & RS & SHC & AI & ISL) MI.
  unfold kHighShadowEnd in *.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  lstep. lstep.
  destruct (Z_lt_le_dec 64 len) as [BIG|SMALL]; [| destruct (Z.eq_dec len 0) as [Z0|NZ]].
  -
    assert (EU65 : bv_unsigned (Z_to_bv 64 (len + -65)) = len - 65) by (apply unsigned_lit; lia).
    lstep. if_true. lstep. if_true.
    apply (istrnlen_rip sp p len); try assumption; lia.
  -
    subst len. lstep. if_true. lstep. if_false. lstep.
    apply evt_done. do 22 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  -
    assert (EU65 : bv_unsigned (Z_to_bv 64 (len + -65)) = len - 65 + 2^64) by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_eq by lia; Z.div_mod_to_equations; lia).
    lstep. if_false.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    do 11 lstep.
    unfold al8, shad, SHB in W1, W2.
    assert (E1 : Z.land ((2147450880 + p ≫ 3) mod 18446744073709551616) 18446744073709551608 = 8 * ((p / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land ((2147450880 + (p + len + -1) ≫ 3) mod 18446744073709551616) 18446744073709551608
                 = 8 * (((p + len - 1) / 8 + 2147450880) / 8)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (p + len + -1) with (p + len - 1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    lstep. lstep. lstep. lstep.
    if_cases K.
    +
      rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      replace (2147450880 + (p + len + -1) / 8) with ((p + len + -1) / 8 + 2147450880) by lia.
      replace (2147450880 + p / 8) with (p / 8 + 2147450880) by lia.
      pose proof (acc_shadow_bytes m p len AC ltac:(lia) D0) as SB. unfold shad, SHB in SB.
      destruct (SB ((p + len + -1) / 8 + 2147450880)) as (bl & BL); [Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      do 6 lstep. lstep.
      if_cases K2.
      *
        lstep. lstep. if_cases K3.
        -- apply evt_done. do 22 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (istrnlen_rip sp p len); try assumption; lia.
      * zify_cond K2.
        eapply evt_cut.
        { eapply (istrnlen_loop (Z.to_nat ((p + len + -1) / 8 + 2147450880 - (p / 8 + 2147450880) - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
          - Z.div_mod_to_equations; lia.
          - Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. Z.div_mod_to_equations; lia.
          - assumption. }
        intros ms' (a3' & a4' & ->).
        lstep. lstep. if_cases K3.
        -- apply evt_done. do 22 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (istrnlen_rip sp p len); try assumption; lia.
    + apply evt_done. do 22 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

End WithRIP.
