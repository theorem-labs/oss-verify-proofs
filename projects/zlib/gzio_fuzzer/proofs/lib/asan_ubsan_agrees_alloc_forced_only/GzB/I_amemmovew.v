(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_memcpyw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 179 of its 319 lines of code are new or changed and 399 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_amemmovew.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import R_imemmove.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_I_amemmovew () := KReplay.lz_vm "#$/@I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vX<6option00!sH25Logic2eq00C56Stdlib6ZArith6BinInt1Z3sub!sC<6of_natK!wy@2!se<2le!w3>Z01!s`>t!u$=pow!s}@2!u}83and!v@<x00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem8bytes_at!t's6ImageA5bsegs!we<4list!zl/!sF81!upw7mem_inv!t&s4Exec3evtI!|l:?!s<2>!||$!sE+=machine_state!xdu6MState2MS!t$s5Frame3mkRC!#5:?7Z_to_bvK!#34B2!tpo6Common8PropExec7seg_rom!#3A@1C4!~C&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!~978iff_reflK!#5q:1!t'Eapp!#4<;>pow_pos_nonneg!#3f74True!#7&=:pow!sf+!t[4:ZM!tf,!s_$!wr$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#7J?3!t6K2!u\N!#;h<!#5@$!vP76VarMap1t!ta8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#AX/!u|3uni!t\?4kind01!t|F4K!t|L1!y?>5PExpr!yb@!sI&!{#E3Op2!t;G1K!v=A!uuG5!t\I3!sMI5!x><8B!t@&!sH6!{k-CZ!sT$Checker_sou!xs?bool!#G+-!sF81!t@A=!t@0!sR6!{c&4find!#9^n1B5I_qck>ro_C1_of_bytes!#?MsStep8ro_cellsI!#=arCells4cell00K!t'~4!#?kx:munch_refl!#@tyiv!t$z5!u1$!v5zwmono!v5~5!t/$!#F1y<unsigned_lit!#6ED7!#E\@;bv_!sw'!#O0<add!t8E3!#C_8eq_ind_r!#FD~6v_addi!uaA9bv_!u_%K!#V{C1!sqAD!#I2%_obligation_1C!#LXYov_read!#5w$!#J+C1!#WUH4zext!u;A:bv_extract!#Ya?!uOL6BvBase@le!uB%_to_word!#Qnv3zxbC!#78w6c!#:Hw3MemAzext!w:'!vB$!#;Vw@!#;V&!yn%!#W|t!vG%7cell!t+|5csize!#3Y76eq_sym!whw2wa!wYx=wa_of_!#3=%!#6#;trans!#7,;7add_0!#6Hp!tp+D!#9M'!#52&add!#3G@6!sK'!#4?Gsext!#8R~9b_add!t4s3Lib8StepFast<sf_load_goal!t4|;sf_evt_stepK!vz@5Instr5instr06!sRHmsize!#Mr>bool02K!xBItree!sSQ!#;lZ:fetch!#9E$!shY8is_ecall!#N0<prod00I!w:M!#N\=!sr$!#=CBDecodeC:d!s-$_any!yl|?sf_install!{&$K!vdY>!#en&result01!vLA3Sem4core00K!sOJ!#@oI9bvmap_se!~M}7s!#bq&!y#L8!sRHaluop!#l>t!u/+8sf_congTC!w:D5alu64!#7>~8alu!#Hl$!t3~4v_or!#L-<lor!w_N9!tx~c6alu_!t]J!yj%:!sRN5!sRG;branch_cond02!#}_;4negb!}CI6bv_eqb!{7~!{7%1!#=q~_!v5&pc!#B~75proj!#|2<3eqb!#_F'4Bool!s'$>negb_false_iff!#}X<eqb_eq!#Fn;!#`,q3!#wI&8evt_done!#q-9x!#~;44Znat5Nat2Z8inj_succ!sJ>9i!#q&&!v=6=!v=$tru!v<%!tR73no!$#J<7eqb_neq!#g2E7!#rQ75False!#kq7!#sc-;!#u7%_rev".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
Local Ltac zidle_nspz H A SP := lazymatch A with context [SP] => fail | _ => zidle1 H end.
Local Ltac zidle_beginz SP n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(SP - n, SP)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : ro_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u32arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u64arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : bytes_at segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8ro segs m ?A _ |- _ => zidle_nspz H A SP
    end
  end.

(* asan_inited, read through its GOT cell *)
Definition amm_inited (m : mem) : Prop :=
  ro_cells bsegs m 0xc95d8 [C8 (Z_to_bv 64 0xd2a59)] /\ ro_cells bsegs m 0xd2a59 [C1 (Z_to_bv 8 1)].

(* the byte-exact checks' loops: OR each shadow byte of [c, e) into a5 *)
Lemma amm_loop_src : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at bsegs m x [b]) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a5' a6' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 e) (Z_to_bv 64 e) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x57820) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 c) (Z_to_bv 64 e) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57810) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_I_amemmovew ()) [] "#&&=p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000OQ!s-$10S11Q11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%vg003YQ!tn$4ES1=!te$!t]&>O1S1?Q1<O2S1@Q12Q13Q!td%AO1S1B!sf%4jS1C!sD'!u4$DO1S1EO1pB1!v?$Fg005LS1G!v7%5fS1HfPfQO2S1Ig006CS1Jg006cS1KfRO1O1O3g007BS1Lg007^S1MfRO2S1Ng008<S1OfRg008Xg0095S1P!u-/QQ1PQ!vW%!sZ$SO2S1T!tJ%9SS1UQ1LfUf0O2Q1Of0fTO2O2g009nS1VQ1EQ1Eg00:HS1Wg00;eS1Xf6f2g00=BS1YQ1Ef0g00=bS1ZQ1EO1S1[O3S1\O4i201bpB0120O2!uu%i211xpB1121S1]g00>BQ1Xf4O2S1^g00?^S1_Q1Xg00A7S1`Q1V!wd'!s/+GQ1`!tO$B>S1ag00CXS1bfWfVfUfTfSfRfQfPfOfNfMfLg00E2S1cQ1;fXO2S1dQ1df1f0fIfHfGfFfEfDfCfBfAf@f?f>f=f<f;OOf:Q!s\$Q!vn&!s%/=!s87!s%+4Q1>!w}$!s$2S1e!s73fO2S1gf9g00EXS1hQ1<O1S1if8g00F:S1jQ1XO1O7O3i223a6'!vn$2O2i233a5!s5%3O2i243ms!s5%4Q1aQ1b!v&5fKfJfI!uM%fVO2!s0&UO2!v%?f:f9f8OOf7!v/:!ui%!uR$S1kO1S1l!uX,mO2S1nf6Q1if5Q!uF-!y#%!s+;i251m!y?$5i262fc!s2$6i271F!s1$7i282t6!s2$8i292t5!s2$9i2:2t4!s2$:i2;2t3!s2$;i2<3s11!s3$<i2=3s10!s3$=i2>2s9!s2$>i2?2s8!s2$?i2@2s7!s2$@i2A2s!t<%Ai2B2s!t<%Bi2C2s!t<%Ci2D2s!t<%Di2E2s2!s2$Ei2F2a!sn%Fi2G2a!sn%Gi2H2a!sn%Hi2I2a!sV%Ii2J2a!tw%Ji2K2a!tv%Ki2L2s!s>%Li2M2s!s>%Mi2N2t!sb%Ni2O2t!sJ%Oi2P2t!sJ%Pi2Q2tp!s2$Qi2R2g!s2%Ri2S2s!s2%Si2T2ra!s2$Ti2U1e!s1$Ui2V1!wE%VS1oi2W1k!y}$WQ11!s%$<!s%y@Q1BQ1F!~O$1Q1IQ1JQ1Kg00G^S1p!yt%qO3Q1NQ1TQ1]Q1^f1fVg00H=S1r!s^'HfUfVO2S1sQ!sU%!s=%s!{,$5O1O3S1tg00HdS1u!uI'GQ11O1Q11f0!ub$!s9/!#6:$II!s9%f1f0O3S1vO1i2X1y!sU$X!s[%S1w!t7$sg00IgS1x!tH%O2S1yQ1q!t,0P!#7X'zg00JAS1{Q10!t^'1!us$J!sX0!s1-0Q!t&&Jf0O1O2!tM'|Q1KQ1pO!t-+!sN'!t<&2O<S1}O<f4O4Q!u|$JfQ1QQ!#8y$~Q1OQ1MQ1QO2Q1L!s1$RO2!s<'S!#7{&!#:x%20!sK'QO2S21g00KNS22g00Kj!s|%f1O3pB0!~>$Y2Ha!tv$YS23Q21Q2!t3+!t$/!sF$4!u{'Yg00LNS25g00M:S26g00MfS27!w[%NOS28!s1%O!s-'Y!ua&S29g00P7S2:!sq$!v7%O2S2;O3S2<Q!s>&pO2S2=O3S2>g00P`S2?O2Q1ZQ2!yC%2@g00QLS2A!s8$g00QlS2B!t<%RJS2CQ11f2O2S2Df!s:$hS2E!yS$O4S2Fg00SFS2!ye%g00SdS2Hg00THS2I!s;'U3S2Jg00URS2KQ2Kg00V2S2Lg00VRS2MQ!sQ&Q2JQ!sG$Q!sB$W6S2N!tX%WaS2O!s1%XDS2P!uR$4!v&+QQ!s9&5O2S2RO3S2Sg00XgS2Tg00YNS2U!y@0S2VO4g00Z1S2WO7S2XQ1hQ2K!t}$ZQS2Y!tb7Q!ty9Q!tt$Q2Rg00[5S2ZQ2RO4Q2WO7!sXG\S2[Q2Q!sX&O7S2\O8g00\C!sa,LO2S2]g00\ef0f2Q1xg00]WS2^g00^7S2_O2Q1GQ!s6%Wf0f2O2Q2_O3dg00_C!us$Mf1O3O4S2`i2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x1!{G$]i2^4__x!}M%^!{2'!#4M&1!#B[$!#4<'2aQ!#Bt$1f1!#Bt$!ye&b!{}0]!s+$^f0fYfZf3O3i2_7__arith!tS$_i2`7__sat12!s7$`i2a!s7&3!s7$ai2b3Hk0!s3$bO2Q!#Cx&Q1WQ1Xf6fWQ1\O4!#CJ&S2c!sI37fX!sI-S2dQ1_Q1XQ!#CA>!#@,%YfX!#C;6!#?{%ZO2S2eQ2ef1f0!#@G$!#@3:OOf<Q1gf;Q1if:!#?J0!#Ac$!#A\&!#AU/!#D]7fKQ1d!tQ&WO2!tE?!#AR$OOf9Q1nf8Q1if7!tK/S2ff0!vH,9fZ!vH$S2gg00_bf:f[!xj$4S2hg00aEQ1Xf:f[!#5<$bcS2ig00d@S2jf1O1Q1ZQ2iO!zO&kg00e]Q1Zg00g>S2lO1f;O2S2mg00hX!sS$!s:$f;O3S2ng00j4Q1Xf<O2S2og00kU!s5$f<O3S2pg00m1S2qf^Q!#<%-]f^O2S2r!#<%-2r!zk/sQ!#;|GwQ2r!s`$x!si%O2S2tQ1qQ1zQ1}O<f<O4Q2sQ1~Q20Q23Q!#8B,Q25Q26Q27!sa$8!s+$9Q!#7m+K!#7s'1S2uO1S2vO2S2wO3S2x!s]'!sT$2uO2S2yQ2=O3O3S2zQ!#8'2{Q!#7~%Q2FQ!#7K%Q2H!#4A8!#5Y'!sH<!#4z?QQ2[g00nU!s4$!#6m$QO2Q1!wy$|!#55%S2}!t5a!t#%MO2S2~Q!#6i-S30!t$,!#7e830!#76BQ2[Q!tz,31O7S32O8O8S33O8Q2]Q2`!#63$!#6#$!#5v$!#5n$!#5f/2aQ1Of2Q1SO2S34!#>J$f2O2S35!#5g$Q1Mf3O2S36Q1Of3!sP&7O2S38!#Jf7!#5{-afbf3f>f?O5!#5t$!#5i$!#5^$!#5W+!#TD%o8S39Q1;!~h&^O2O2f^O3S3:Q!|34^f_O2S3;!|3/3;!|3-3<!|3K3;!s`$!|3$3;O2S3=!|3/=O4Q3<!|3F!{]+;!{R$S3>O3S3?!{U2!{RO!xt@O!xz'QO3S3@Q2TQ2V!#=g&!z{B31!{Ea!{:%Q!t<3!zC'A!zCP!xB+0f1O2S3B!x4,Q1Of1!z2&CQ36Q!z3Fc!z3$?f@!z3@!yj$g00obS3Df`!#BR,3E!z#0_f`O2S3F!z#0F!z#/G!z#LF!s`$!z#%FO2S3H!z#/>O4Q3G!z#6!#5wr!#52C!#4RD!y5Eg010?S3I!zd'VO3S3J!#4b'K!siA3J!#5:/O7!yo%L!#54R34Q!#4x,Q3Df3!xY/M!#Mp$3!#Ln$!#Mr0!ys:df3f@fA!#5$DQ!#4{,Q3EO2O2Q3EO3S3Ng010bS3OQ1<g011@!#5H%aO2S3Pg012cQ13!#[0,!#Q[$3Q!s,%Rg013KS3SQ3RQ1Mg013nS3T!s4%O2O3S3UO2S3VO2!#D/&C!#]z$3WQ1CQ2A!#aj$3XQ3Wg014aS3YQ1XfAf0!#=l'4g015fS3Z!tr%6HS3[Q1DQ1;g0173S3\!s1&\S3]Q1Dg018:S3^f0O1O4O3S3_O2S3`Q1ii2c2bsn10112100021112c00Q!t''9:S3af8!wY%b!#Dp%0S3cQ!vA$!va'DfaQ3V!vf%!sA%1fa!}+&!uP%!uH$Q!uC&!vs&0O2S3d!uN,Q!tb$!t\7bO3i2d1z!tM$d!t/$CQ3XO1S3eQ3ZQ3Xg01:RQ2jf7O1O1O2Q3e!tK2f0!t-Be1o!t-$e!uR&3af7O!#Zn$!so$!v2$!u'%fQ!v',Q1x!sD+!sZ&O2S3gO2Q!w^'Q!wY$Q!wT$Q3^Q!#gN$7Q1[O3!wZ%g01;o!sa$6!vC&@Q3P!xa0=U!s=$faQ1YQ2i!ub&!#G,+S3hQ1p!s=+!#X7%3Pf5Q1x!ys$iO1Q3Z!sb,O2S3i!{z&!sE%g01?;Q!so$O2Q3iO3e!sc$!z;,!sT%!s6+g01@Y!w=,3eg01B5S3j!yU%BQ!y2%1J!#V\&3k!tc$g01ChfaQ3kg01EKS3l!yI%!sT%MO2S3mQ3kQ3j!}e$mfag01EiS3nfa!yA%!s?%kQ3m!#7]&kO2O4O6O3O4O<O6Q3mQ!sU&6!zf+!~X&3PO2!zo&g01FJS3o!{$'6g01H4S3p!sN%g01HYS3q!}y$;Q3UO3S3rO3S3sg01IDQ3PQ3R!s>$O6!y?%g01Jj!x1&s!wO,XQ3_!yH$cS3tO5S3uQ3gO3eS3v!yw'uQ3gQ3WeO3S3wg01LPS3x!#PMIcfbfaf`f_f^f]f\f[fZfYfX!|y&dO2S3yQ3yf1f0!#OO8!#OB&OOfFQ1gfEQ1ifD!#PMDS3zQ1b!tH5!#R'$!tN&bO2S3{Q3P!tH?!#Pd$OOS3|fCQ1nfBQ1ifA!tQ'Q3SQ1AQ1P!#mo,!s%;=!s/-=Q3QO1S3}O!#n?23~!s9440Q3TQ1AQ40O2O3S41g01N5g01Nag01OMS42!tW$?!tW$8O1S43!sY$!s7$!sx$!s^$4!sL,3}O1S45!sL&45O2O3Q3UO5S46!sl$6O1S47Q1!t0$mS48Q1<Q!s+@g01PZ!#90$49!#4H%DO2Q49O4!s5&TO2S4:!s8/ZO2S4;!sm'!s]'L!s]&S4<!sP+^O2S4=!tE1!sV'P!sV+>!s8&VO2S4?!sN3H!sN+@O4S4AO4S4B!sB&`O2S4C!uS7!sd'R!sd+D!s8&XO2S4E!sN3J!sN+FO4S4G!s=&\O2S4H!t%9N!sY+I!#7\&{O2!sL3F!sL+JO4O4S4KO4Q1i!w]=9Q3b!w4/YO2S4L!s}3K!s}+M!sP+]O2S4N!t{9O!sV+O!s8&UO2S4P!sN3G!sN+QO4!t$+_O2S4R!w-?Q!s^+S!s8&WO2S4T!sN3I!sN+UO4S4V!s=&[O2S4W!t%9M!sY+X!w-'P!w-5E!sL+YO4!w0%ZO4S4[fC!#v^3=Q!#vI+O2S4\!#3$1O7S4]!#;4%1BO1S4^!t4$BQ4!sV$!#cj%4^g01QGS4`Q1XQ1nO2Q4_O3dS4aQ1xQ2^Q42O2S4bQ!#d?%1RIS4cQ41O1Q42!sP$d!t5%g01SIS4eg01SiS4fQ1!t7$gO1S4hQ3ZQ4gg01TUS4iQ!sD$Q46Q47O4O2S4j!t]&hg01U5S4k!t0&j!t0$lg01Uf!tp$!uT%fAQ!#:4%{Q3rO3!#9Q+tQ!#C'$!~w%WOS4mQ!tb$XWS4nQ1!{2$iQ!s1$g01Y@g01YiQ1?!wP$4f0!{<=!s+%YQ4P!{B%4WQ4XO4Q4RQ4VO4S4o!x6&aO2S4p!z%?S!xX+qQ4LQ4MO4S4rQ!{`,!{H&!#9%%cO2S4sO2Q!{8%S4t!}7D!#5E%S4uQ4;Q4<O4S4vQ4=Q4AO4Q4CQ4K!yz$5fD!vi&1n!y{&47O2S4wO3fCQ1iO5fBO4!#s?&Q4mQ1`Q4!}^$xf0g01ZYQ4xO1O;S4yQ!#=:H!w%BQ!vD&!yV$z!w3&NQ4OO4Q4pQ4r!~3+!v7${!ux:!wm1S4|Q!~^,!~@&Q3yO2S4}Q4U!vw%~!#50Df!vw%50Q4HQ4I!vl&G!tb+bO2S51!sW'!w:%!s2%>Q4}Q4@!t8$52O4S53O4!#?HQ54Q!~n$!~O4!#>Q9!s/2!#>l4!s>+!$,o%S55!#>H356!s957!#>[%57O2O3S58g01\:g01\fS59!#>0%!#>$'1PQ!sk$2O3!sA75!sA,3R!#RY&Q!#P<%!#z0'3S5:O4S5;Q47!y]4BQ!#<4+GQ!#;7+I!|X/Q3Dfb!sx-2S5<O2Q!#:v$!xi&ZO4!#6n5!vB%kO1S5=!u}+2S5>!#6v45?Q1xQ!#6n'58O2S5@!#6n&Q!#6i$4\O2Q5@O3dS5AQ!#6^&Q4cQ58!#6Y'5B!sp$!#6<%Q!#67'!ux$O4O2S5C!#67&Q4k!sa%5C!sa$Dg01]RS5E!us$<!}o&!vT3oQ!#4W+!#4-1f!#3t%!{xE!|X%af9O1!#5-%!#3z&!#3w2S5FO4fDQ5>fCQ1ifB!{X-2i2f1t!{M$fg01_4S5GQ59Q3{Q!#K:'5:O3O3S5HQ5<Q3lQ1<Q5H!#L@3{O2S5I!xU/Q5<g01_\!ss$R!sm$Q3o!xy06O5S5JQ!#X=&aA!#9?%fT!#WG+<f0!t;%g01bbS5K!t@'!ur'!s5$fUO2!yr%L!#Rw-!zB+!s]/8!s]-T!s]'MO2Q5Gg01c?S5N!tV,3S5Og01ck!ti-O6S5P!tk%Q5OQ5MQ1<eO3S5Q!#72h@Q!#7$'=Q4>O4Q51Q4v!#5D'dO2S5!#B594?!s`&!#5~$S5S!}Z-D!#;$/e!up%TQ4F!z2?50!#8W3!#8M+!#8-05T!#7{&5!s,$fGQ1gfFQ1ifE!}c/V!#6i<!#CS1!|:>!#3h0c!#3h0X!#=O+5Y!uP%5FO4S5Z!{p7!#7n<!#7h-!sA84!s81!s%%!#_|$5[O1S5\O1S5]!#7j+^!#7}4_!s95`!#88&`!#7&$ag01eNQ5N!#O=+!t$%b!#7x,_!#8;0!#O~,!tD$!sA,!s\+5bO2O3O4S5c!#8-6!s+5Y!w>&5!#Nu&!#Bp2Q4pQ!w81dfD!#Gp5!#7x+S5eO2S5f!#4L3S5g!#7{0aO2S5h!#7{15>O2Q5hO3dS5i!#7{0a!#7{+j!#7{9c!#7{'k!#7{/aO1Q5k!sa$lQ!#7vA!s+5J!#@@&!#@=3!#@3:!{42d!{4,S5mO2S5nO2!#@U'o!#8mL:!#8m,!wo54tO4S5pO4fEQ5ffDQ1ifC!#8m-!#8h$Q5G!z8$af9O1fUO3Q5Lf0O5S5q!#5G%5WQ!xV$!x44!#Y'<=!|n14!|n4!s85!}F1!|c%S5r!|F/s!s3/tO1!s$AS5u!|v'u!|v%vg01f:g01ff!#Aj6t!|U0!{6%5[O1!#Ao$!sK&s!sK-3!#Yt$5w!{c0!u:,r!t_3xQ3TQ5wQ5x!t_%yO4S5z!}S&!w&$2^!#;t$gXS5{g01h6S5|Q1;Q5XQ3{O3O1S5}Q1nQ1gn010!s#$20000S5~!|r560!|r1vO2S61!|r3fO2Q61O3dS62!|r1v!|r+63!|r:z!|r'64!|r0vO1Q64!sa$5g01hc!|qR!|A-!#=u-:!#=u,V!#=u%66!{l+!}G5!|^'5pO4S67fEf0!{q;X!wD%Q5}!#O#%5fQ3qQ5w!s2$yO3O3!s?,4wO3!wH-101Q5~g01jEQ5}Q5eQ1mQ1fQ47!x^$y!#gn%1mO2!s1'fO2O9O4S68Q3jQ2^Q5}Q42g01kkS69!wL&!xs$lFS6:!uz&5XO2Q5IO2S6;O1S6<!wg$S6=!sW&!sO,nO2S6>!s4&4sO2S6?O2S6@Q2_!$O9&!s[';!s:$!tB+Q6@O1S6A!t&$!sP%g01lcQ6;!$G}&Q1U!t@+!$;]$S6B!sl+11f2f1O3S6C!t7'v!sU,2f1O2S6D!tW-S6EQ6C!sI,3f!xH$F!sI-g01mE!t9%f0n20!wC'1!{f$00!#|h$5i2g1n!s1$g!tx&6EpB112!$N|$gf0Q6>Q6?!#~+/cfdO2S6G!#~+-6G!#7N'3S6H!#~+J6G!s`$!xR$6GO2S6I!#~+-BO4S6JQ6H!$,06!$,6@yQ2>O3S6KO3!$,3%!sP2w!$6v3yO3Q3>!zx$!$,e0!$,g-B!sT$!s+%CQ11f!~,$Lf2Q!$G2'f!sA'3O2S6MO4!$-Bf!$FS$6O2S6N!s4'!#B>%2S6OO3S6P!$-]O!$5UCTQ!$$#$6O!$$#$6!$-I&S6R!$8ncTQ6N!su+S!su,!tcE!$/x'S6TO8O8!$$|Hi2h4__x!#H;$hi2i4__x!$Cc$iQ!yg0!{L'!|c$!{;,!}_&1Q3M!s3+3f5!s2-4!$[A9!$%Q'!s+$h!s+$if0fgfh!$%5-fgO2S6U!#7W&!#A8+h!#IF-O2f3f7f8O7!$&9;3i2j1H!s3$jO4Q6=e!#4Y&}Q42O3eO4!s7&42Q5}O3g01meS6V!s9&2^!$FiI!#:6AF!#Nz+CQ4DO4Q5RQ5S!#Nz'f!#hQ+!#C904E!#OY4!sB%u!#;1%6UO2S6WQ4<!#NmBRQ4S!#Ne%|!tH+eO2S6X!tK:T!#a$/S6Y!#N6,qQ6WQ4M!tC%O4fIQ1gfHQ1ifG!#^{D!#bYL!#=a5;!#=a,W!xw%!#=^'!#QI0S6Z!#QL;!#H&1e!#H&,6[!#>]$\!#Qn%O4S6]!#H&J;!#H&,!#?<0S6^Q51Q52!sx%_fF!#>v$f0!#Bv6!#bg:0S6`g01nA!zUfU!zU,!y32!y%+!xb2!#V$-f!vD%a!xt+!z9=!#WW1!#WM'!#W-16a!#Vt'O4fHQ1gfGQ1ifF!yhI67fEQ1g!#C,3g01o_S6bQ!vG7!#YpG!zI;<!zI-X!zI2!uj1S6c!um<!zI2f!#5;0!v1+S6d!zCK<!zC-!{y3eQ4{Q!#Z$>Q!#Z$4Q66Q!v^,!vU'!{%$!#jQ5!vq3!}<&!#l@%!#k1D!#H~%Q!#@}:2@!$@-Y!$>@B!#<@,!$LES!$<q$Df!$_5-6ff2!#;P,!$=o-gfhf3O3!#:X:!sv&5mfcO3Q6VQ11Q6[!#='&!zs-!y&/!xI%!w@&!#pr7dO2S6g!#5,,h!xs<!x23!z}=6g!#ab/!sz=!xN&UQ1x!u:1!#6[,!#5z$!t&&!#X\06\!#X:%!zy$!yX92fdf0O6!#>0&!tb$5{Q!#Ri%nQ4sO3O1S6i!sL-BOBi2k3sfE!s7$kOBOB!s0%i2l4EUc1!s4$li2m3EUe!s3$mi2n3EUc!s3$ni2o2WM!s2$oi2p2MU!s2$pi2q3CB!$_a$qi2r2H!${q$r!#7p$!#KZ$!#KX'1012!$=[%i2s2e!s^%si2t2MI!sX$ti2u2HB!s2$ui2v2He!s2$vi2w2Hc!s2$wi2x2H!$qt$x!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!tL%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!u&%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$VQ10Q1o!#Eq&<!s%y!$t>8Q1KfS!#Z+%!$t:3!#Ov,s!sU,XO1O1S6jO1S6k!$t@-3DQ3DQ1JfX!$qh+!#H',2O3S6l!#PBJ1s!s%$yQ6k!$s=0Q3Df0!#48-m!sA%S6nQ6n!tM&O1S6oO1S6pO1Q!$t9N|Q6jQ6p!sZ'!s]+K!s]&6ng0209S6q!v%&Q6o!sS>Q6qfX!v1+!$u;&X!v+$<!s$%f4O4Q6lg020]S6rfYO1!$sO&JfY!v`%!#Ru7!#RH&6K!$Xf;!#Qw$Df1Q6MO4S6s!#QZ`~Q2ZQ6O!#NX't!#P/`S!#Q4,Q!#Q4%u!t'+v!t',\!#OfJ!s+$h!vB,35!z\'H!#YX$!zb$M!yT/wO3S6x!$nq%2!#Ot$Of2!#U+$y!$Q~3!#OM1f0Q1Jf]O1fZf[f3f4!$R'6i2y4cstr!s4$y!s+$bO2Q!$nL'2dQ!$k2&2gQ2hQ2kQ2mQ2nQ2oQ2p!$`@12r!}A,`!{P%zO1S6{!$iX-!}A+`!}A=|!$iqP2tQ6{!sH/!|~+!tT&}O1S6~!|~UzQ6~!|QA!ua&Q6}!|yB`!ui+!|y'`!|y0<O4Q6|Q6rfa!|t/a!|tF!$kN-1KQ2v!yU$70Q2z!#\83S71!}:+!}&E!|UE!{r-33!{r^6xQ37Q36!$h^+4O2S7!{X$4!$ZV%S7!%4I>!{e8eO1fbfcf3f4f?f@!#W[;!{a,!$hU33;!{;,a!ye$74O1S75!$h`-!{;+a!{;<76!$hyP3=Q75!{;8!tT&7O1S78!{;T74Q78!{;EaO1Q77!{;Ba!ui+!{;'a!{;0=O4Q76Q6rfb!{;/b!{;L70Q3?!{'4!#d;76M!#d12!s2'!#9PfN!#c[f!$l-$!#9M$!#9S%NQ2VO3!s'$!$k-3A!#9Rf1f2O2Q6wO3Q34Q72Q!|SUfO1fd!|S&@fA!|SKQ!$k&-3F!|T,b!z~%9O1S7:!$k5-!|T+b!|T=;!$kNP3HQ7:!|T8!tT&<O1S7=!|TU9Q7=!|TEbO1Q7<!|TBb!ui+!|T'b!|T0>O4Q7;Q6rfc!|T/c!|T=!#83,!#BG,!|6+3!|&,!|+h!#l|%>O2S7>!#llgS!|737>!|7>L!#9onQ3Df4!#Be,7?O2Q1OQ7?!$mU>!|M>g!|M$e!|M$AfB!|MGNQ3vQ3w!$'X%3zQ!$]]94!$Ok%Q4]Q4aQ4dQ4lQ!$Je'!$Fj<58!$A:$Q5?Q5AQ5BQ5DQ5JQ5PQ!$;?'5WQ!$6`95a!$0{$Q5gQ5iQ5jQ5lQ!$,VE5v!$#g$Q60Q62Q63Q65Q!#|>-2_Q!#|9'6<Q2_O3S7@!s7'@!#z~,!s:';!s:$!s4'A!#yv/21B!#{H8B!s[$g021cS7AQ6CO1S7B!t#&7AQ1vO1!sR'D!tC-S7CQ7B!s@'F!#|]/22<!#{3CX!#3P'!{8$C!y;$X!s+$1!#{-46G!#60+f!#4Z$DO1S7E!#{9-!#60'f!#60-S7F!#630G!#{UP6IQ7E!#637!tW&HO1S7I!#63TDQ7I!#63DfO1Q7H!#63Af!ul+!#63&f!#63$S7J!#66%BO4S7KQ7GQ6rfg!#69-g!vD%L!#}l<!#?p6!#}x5!s/%<!#}Z,=O3!s$'!#@DGLf2!#}C%5O2O4!#Rn%!#7;k3QO2S7M!#7;f!#}u$!#7;/M!#7;<!#JN:!#}PC!#|{+g022]!sJ9TO6!#|i$!#8FN!s+$ii2z4__x!#`-$z!xa11Q72!#Aq+4f3!#TE%Df5!#?v8!sS%f2Q7?!s3+4f6!s2-5O3g023A!#9+=!#927!s+$i!s+$z!#9>$kO1fhfi!#}I/hO2!#}F4i!tp-!#}F$4f8f9O9!#9oA!#j6$jO4Q7@!#}I,2_!#}I-2_Q5}!#j<$!s4%6`feQ5m!$s<:fWQ66!#mr%!$qhDfCg023^!wJ,cQ5mO2S7N!#5c$!#4/&O!#5['7NQ7FO3!#57J7NQ7N!#3:%7NO2Q7OQ7F!#4vQ!#4R&FQ!#3r$Q!#3l/!#3]:!#pO,!#^+a!#Jf$!#]#'!$-;I!%8Y&!%0|%!#]m$O3!sq$!#q7P!|]%!vM-!wP$3B!|:&!|0-S7P!|=5Q1Hf1Q7PO2Q3M!#q`6!#At-kO1fifhf4O4!z}B4!wMD!#70$!#7-+CQ11f!tt$Q!wVC!%5C,3K!vDC!t;$LQ1M!%PN$LQ1MQ6fO!%P2/f0fifFO2!uKA!uIS!u?F!%=k+31!u?HOf0Q1SO2Q3C!u72hfE!u7D1!#BX$LQ6[!%o1+dO2O2fAf1!$=,/effO2S7R!#A-+h!~L%SO1S7T!~Q,R!#A-+h!#P8<U!~rLRQ7R!~r'RO2Q7T!#A37!t\&VO1S7W!#A3TSQ7W!#A3DhO1Q7V!#A3Ah!uq+!#A3&h!#P@/DO4Q7UQ6rfi!#A,-i!#P@<!y_3!#4PE!%>2U3J!%DA0!$<TC[!#lB,7X!#5A-!%]kW!tL17X!#5G[!{8%mf1O2Q!%=c$!%[^%2O2Q!#kb/!#5'3fjf6fkf5!#4~C2i2{2H!#yD${!y^%f>OWQ!#|52!s0$!#|-,!s+$l!s+$m!s+$n!s+$o!s+$!%^S$q!su$!#{WC!sR$s!sL$!$h#$u!s+$v!s+$w!s+$!#{3~!#{3~!#{37i2|2I!t$%|!s+$Wf0!%_#%Wo").
Qed.

Lemma amm_loop_dst : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at bsegs m x [b]) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a5' a6' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 e) (Z_to_bv 64 e) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x578c4) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 c) (Z_to_bv 64 e) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x578b4) fc None m (seg_rom bsegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* the state after the source check (0x5737c) *)
Definition amm_srcdone (sp d s n lo : Z) (gp tp s0 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a3' a4' a5' a6' a7' s2' s4' s5' s6' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n)
                  a3' a4' a5' a6' a7' s2' (Z_to_bv 64 (n + -65)) s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 0x5765c) fc None m' (seg_rom bsegs)
    /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -2144).

Lemma amm_src_rip : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 < n -> d + n < 2^63 -> s + n < 2^63 ->
  acc bsegs m s n -> rng_ok s n -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (amm_srcdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (n + -65)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57828) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN AC RO M2S MI.
  unfold amm_srcdone.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2144)) = sp + -2144) by (apply unsigned_lit; unfold kHighShadowEnd in *; lia).
  destruct (RO N0) as (RIM & N40).
  do 6 step.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  do 4 step. step. if_true.
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST1].
Qed.

Lemma amm_src : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 <= n -> d + n < 2^63 -> s + n < 2^63 ->
  chk_ok m s n -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (amm_srcdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x57604) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN (AC & QW & RO) M2S MI.
  unfold kHighShadowEnd in *.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 d) = d) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  step. rewrite ?EUs. rewrite (lxor_ones64 s) by lia.
  assert (EUns : bv_unsigned (Z_to_bv 64 (18446744073709551615 - s)) = 18446744073709551615 - s) by (apply unsigned_lit; lia).
  step. step. step. if_false.
  step. step. step.
  destruct (Z_lt_le_dec 64 n) as [BIG|SMALL]; [| destruct (Z.eq_dec n 0) as [Z0|NZ]].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65) by (apply unsigned_lit; lia).
    if_true. step. if_true.
    apply (amm_src_rip sp d s n); try assumption; unfold kHighShadowEnd; lia.
  - subst n. if_true. step. if_false. step.
    apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65 + 2^64)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_eq by lia; Z.div_mod_to_equations; lia).
    if_false.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    destruct M2S as (GOT & SHC & HM).
    do 11 step.
    assert (EUe : bv_unsigned (Z_to_bv 64 (s + n + -1)) = s + n + -1) by (apply unsigned_lit; lia).
    rewrite ?EUs, ?EUe.
    assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + s ≫ 3))) 18446744073709551608 = al8 (shad s)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (s + n + -1) ≫ 3))) 18446744073709551608
                 = al8 (shad (s + n - 1))).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (s + n - 1) with (s + n + -1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    step. step. step. step.
    if_cases K.
    + assert (EA1 : SHB + s ≫ 3 = shad s) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
      assert (EA2 : SHB + (s + n + -1) ≫ 3 = shad (s + n - 1)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (s + n - 1) with (s + n + -1) by lia. change (2^3) with 8. lia. }
      rewrite ?EA1, ?EA2.
      pose proof (acc_shadow_bytes m s n AC ltac:(lia) S0) as SB.
      destruct (SB (shad (s + n - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad s)) = shad s) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (s + n - 1))) = shad (s + n - 1))
        by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      do 6 step. step.
      if_cases K2.
      * step. step. if_cases K3.
        -- apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_src_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
      * try zify_cond K2. rewrite ?EUs1, ?EUs2 in K2.
        try (rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia)).
        eapply evt_cut.
        { eapply (amm_loop_src (Z.to_nat (shad (s + n - 1) - shad s - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. lia.
          - assumption. }
        intros ms' (a5' & a6' & ->).
        step. step. if_cases K3.
        -- apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_src_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
    + apply evt_done. unfold amm_srcdone. do 19 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(* the state after the destination check (0x573c8) *)
Definition amm_dstdone (sp d s n lo : Z) (gp tp s0 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (ra' t0' t1' t2' s1' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra' (Z_to_bv 64 (sp + -2144)) gp tp t0' t1' t2' s0 s1' (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n)
                  a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 0x576a8) fc None m' (seg_rom bsegs)
    /\ munch [(sp - 2224, sp - 2144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -2144).

Lemma amm_dst_rip : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 < n -> d + n < 2^63 -> s + n < 2^63 ->
  acc bsegs m d n -> rng_ok d n -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (amm_dstdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x578cc) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN AC RO M2S MI.
  unfold amm_dstdone.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2144)) = sp + -2144) by (apply unsigned_lit; unfold kHighShadowEnd in *; lia).
  destruct (RO N0) as (RIM & N40).
  do 5 step.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia| unfold kHighShadowEnd in *; lia
             | assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  do 4 step. step. if_true.
  apply evt_done. do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST1].
Qed.

Lemma amm_dst : forall (sp d s n : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z),
  stk bsegs m lo (sp + -2144) -> lo <= sp - 2224 -> kHighShadowEnd + 8 <= lo -> sp < 2^63 ->
  0 <= d -> 0 <= s -> 0 <= n -> d + n < 2^63 -> s + n < 2^63 ->
  chk_ok m d n -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (amm_dstdone sp d s n lo gp tp s0 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (n + -65)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5765c) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros ST LO LOLO SPH D0 S0 N0 DN SN (AC & QW & RO) M2S MI.
  unfold kHighShadowEnd in *.
  pose proof (munch_refl [(sp - 2224, sp - 2144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 d) = d) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  step. rewrite ?EUd. rewrite (lxor_ones64 d) by lia.
  assert (EUnd : bv_unsigned (Z_to_bv 64 (18446744073709551615 - d)) = 18446744073709551615 - d) by (apply unsigned_lit; lia).
  step. if_false.
  step. step.
  destruct (Z_lt_le_dec 64 n) as [BIG|SMALL]; [| destruct (Z.eq_dec n 0) as [Z0|NZ]].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65) by (apply unsigned_lit; lia).
    if_true. step. if_true.
    apply (amm_dst_rip sp d s n); try assumption; unfold kHighShadowEnd; lia.
  - subst n. if_true. step. if_false. step.
    apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - assert (EU65 : bv_unsigned (Z_to_bv 64 (n + -65)) = n - 65 + 2^64)
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; rewrite Z.mod_eq by lia; Z.div_mod_to_equations; lia).
    if_false.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    destruct M2S as (GOT & SHC & HM).
    do 11 step.
    assert (EUe : bv_unsigned (Z_to_bv 64 (d + n + -1)) = d + n + -1) by (apply unsigned_lit; lia).
    rewrite ?EUd, ?EUe.
    assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + d ≫ 3))) 18446744073709551608 = al8 (shad d)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (d + n + -1) ≫ 3))) 18446744073709551608
                 = al8 (shad (d + n - 1))).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (d + n - 1) with (d + n + -1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    step. step. step. step.
    if_cases K.
    + assert (EA1 : SHB + d ≫ 3 = shad d) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
      assert (EA2 : SHB + (d + n + -1) ≫ 3 = shad (d + n - 1)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (d + n - 1) with (d + n + -1) by lia. change (2^3) with 8. lia. }
      rewrite ?EA1, ?EA2.
      pose proof (acc_shadow_bytes m d n AC ltac:(lia) D0) as SB.
      destruct (SB (shad (d + n - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad d)) = shad d) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (d + n - 1))) = shad (d + n - 1))
        by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      do 6 step. step.
      if_cases K2.
      * step. step. if_cases K3.
        -- apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_dst_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
      * try zify_cond K2. rewrite ?EUs1, ?EUs2 in K2.
        try (rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia)).
        eapply evt_cut.
        { eapply (amm_loop_dst (Z.to_nat (shad (d + n - 1) - shad d - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. lia.
          - assumption. }
        intros ms' (a5' & a6' & ->).
        step. step. if_cases K3.
        -- apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- apply (amm_dst_rip sp d s n); try assumption; try (unfold kHighShadowEnd; lia); try lia;
             split; [exact GOT| split; [exact SHC| exact HM]].
    + apply evt_done. unfold amm_dstdone. do 20 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

End WithRIP.
