(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 2 of its 67 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import FX_lib F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fwritex () := KReplay.lz_vm "##OLI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z2le!tR>Z02!s`<6moduloC!u[@;bv_unsignedC!t6+4Init5Logic8eq_ind_rI!tT?0!t4A8bv_swrap!t{<3pow!sC=sub!sC=add!tLAD!uZ-_in_rangeI!uc73and!xb@Z01!wp>t!tVA:bv_!wZ$us!sk<7di!sK$!wR83not!u-82eq00!v@=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+4!sL&9micr!sP$;ZifyClasses7rew_iff!th<4of_N!skB9and_morph!sOB6eq_iffK!wH;1!sfB5mkrel!|t9iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!~V>N!z3>>pow!yQ$nonneg!zu84True!sj>:pow!sf&!w;29Datatypes4list02I!uA5:ZM!uL,!t#$Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4,?!t_L2!vP<3nat!sEC1!t5K5!sOK7!#;MF1!waN!vgD2!sGC3!t<N2!sRN1!zkB1I!sFA!z_76VarMap1t!u+8!sD,!{o7!sD,!t$75Tauto8GFormula08I!x@C7!sQ'0C!su;5eKind!u^=uni!t\?4kind!x|8!t|34K!t|L1!x~>5PExpr!{]F3Op205K!uOA!xo=6option!ye8!uQ35!sJF3!uJE!t9G7!unI!v`F!t_F5!t;I!spF4!z><8B!uQ&!sH6!}m-CZ!sT$Checker_sou!zs?bool!#DL-!sF81!t@A=!t@0!sR6!}c&4f!|N5!#;{$5False00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA1A6FX_lib:swrap32_eq!#F@@7Z_to_bv!tJ_4GzFP3Lib6MStateA!#Hi'lit_wrap!t+h3Mem4sx32".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Definition fwritex_entry := 0xbb600%Z.

Definition FILE_cells (fl0 : byte) (j1 : list byte) (WEND WPOS : Z) (j2 : list byte) (lbfw : word) : list cell :=
  [CB 1 [fl0]; CB 31 j1; C8 (Z_to_bv 64 WEND); C8 (Z_to_bv 64 WPOS); CB 96 j2; C4 lbfw].

Definition wfile (m : word -> option byte) (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word)
    (B : Z) (content junk : list byte) : Prop :=
  rw_cells asegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk))
                                          (B + Z.of_nat (length content)) j2 lbfw)
  /\ rw_cells asegs m B [CB (length content) content; CB (length junk) junk]
  /\ Z.land (bv_unsigned fl0) 32 = 0%Z
  /\ (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z
  /\ (0 < B)%Z /\ (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z
  /\ (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z.

Definition fwritex_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' (bv_unsigned sp - 64) (bv_unsigned sp)
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at asegs m' S bs.

Lemma wr_at_app : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma sx32_neg : forall w : word, (2147483648 <= bv_unsigned w mod 4294967296)%Z ->
  (9223372036854775808 <= bv_unsigned (sx32 w))%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fwritex ()) [] "##rCp%1p%2p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1!s/%4O1S15O1S16O1g002;S17g002WS18Q!sl4!s%^5!tA%!s$OS19O1S1:g0035S1;g003US1<Q16f0O2Q!tp&!sK$=O1S1>O2O2g004?S1?g004]S1@Q!s_$5;Q10Q14O1Q!sg%1O2S1AO2S1Bg005bS1C!sw'!vC&D!s6$!v;$EO2S1FO2Q1@Q17Q!v9r!s%5=O1!s$_S1GO1S1Hf0O2i201zpB0120Q1?Q1@g006?S1I!v6%6\S1JQ1AQ1:O2Q1>O2!s0&!u_%HQ1;f0Q1FO2O2!sl%g0079!v`&g007lS1KQ!yK$8GS1LQ1A!s>$8eS1MQ1Ag009AQ16O1!wc&9jS1NQ!tN$Q1J!wT&2!tF+!tP,!w'%G!uG%O!sb$:KS1Pg00:dS1Q!tr$OQ1LO3S1RO1Q!s9&!t$13!t$4S1SQ1Jg00;>S1TQ1Og00;[S1UQ1SQ1OO!tZ$;!s3,O3pB1!|p%<8S1V!s@'Q1MQ1L!s1$S1WQ!u|$!s7$;!tR34!tR6X!s_&Y!so&Y!t<&!t:,_S1ZQ!sN&!sI$!ub$2!t7$!s4%!t745!t76[!t7&\O2!to$\!sl$!t7-=FS1]Q!sN&Q1R!vf'U!t+36!t+6^!s\&L!vD-=lS1_Q!sA+!sw+!t}47!sw6`!s\&`!sw'!tW$!s<'!sl78!sl4!sS,N!sM,9!sM1P!td'>!yX&aO1S1b!s<'!s\':!tg+c!s;$T!sW$UQ1c!sn$O!yA%!s3'!u&,V!s;'!y<'>O2S1d!y<1!t3';!t3+e!sO&f!s_&f!t#&!s}'ZQ!sI&!sD$!u1$2S1g!y&'>!s}0<!s}+h!s}&iO!xr%i!xr0Q1]Q!sI&Q1a!xm-!so'=!so+j!sL&!x]+Q1_Q!s<+a!xX-!sb'!xH,k!sL&k!xH0!s<'!s\1?O!ws0!x8%!s@$@!s;+!wr+!s>$AO2S1l!wj1l!wj/l!wj7!s;%Q!w_3!sx$BO2S1m!vX&nO!w9%n!wW5!sI%Q!wL3!sj$CO2S1o!sj&pO!wD%p!wD5o!wD6!sg$DO2S1q!w<8q!w<6!sZ$EO2S1r!sD&r!w40r!w40!sT$F!w+,g00>R!v$-!sF$GO2S1sO2S1t!uT$sQ1CQ1Dg00?9S1uQ16O1S1vO2S1wO2S1xO!#4Q$!sT+FO2O2S1yg00?W!s>$xQ!sr1Q1@f0i211xpB0121Q1EO1S1zO2S1{O2g00@@!sY$tg00@fS1|p-0Q1tO2Q1Q!s1%Q1tO3eO3g00A@!uV$@!t0$@f0!sz'M!s=%g00AeQ1Mf1f0O2O1i221y!sJ$2!sP's!s%$|!sV$sO2Q1wQ1{g00BC!t$'!s%/C!t40!s19!s_+|!tP%Bi!t[+CLQ1C!t[&4O2i231m!s]$3i241n!s1$4!vC$D!tb'DO2Q1vQ1zg00D0g00DUS1}!ta-u!s%$!tY9}!sl'uf0O1O!uk+6Q1E!sA'EO2O<OBO<O6fEO4Q!x'$E3!tQ$EO!#5&'D!{7&L!s<0F!{@'!z6'7!sS'S1~g00E[S20g00F7!sv%f1O3pB0000i252Ha!t_$5Q1~Q2!sc+!sz/125p-0!xe$!wS5@g00F[g00G;S21g00GgS22g00HSS23!sF%I<S24!s1&eS25!s1%JFS26!#D'$2g00JdS27!s@%KMS28Q!s%4g00KlS29!#BR%2:O1S2;O1S2<O1S2=O1S2>O2S2?O3Q!tJ$Q!sx$Q2<O2S2@!s:1;O2S2A!s4'8Q!s~$2S2BO3O3O3Q22!sB'9O2S2C!s7$!sg/8Q2>O1S2DO!s?+4!s+$5!s+$6!#E+$!sl+=O2!te'g00LKS2E!s1%M4S2F!vj$8g00M]S2GQ!s%}!#H;%2HO1!s$[S2I!uO%@O3!uj3!sA'A!vd%!vf&Cg00NBg00Nn!sN$!tU%g00OO!sd,!{D%2!s4'8!y1&O4O3g00P0S2J!w-'E!s+$!vS&!#IaQ!s%U!uJ$!s$c2Q2C!zU,B!u@7>!yC,:!yC,!z,-!s%/D!s~%S2KO1S2L!z$/LO2!wD'g00P\S2MO2Q!v\9O!tg2!sh%K!{9,?!xU$!x8%M!t#$2!s$%g00QHQ21O1!t5$Qh!s2$g00RHS2N!sb$N!{G%RfS2OQ1@f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7!xh$4g00SDQ1@!t$$SbS2Pg00TFS2Q!s;'U1S2Rg00UPS2SQ2Sg00V0S2TQ2PQ!sL&Q2RQ!sB$Q2Tg00VPS2U!sB:W4S2V!u,%W_S2W!vC$LO2S2Xg00XBS2YQ!s<&>O2S2Z!tq$XiS2[O7S2\g00YIS2]Q2S!tl$YkS2^!t::ZOS2_!sB7f9O6Q!tq9Q!tl'[3S2`!tV$!#SG%2S2aQ2YQ2ZO4Q2[O7O7O8Q!tX&!v':!vB=[VS2b!sY9!tf>Q2Zg00\:S2cQ2X!tV'6S2d!tW,!se@!uH$2G!uK+!uM$eQ2cg00\aS2f!us%]DS2g!t>%!sZ'H!|@%aO3!tE'!usZQ2\!s_,^!uyVXg00]gS2h!uE-!wg&i!tj&!shBi!x6jQ!w>Lf!s+$e!{A':O2S2jO3Q2c!sB'!w5111!#9B+!w?%i!w?f!vuAQ!}1,OO2S2k!vk+!wt`Q!wo+12O2S2l!s}+!}R9:O6!uZ_!|cWkQ!|^1!xCHg00^N!ye'!x:7k!um'3!x0%l!x0O!t~@j!vr$a!wf4!s[@!xH%HO2!sc$!wL'O8!s$/g00_1!sk,TO2g00_Sf0f2Q1|g00`ES2mg00`eS2nO2Q1QQ!s6$aEf0f2O2Q2nO3dg00b1!t=$Lf1O3O4i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#IN$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__p!t0%@i2A4__p!t0%A!#HZ=!#S^$f8Q1Mf2!#S?1ag00bPS2o!s7%S2p!#Q}$f6!#Tr'f8O2f3!#T`-!#TU+f5O2S2qQ1Mf5!t$1!so'Q1Jf8!#VC%!sw'9O2f6!sw/WQ1KQ2qf=!tg,RQ!tb'!#b/'!sn2O!sn57Q1:!#]e$7Q1Hf7!#Lq0!s+D129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1MfB!#^%%!v1$4O2f5f<!#Tf%KO2fCf;f4fBf9f:f@fAfGfHfJO@i2B7__arith!yX$Bi2C7__sat15!s7$Ci2D!s7&6!s7$Di2E2R0!s2$Ei2F2r1!s2$Fi2G2q!s2%Gi2H3H14!s3$Hi2I3H13!s3$Ii2J3H12!s3$Ji2K3H1!sZ%Ki2L3H1!t#%Li2M2r!s2%Mi2N2q!s2%Ni2O2H9!s2$Oi2P2H8!s2$Pi2Q2H7!s2$Qi2R2H!t{%Ri2S2H!u@%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tx%Vi2W2H!tw%Wi2X2H!tv%Xi2Y2H!tu%Yi2Z2H!t\%Zi2[1R!s1$[Q1Bg00bmQ1AO1O6!w@%g00dCQ16Q1B!#Eo%diQ1B!sG%!#jr$!sM&fGf!#:O$2ei2\1H!|_$\i2]1w!s1$]o").
Qed.

