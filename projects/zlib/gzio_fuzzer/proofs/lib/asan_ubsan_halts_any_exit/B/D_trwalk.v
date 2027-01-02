(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/D_trwalk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 46 of its 112 lines of code are new or changed and 137 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_trwalk () := KReplay.lz_vm "#$4[I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Fcsr05fcsr000!vl,4Init9Datatypes6option00C!tDh3Mem7mem_inv!sxi6ImageA5bsegs!syi5Frame:munch_reflK!v<;4list01!tEo3ivl!svo5!u=$!v7pwmono!v7$!twp!s}$!sxi8StepFast;sf_evt_step!{J25Logic2eq00I!}Y:?!s<2>!}i$!sE+=machine_state!|1k6MState2MS!ympmkRC!#5k?7Z_to_bv!#5n=Z!#5I>1Z01!sD@3C!#4gm3fcvK!#4cB2!t@e6Common8PropExec7seg_romK!#9WC1!w5AD!w5&_obligation_1K!#8z?5Instr5instr08!sRHaluop0!s~B!#9z&4tree02!sSO1!wJD!sH3!},,1C!},Y:fetch_word!#:U;4bool!#=z-!sF82!tPZ8is_ecall!tN=prod!#3_<!x>6!tz>!sr$1!#?-ADecodeC:d!s-$_any!#6Iq8sf_congTK!vSY>!#6+&result!uGC3Sem5alu64!#AwH4sextC!z&78eq_transC56Stdlib6ZArith6BinInt1Z3add!}dA;bv_unsigned!#3[t8alu_addi!wyi4StepD!t}'_!#3o&!u[$!v>67f_equal!v=<7add_0_r!#4LM3!z;z!#6SA6!u]&!tKq7sf_btg!yt=ind_r!y,u6!uC$i!|6E2w0!v6A9bv_!z{k!yx$!zt$evt_done!ztn8rw_cell!#I@e1B6D_defs5IN_CB!#I:A2!#MliCells4cell00K!syt4!#FB9x!#O$3!s@%3and!#Enf1B8RT_iface8entry_st!s|g:D_lib!s~$6e!sZ$!#=$Zstore_ok!xU<3nat!#F=-!sE7!#?xZ<write_to_mem!sjK6BvBase=Z_to_le_bytes!}}A:bv_extract!#Wd?!#QGi3Mem2wa!#8f;6of_nat!t;m3le1I!}^A!#CYB1!#7K76!#7K$!#<Mn!#4W&_!z8'_!v$k!~O%7cell_atI!zp@0!tAo5csiz!#7tn>!v:%!{@$_1'!#;ht9b_addsext!#>1q=sf!xG&goal!#A/M7!sRHmsize!}]k!u'+@sf_install!u3%I!#>xC4core00K!sOJ1!#B8u!#\6l!z2$7zhandl!{,o5z!{~m!|x%:!#3A%!|}r!#4B'bou!#5Dj3Tac5dfact!#8V;2le!#Mq<pow!#6un!#gb%!}S&cbytes!#V`74Tru!zol!tJ$A!#8A3!y%o6!uB%!x}xwrit!z~p8cell_up!#<@n4z!#My4!#\=,length!{:mA!x3%lb_of!|>s!t&&u!t&-4!|-&9micromega;ZifyClasses7rew_iff!sMB5mkrel!#Q=8if!#6I%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#3q14Znat5Nat2Z9is_nonneg!#4>;>pow_po!sND2ltI!#3]<0!s^<:pow!t&&I!uE5:ZM!uP,!s_$!y~$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKin!#eI=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203K!usA!t8F3!uRF3!wI<8B!sJ&C!yr@CZ!sT$Checker_s!#409!sX-=!sX0C!z-<4f!xq5!#W'%or!#W'95Fals!#uuk!#t}$6inside!#7Yl4zin!#<ki9StoreFast=!$#%$!#Ut$n!t{m:zin!#?l%!vso;!#}o$!#>lm!#zj%=!#hQ&plus!xvj!#Jb':sf!#lM$MR!#sq9x!#t393and!#DPkExec3ev!#^Ug!#c?%8TR_LATCH".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Lemma wr_at_app' : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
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

Lemma rw_cells_app' : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app' by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma rw_cells_addr : forall segs m A A' cs, rw_cells segs m A cs -> A = A' -> rw_cells segs m A' cs.
Proof. intros segs m A A' cs H <-. exact H. Qed.

Lemma tr_copy_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  0 < owned < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1
                          (Z_to_bv 64 owned) s1 s0 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_memcpy m))
    (MS (mkR (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 owned)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MALLOC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Ho MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EO : bv_unsigned (Z_to_bv 64 owned) = owned) by (apply unsigned_lit; lia).
  step. if_false. do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma tr_copy_ret_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 (Z_to_bv 64 owned) v a1 a2 a3 a4 a5 a6 a7
                       (Z_to_bv 64 owned) s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)))
    (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MEMCPY) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_D_trwalk ()) [] "##nEp%1p%2p%3p'2g0000S10Q10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18!s<%9O1S1:Q!s%sg002YQ!th$3ES1;!t_$!tW&<O1S1=Q1:O!sE$j!sU%5>S1>Q11Q12Q16O1O1O1pB1000g005`g0072S1?f0!s\$8Eg009\S1@g00:<S1AO1f1!sA$;LQ1@Q!s7%f1O3g00<^Q1?f2!sE$>5!s2$f2!s@$?GS1BQ1?g00@bS1Cg00A<S1Dg00BCS1Eg00CSS1Fg00DcS1GQ19g00EIS1H!w0-;!s%-!s;/!sD/7!uI%!s$'S1I!s3/J!s3+2S1KQ!t7$fSO2S1LfQfPfOfNfMfL!s?&RO2S1MfJfIfHfGfFfEfDfCQ1MfBfAf@Q!tv+gS1NO2S1O!s9+FE!wQ,O2S1Pf=f<f;f:f9f8f7f6OOf5!sT%Q!uZ9!s2%!u4+S1Q!uN-2S1Rg00FcS1Sf4O1g00H3Q1:O1S1Tf3g00HUS1UQ1?O1O7O2S1VQ1FQ1KQ!u_1fK!uT<f?f>!u'9KQ!tC%Q1Tf3Q!t4&g00IoS1W!yn$8O1S1X!uO$;!wh1!s/;!uv/!|P$YO1S1Z!ui-!u|&[!s95\g00JRS1]Q1XQ1\O2O3S1^g00KES1_g00L1S1`Q1WQ1=!tb$YO1Q1]!s4'[O1O2O3!sF-ZO1S1a!sI'a!sD+2!ts-!|s&b!s,%cQ1N!sV$cQ1N!tO%dO4S1e!sv$!uG$fQ!{M$L]S1g!}s$!s+?g00MJ!x>&hg00N7S1iQ1:f6O2Q1hO4Q!s5%EO2S1j!s8/MO2S1k!sr'h!s<&>!s]&S1l!sP+QO2S1m!tJ1!sV'B!t51IO2S1n!sK3:!s{+oO4S1p!sU'Q1KO2S1q!uS7!sb'C!sb+r!s['!u0$s!sO3<!sO+t!t]+OO2S1u!t#9@!sV+v!s8&GO2S1w!sN38!sN+xO4S1yO4O4Q1T!w]=!s_'D!s_+z!s8&LO2S1{!sN3=!sN+|!u/+PO2S1}!s~9A!w91HO2S1~!sK39!s{'20O4S21!w9,LO2S22!u/:s!t$/JO2S23!t$3;!t$+4!sP+NO2S25!t}9?!sV+6!s8&FO2S27!sN37!sN+8O4!s$%S29!#5R5;Q!#7D+S2:O2S2;!#3o6O7g00NYS2<Q!#:g%XO1S2=O1S2>Q1iQ2=Q1^O2S2!tq$CQ2>g00O3S2@Q1?!zZ$Q2?O3dQ2<g00P5S2Ag00PUS2BO2S2C!sZ$Ag00Q5S2DQ1^O1Q2B!sW%Q1>g00R5g00RUS2EQ10O2S2FO1S2G!tK$Fg00SAS2HQ!sD$Q1eQ1fO4O2S2I!t^&Gg00SaS2J!t&&IO3dg00TRS2K!vZ$:g00UjS2LQ1DQ1E!zR=!s+$28Q27!xO%25Q26!x,+RO2S2M!sR'rQ23Q2!wE$NO4S2OQ!}X3!{6'!uI$PQ!zv%}Q21!|&G!#43$S2QQ1kQ!#3l$mQ1pO4S2R!zb'GQ19fTO2S2SO2S2!sw8hQ2!{n0KO2S2UQ1tO4S2VQ1uQ!}b%S2WO4f6Q!y;%5!y;%4!y;,O2i201tpB0120g00W2S2XQ1`Q1Mg00WZS2YQ1c!zA$dO3S2ZO3S2[!sD%XES2\!vy$[!#=g'XcS2]fRQ1!{{$!yv$_Q1MQ!sO1Q2]g00Y@S2`!t%$MO2!#8_$2Q2_g00YjS2aQ1M!tI$dO3g00[ES2b!t#&O6g00\e!yN$!vN&O1Q2^fRg00]BfRO1O6O6O5Q1B!{3$VQ!|Z$!|89Q1WQ!#<t/!#??-!#<h4!s%A;Q!#;2$O1S2c!#<r2!s$,S2d!s95eQ!#=2$2eO2O3S2fg00]c!#<_&N!#<z+!sc$!#<\,!ts%<!sn'g!sJ$cO1S2hQ1]Q2gQ2h!sy%iO2S2jQ1fQ1EQ!#3f7!s%%QO1S2k!ti,lO2S2m!#3n8Q2<Q!#3Y'2fO2S2n!#3Y&Q!#3T$2;O2Q2n!~{$!#3?%Q2DQ2f!#3:-!~x'Q!~s+!tx$!~s%o!~s'Q2J!s^&o!~n%^O!yp$!~c7!}s822!}i2S2pQ1TQ2WO4S2qf6f0!|9=11y!|9$1g00_g!{0$;Q2YQ2!s2%iO3O3Q2mg00`LQ2:Q2l!wD$iQ2<!uG$lO2O5O4g00acS2r!#4r$bAS2sg00cZS2tg00d?S2u!{a&2S2vO2!u1$CQ1:f0Q1OO3i221b!tW$2S2wQ!so$!|h+Q1NQ2v!|[%w!tG$:Q1OO2!sG,!}+&OO2S2x!sR+b!s_+6Q!~b%2tQ!~O%yQ2aQ2t!}E'O6!t\%Q2yQ1OQ1:eO3!|y'C!wN'FQ1KQ2SfR!#Go+Q1!#Gp3Q1LfCfBfA!so$P!#Gr2OOf6Q1R!wW;Q2qf6Q!zW%!sF3!~54!}W+!}c/<O1S2zO1S2{!}G5|!}G'|!|L%}Q1_Q!#GI-2{O1S2~!}P&2~!#GG-!}f+N!s<%dO4S30!}1&!z^&p!#8}+2RQ!#88'!#7g%!#911i!x7,hO4S31Q1wQ1x!#>m&f6!#>j5!}z,O2S32!vf9!}w1}O2S33!}w3mO2Q33!}w4}!}wA!uf$!}w$34!}w0}O1Q34!s^$!#=b%Q!#=]I1x!um$!ux$5!vE$v!#;K'SO2S36!~I-!#;W%37O4!~h32Q!w6$!#<p-38O4S39!#=YA!#?'%S3:!#?-'2MQ2NO4S3;!#=Y/UO2S3<O2S3=!sq:T!#=Y%{Q1|O4S3>Q!#Fu42P!t>&?Q1~Q20!x^+7Q!x?%6!x?%5!|#/!#=f$!}V%f0O5!#3%%2s!~2$!#3c$W!s+$H!{p'!s%>4!|%3!|/&3@O1S3A!#O8%3A!|4$3BO2S3C!#4c1PO3!#4^%3D!#4^53CO2O2Q3D!#4^&P!#4^/x!sG'!#4S$!s3$!#4S-!#@2&3BO3O3S3E!#4^+!s9$!#4^&3EQ1P!#4^>3<f!#4`,Q2S!#UR2Q2SfDfCfB!#4^%!#UT1OOf7!#4^%!w]7S3F!xG&!y}/3;Q!y8+!xq/31!x`/S3G!xc>!#5DB!#@e1!#@M93@!xL/H!x_5I!s95J!#5{%3J!xm%K!#5{21;Q2zO1!#VK-!sn$!#6&6HQ!tD$2O3Q3BO4S3L!#6//!s+5!~b&!|;'!}5&P!#5{%O4Q36Q!~]'38!#Hn$!vg&!wm;S3M!#5h/3KO2S3N!#5h13!zn$N!#5h23K!#5hAL!#5h'O!#5h-!s^$3O!#5hV20Q1~!#3O%}Q3?!#5e'TO!#RG&2Q!#3j&!#5_43:Q3=!#4v/!#L4D!#7#$!#6|'!w&+!#5S,V!}f$!se83=!se&!#Lp,!tY%1Q1nQ1o!#59'8!wk&7!wk%6!#595!~1$f0O5g00dg!w`$FQ!x0%1DQ3MO2O4OBi233sfEpB2123OB!s-'OBi242WM!s6$4i252MU!s2$5i262MI!t2$6i271m!s1$7i282fc!s2$8i291F!s1$9i2:2t6!s2$:i2;2t5!s2$;i2<2t4!s2$<i2=2t!#5[$=i2>3s11!s3$>i2?3s10!s3$?i2@2s9!s2$@i2A2s8!s2$Ai2B2s7!s2$Bi2C2s!t<%Ci2D2s!t<%Di2E2s!t<%Ei2F2s!t<%Fi2G2a!sb%Gi2H2a!sb%Hi2I2a!sb%Ii2J2a!sb%Ji2K2a!sb%Ki2L2a!w2%Li2M2a!u'%Mi2N1v!s1$Ni2O2s!s=%Oi2P2s!uA%Pi2Q2t!sa%Qi2R2t!sJ%Ri2S2t!sJ%Si2T2tp!s2$Ti2U2g!s2%Ui2V5owned!s5$Vi2W2s!sA%Wo").
Qed.

Lemma tr_loop_top : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (v : byte)
    F (fc : fcsr0) (m : word -> option byte),
  rw_cells bsegs m IN_CB [C1 v] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 ms' = entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 s1 s0 a2 a3 a4 a5 a6 a7 s2 s3
                          (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m'
       /\ munch [(IN_CB, IN_CB + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 1)])
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0)
             (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_D_trwalk ()) [] "#$g/p%1p%2p%3p%4p%5p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%r1Q12Q!t>%<O1S1=g002YQ!t{$3ES1>!tr$!tj&?O1S1@Q1;O!sE$jQ1;g005>S1AQ1=O1pB1!up$Bg00f;S1Cg0072S1Df0g00gOS1Eg00h`S1Fg00i@S1Gg00jSS1Hf3O1g009\S1IQ1GO1O3O4g005`S1JQ1Df1O2S1Kg008EQ!se$R5S1LQ10Q10O2S1Mg00SAS1N!s9%Q!t9$XcS1O!s1%EIS1P!u@%2O4Q1IQ1MO1S1QO3S1Rf2!uI$;LS1SQ1Rf2f2O3g00<^Q1Df3!sC$>5S1T!s5$f3!sC$acS1U!uz%bAS1Vg00cZS1Wg00d?S1X!vy$!xS%>!vb&O1S1YO1S1Zg00IoS1[Q1ZQ!tg&g00JRS1\!s9-O2O3S1]O2S1^O2!t:%@bS1_Q1;!vs$DcS1`Q1:!sW,S1aO3i201bpB0120S1bQ!tu$Q!sO&Og00EgS1cQ1^O2O2Q1bg00NYS1d!sL$aO2!sQ/Y@S1e!s4$!s:%cO2S1fO2!sd&g00[ES1gQ!sv'6g00W2S1hg00L1S1iQ!v0$WZS1j!uP$:Q1]O3O3S1kg00YjS1lQ1W!sA$]O3O6Q!uT$Q1kQ1aQ1;e!w2$?GS1mQ1Dg00A<S1ng00kfS1oQ1BQ!z-$l@S1p!sa$nf1g00l[S1qQ!v:,!wN+>!s2:!s;/!}1$r!ww%!w{%s!s,%t!s6'uO1S1v!sH+2S1w!t;%fVO2S1xfTfSfRfQfPfOfNfNfOfKfJfIfHfGfFfEfD!tj4!tX/>!s%-!sD5!s%+Y!tq,!s$9S1y!s1,zO2S1{fCQ1f!tK%g00FE!so$!z[%2S1|fBfAf@f?f>f=f<f;f9g00FcS1}f8!za$n1S1~f0OSO3Q1pQ!|>%7f0!s5&!|0$!s5,!}r$0O2Q1C!s0$Q1EQ1FQ1GQ1H!tS$<!{Q-1S20Q!~^+S21O4O2S22O!s$$i212m'!{;$1O2i223ms!s5%2g00CSS23fS!wK&TO2S24!wG-MfL!wG3fCfBQ1{fA!v-$|!uk0:f9OOf7!wj7!w^/t!v{+25!w;+2S26Q1}f6!vM$H3S27Q1;O1S28f5g00HUS29Q1DO1Q1[Q12Q18O1S2!t5%!zS8!y,/!s8+9O1S2;!x[02<!s5/!s9%=Q1\Q2:Q2=O2O3S2>g00KES2?Q1i!tN$@!uU'?O1S2@O1S2AQ1\!s?&!sy$2O3!sQ'c!sA,18!sA']O4S2B!s:$5O1S2Cg00BCS2Dg00L]S2EQ1;Q!s+@g00MJ!vD&Fg00N7S2GQ1;f9O2Q2FO4Q!s5%FO2S2H!s8/NO2S2I!sr'F!s<%Q1|!s^&S2J!sQ+RO2S2K!tK1!sW&fB!sV+L!s8&JO2S2M!sN3=!sN+NO4!t$+SO2S2O!uS7!s^'D!s^+P!s8&LO2S2Q!sN3?!sN+RO4S2S!s=&PO2S2T!t%9A!sY+U!s8&HO2S2V!sN3;!sN+WO4!u3%8!w\=!s\'E!s\+X!s8&MO2S2Y!sN3@!sN+ZO4S2[!s=&QO2S2\!t%8Q1{!sZ+]!sU&IO2S2^!t&3<!sN+_!w;,Q24O2!u0?C!s\+`!t?'aO2S2a!sO3>!sO+b!x@+OO2S2c!u-:f!sW+d!sU&GO2S2e!t#3:!sN+f!w8%O4!#3Z5>Q!#3C0g!#3C%Q28f5Q!#31%O7Q1dQ1AQ11Q2:O1S2hO1S2iQ2GQ2hQ2>O2S2jO2Q1_Q2ig00O3S2kQ1DQ26O2Q2jO3dQ1dg00P5S2lg00PUS2mO2S2n!sZ$lg00Q5S2oQ2>O1Q2m!sW%!tA$Lg00RUS2p!#BJ$2qO1S2r!tI$qQ1NQ!s?$Q2BQ2C!#7X$s!tW&rg00SaS2t!s{&sO3dg00TRS2u!vh$;g00UjS2vQ1nQ2D!zM=!s+%fQ2e!~[&cQ!~8%!}++!xS&fKO2S2wQ2b!}V-TO2S2x!sP'[Q!zP,LQ2^Q!ym%O4S2y!{zC!#4&&IQ2UO4S2zQ!#3X+]Q2MQ!~v%S2{!yC'`Q1:fUO2O2S2|!sv1!~i'!vs$}Q2RO4Q!~D,dQ2VQ2WO4S2~!yS&8Q!y4%7!y4%6!y4,O2i231tpB0123!#Ar$f0O5!#D$&VQ1{Q1XQ1ZQ!#EI$2CQ!#E?$2CO2O3S30O2S31O2!sU$_!xe$BO1S32Q2lQ32g00oGS33Q1Df6f0g010GS34g010fS35O1!w2&Bg011ES36!sL&2IQ34Q35O1Q1eQ1<g013FQ1:g013oQ1<Q1aO4!v;$37O3O2Q27!tG&8n010!s#$20100!t+%Q36f6g014MQ1O!#C^0!#@w+39g015ZS3:!tG$O2S3;O1S3<g016:Q1aO1S3=O3S3>O2S3?O3!#GP%3@!#GP1Q1zQ31O2O2Q!sB$g017HS3!#L\$S3BQ3=Q3BQ1_Q!vF'Q!vA&!si&39O2S3C!uz'!vC'!u=$Q3Cf0!uj$!ub43?O3i241l!tg$4Q1U!}W$17hS3DQ2l!t@/f0!sz1Q!uQ%E!s~;!ub%!~9$!sZ$5!sZ,F!}m%!s>+<!s>&GQ3FO3g018H!sC$>Q1!uk+GQ1Bf0O2!tS,7!s_'O2O3i251o!tA$5Q1d!v?$?O2Q3Ef0O6i261HpB2126!vV&!t[%!vK'g018d!s=&9!#De'f8O1!#DT,3HQ35!s='!z&'3Cf4!#4l&GO1!tk$!sb'O2S3I!u`&!sE%g01:DQ!so$O2Q3IO3eQ1dg01;XS3J!t^+2S3K!um$!s9+g01<7S3L!t$'1!s`%Q1;Q3<!t1&;!uI$<O3eO<O6Q37g01=I!zD$O6!z$-!#Mz${O2!z0'1g!z=+6g00_gS3M!sJ%Q!#M`'30O3O3S3Ng01>c!sA$Z!s;%6!wg%g01@?!va&N!v=,7O5S3O!wz'GO2S3P!u2$!xC$3OQ3PQ32eO3Q1mQ1DQ1nQ!#N&&Q!#M}+Q1qQ!#Lf'WO2fU!#Le/OfP!#HD2Q1{fD!#H>%C!#K11:Q1}f9O1Q!#J}48!#J}0!s5%!#J6&!#J0&!#J%$!#6<&!#7p-{Q!#6x5a!#6n+!#6]%S3Q!#6`;Q1[Q!#Hq53!s2=3!s>4>Q2@O1S3R!#4X+S!#H}0!s$5S3T!#I7%3T!#7O$Ug01A\g01BH!#I6/2@O1O1!#Hm+!t&$!#I0+!#IK'2A!s<$30O4S3VQ2CQ2DQ!up$!#QG8uO1S3W!t`+2S3X!v?,Q3>!#9z+S3YQ1dQ!#?{'3UO2S3Z!#?{&Q!#?v%gO2Q3ZO3dQ!#?a&Q2oQ3U!#?\-!#?D4!ty$O4O2S3[!#?D&Q2t!s^%3[O3dg01C4!t0$!t_%f6!{Y1!#4f%2vQ1Lg01DTS3\Q1BO2Q1NQ!s1$g01E=!#>=<!s+%WQ2V!#>C%T!#?j%xQ2S!#?R'!uk$]!sT'!#>^-`!#>^+!#HKD!#@v,L!#@v/]Q!#@l1Q1x!#G/2X!{E$ZO4!#@x,d!#@x-O4f9Q!#3U$2g!xg&2CO2S3^O3Q!#UB$Q28O5f0O4O2i271x!|n$7!v^$nQ3YO2S3_f0g01EfQ3_O1O;g01G=S3`Q3!#6u%!#7Y'9!#7Y-O2!sG,dQ10!#]R,3ag01HP!sF+39f0Q3:g01Iaf0!{G%!sS&5S3bg01K8!~p$Q39f1f7O5g01LRQ1pg01MbS3cQ1c!#<t%dQ3cQ1OQ39Q3:!#7{'1S3eO2S3fg01N>!{d'!#cw$3g!s6$9O1S3hO2S3iO2S3jO2S3kO1f0Q3keQ3kg01N[Q1Df:Q3<Q20f8g01P;S3lg01PW!s@&9f3!#:G%=O1Q3LQ20O1f9!#:D7=O!#8Q%dQ3JQ!#9V$=!}5%O:O7!#YM$Q36!t@$g01R4!st$S3mO3O2g01SGQ1Df;Q39f4!tD&>O1Q20f:!t?8>!t?&3KQ3lO;!#ZL$Q36f;Q3<Q3mO3Q39g01TaS3n!sy%20O3O4Q!x\-3nf5!s@+!xR,3aQ3bQ!v'$V6Q39!x0'Q1cO3S3oeQ3o!xw&!xX$WFQ1=Q3mO2S3pO1S3q!#<8%0Q3q!xm+3g01Wf!x;$eQ1c!s>'f6Q1dQ2lQ3DO2S3rO6Q!xr&;O2S3seQ3sg01YB!s`57Q!sU+OQ3;!zT/tQ!xi%ueQ3ug01Z^S3vQ3u!sS&!yk%1cO2S3w!s^,!s[&xg01[ES3y!#hh%3cQ10f0!|]&!s4$Q10g01[jQ3cf1f0O2O1i281y!sJ$8!sP%S3zQ3t!t=-!sj,1cO1S3{O2S3|!tM,g01\HS3}!#j/&!s%/O!se0!s19O!sS'd!tm%\n!tx+]QQ1O!tx&!~}$91m!s]$9i2:1n!s1$:S3~Q3;Q3|Q!tR_3~!wp$9!y8'9O2S40Q!#IR%Q3{g01^5S41Q3J!t',3:Q3:!s{:3J!z++f0O!#>w&7S42!|8$c!#4C&cO2S43O<OBS44!zs,!s-&3aOBQ3iQ3i!st'i!ze,iQ3iO3eS45O<f0O4Q3xQ3vQ3s!zK'wO2S46Q!y&=3z!tX$cQ43!vc&44O<f2O4Q46!sr$kQ1pQ!#5'-!zn,47!t\$O2S48g01^Z!sN$j!sT1!v:-!s_&1S4!v|$:!sd$g01_C!sY$dQ1dp-0Q3d!uX$!s1%Q3dO3eO3!u:A3fQ4:!xni40Q3eQ49Q!xYN42!#Q4+!w~,<!x$+45O<O6f:O4Q!vH$_iQ3pO1!wl'q!u|$`NQ3gQ3h!s3$a6S4;!sC$gO2!sN'hO2Q!s<&iO2!#u\$!s+%!sH'gO2S4<g01aRS4=g01an!s{%f1O3pB0000i2;2Ha!u/$;Q4<Q4=!sc'!sz/12;p-0Q1Ig01bRS4>O1Q3AQ4>O1g01c>Q10!s0%\!s0'd:g01d^S4?!s8'eIS4@g01ehS4AQ4Ag01fHS4Bg01fhQ!sN&Q4@Q!sD$Q!s?$gLS4C!sB:h0S4D!~w%h[S4EQ!}^+Fg01i>S4GQ4FO4g01ieS4HO7Q!sr9Q!sm'j!sj$4FQ!ss%!{@+O3S4IQ4GQ4IO4Q4HO7O7g01j!u+8f2O6!sE$kL!sE,B!x4$knf0f2Q3r!#EV$g01l`f0f2O2Q3D!#Dy$m!#yR$cf1O3O4i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__p1!x<$?p-0g01m!}g%c!{5%!yS%47Q47O2O2f0!xR$12?f0g01nEO1i2@7__arith!s{$@i2A7__sat12!s7$Ai2B!s7&3!s7$Bi2C4cstr!s4$Ci2D3HB0!s3$Di2E6Ha_st!s6%Ei2F6Hl!s6+Fg01nbQ1FQ1MQ!#|2'39Q47O4Q1QO3S4J!#3k-3eg0205Q!s<2S4KeQ4Kg021DQ4JfCfCQ3;Q3m!#<T'3f2f1f@g022b!sd1!#<z-0Q3rO7O;Q1S!sm$Q36fC!#?q&O3g0247Q1DfDfD!s<%f@O6!#P+%DQ36!s='O3O3Q36fE!#@U'1B!#R1L!}l$Lfefdfcfbfaf`f_f_f`f\f[fZfYfXfWfVfUQ1{fT!#R4%S!#s{1JQ1}fI!#R4'S4M!#R7-H!#R70H!#R7,S4N!#R:2S4O!#KdB!#J^'M!#J^%GQ1;fWO2S4P!s8/_O2S4QQ2JO4S4R!s;&cO2S4S!sq4O!#i;$4T!sM&[O2S4U!sG-I!sG&V!#eI,dO2S4W!tk93]!sW&!#mi&]O2S4!#mi-T!sG&Z!sv+aO2S4[!tj4K!sO&\!sM&YO2S4]!sG-Q!sG&^O4O4S4_O4S4`!#o`GV!#l+&4a!s8&^O2S4b!sN-\!sG&cO4S4!#lz&bO2S4!#lz'!#o@&ZO2S4f!sb-Y!sb&g!tg%h!#O3&!z8$e!xp%i!tn:x!sb&jQ!#o4/c!s=&k!vT+`O2S4l!sI'!tp'XO2S4m!s_-w!s_&nO4S4o!#P/%HQ!#U@$G!#XY$0!#XYA!#zL@!s5%5O1S4p!#X234q!s95r!#XE%4r!#8E$sQ!#zQ-!#zA-!sd$!#zA,PQ4pO1S4t!sI&4t!sD+Z!#z_&ZQ1c!s~%uO4S4v!#XU%!v0%!y6/4hQ!wL24jQ4YQ!w&$4lQ!vL%S4wO4S4xfH!#r<5!#Y3/4y!vq7!#r<$!#Y/'4sO2S4z!#Y/13XO2Q4z!#Y/24s!#Y/@!uS$O4O2S4{!#Y/-!s^$4{!su$!#qC%Q!#q>I4nQ4m!#3T$4l!#3J%|Q!~L+4j!y~&\O2S4}!vJ$!zP+eO2S4~!sP'dQ!|8+4TQ4fQ!{u&50!#XpC!#4~&4QQ4\O4S51Q!#4j+]Q4UQ!#4>$S52!|i0fO2S53O2S54!uK1XQ2}Q4ZO4Q!#3n+dQ4]Q4^O4S55!{}&IQ!x2%H!x2%1!#q:-pB!#q5$hQ1if]!#e}+4uO3S56O3S57f]g00XES58Q1;Q57!#g%1f]O2!z[%2f]Q1lf]Q1Z!sg$g025OS59f]O1O6O5!#:f%4OQ!z7$!yp9!}cC>!#b{,!$+{'S5:!}G45;!}G&5;!|G$5<Q!$+r2>Q1?O!#bb/!sn$!}Q016O1S5=!sI&5=!sD$!};$5>!};0!wa0R!xI,4TQ4b!xI&Q4WQ4_!y@%4wO4!}563Q!$6d+S5?O2S5@!}8F5<O2S5A!}824yO2Q5A!}835<!}8A!uP$!}8$5B!}8/!s^$5B!}8K!|q3!|g+4~Q!|>152Q!{C54b!{C+!{2%S5C!{5$!v/%!{5D^Q!{#%Df^Q!zz&D!zz3^!zz,^Q1lf^!zz'Q59f^!zu'!$>e$w!#p-+MQ1:Q5@Q3^O3S5EQ1w!$=N$!#C0LhO2ff!#C//`faf]!#C/0Q1{fU!#C,%!$<M0MfKQ1}fJ!#n;7I!#C&0I!#n;=S5F!x#E4Q!x#&S5G!x&/!wU@!}~4!}o-1!$=~4!s%D!$@'%S5H!~H3!s$,S5I!s95J!~e'J!~e%Kg00]c!~?-4!~_0I!~_-2Q3RO1S5L!s@$HO1S5MQ1\Q5LQ5M!st%NO2S5O!~g65G!#7k&wO2S5P!vT0S5QfI!#n}9!vC2s!u_9RO2S5S!{n9S5T!~z1KO2S5U!~z25@O2Q5U!~z4K!~zBO!~z+V!~z0KO1Q5VO3dg026j!~v9!v3+5EO2!y^3!|d+1jQ5L!s2$NO3O3S5W!~N;!t4,!vo$!sOD5TO2!#>{T^Q4!#Iv$Q4[!#pO$!#>N+XQ4lQ4Z!|+%XQ2}!u`'!#=s,4j!#=s-Y!#>gD!#@9+4T!#9'$!sB&]Q!#@+1Q4L!#pY14a!}f$cO4!#@8+2d!#@8+O4S5ZO4fJ!vL&I!vL%2!#6E55EQ1wf0O5g00^OQ!vP;5XQ5PQ!uN'5ZO4S5[fJf0!t,@8Q5WQ5Sg00`LQ5?Q5R!|e$N!#b{%5RO2O5O4!tK$dg!zo$FQ5Tg028D!#6Y1!xn$[fJQ!{w%!tA5Q4MO3Q!#QU+f1g028^S5\!sg&5T!#7C%53!#SA/^f^f_!#SA0fTQ1{fS!#7<%!$H>2I!z?'1~f1OSO3S5]!#7?+Gf1!#7?-!s5$S5^!s8$K!$JO%1Q1EQ!$J#$O2O2S5_!v0$!w<%3!trfOO!#4%+~O2!|@<5]eQ5\!#Wv%!u0+!t|439!t|$S5`O2S5aO2f3Q5\Q5^Q5af2!sh$KQ5`f<f;!z=%Q5_e!s0%OBi2G3sfEpB212GOBOBi2H2m!#[$$Hi2I2WM!s2$Ii2J2MU!s2$Ji2K3zhI!s3$Ki2L5Hl_s!#]^$Li2M5Ha!s5'Mi2N5Hn!s5'Ni2O3zhT!s3$Oi2P4zhS!t;%Pi2Q4zhL!s4%Qi2R2C!$1_$Ri2S2M!t<%Si2T2HB!s2$Ti2U3zh!s3%Ui2V3zhS!s3$Vi2W3zhL!s3$WO!sH%G!s-'!s+$!su%Jg0299!#>oISO2!z&2KfL!$OB0fA!sR%g02:HO2S5bf@!xr&!$OO/f8f6Q1}f5!#>|74!#>|04!$-9?DQ23fP!tq&QO2!$Q1>!$/b$Q5bf>!td&!t`/7f6OOf4Q!$PY$3!#3=43e!tC$Si2X4INCB!s4$X!s+$9i2Y2fc!s2$Yi2Z1F!s1$Zi2[1v!s1$[i2\2t6!s2$\i2]2t5!s2$]i2^2t4!s2$^i2_2t!$8}$_i2`3s1!#d>$`i2a3s1!#kj$ai2b2s9!s2$bi2c2s!#uE$ci2d2s!s|%di2e2s!sp%ei2f2s!vO%fi2g2a7!s2$gi2h2a!t`%hi2i2a!sb%ii2j2a!t`%ji2k2a!sn%ki2l2a!sn%li2m2a!tk%mi2n2a!tj%ni2o2s!s>%oi2p2s!s>%pi2q2t!sb%qi2r2t!sJ%ri2s2t!sJ%si2t2tp!s2$ti2u2g!s2%ui2v2r!#lU$vi2w2s!s>%wo").
Qed.



Lemma tr_free_ret_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (x0 x1 x2 x3 x4 x5 x6 x7 : word) F (fc : fcsr0) (m : word -> option byte) (lo : Z),
  stk bsegs m lo (sp - 80) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  tr_frame m sp (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 RET_TR) (Z_to_bv 64 sp) gp tp t0 t1 t2 x0 x1 (Z_to_bv 64 0)
                                      a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 RET_TR) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo sp)
    (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_FREE) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LO U16 UT (junk & FR) MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp - 80)) = sp - 80) by (apply unsigned_lit; lia).
  do 3 step.
  do 11 step.
  release_frame FR ST sp.
  apply evt_done. split; [| exact ST].
  replace (sp - 80 + 80) with sp by lia. reflexivity.
Qed.
