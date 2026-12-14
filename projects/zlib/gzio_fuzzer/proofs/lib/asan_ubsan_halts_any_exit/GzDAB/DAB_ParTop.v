(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_slow_kit Zl_dparams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A Z_slowA_defs Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zl_defl_ifaceA Zl_dparamsA_kit Zl_dparamsA_kit2 Zl_dparamsA_epi Zl_dparamsA_tbl Zl_dparamsA_lv2 Zl_dparamsA_front Zl_dparamsA_flush.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Stmt4 DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateParams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAB_ParTop () := KReplay.lz_vm "#$d5I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00!vLfB6ZA_env5denvA00C!syeA7ZG_drep4DREP!swfB7Z_dimgA3haI!sve3Lib6ImageA5bsegs!w,25Logic3and!v,q3dzsC!{Fs7ds_strm!twpDST!uoqin!ynpdout!{bfP:Z_slow_kit3Box!}#45Peano2le00C!}c<lengthI!#3;<Z!y]h!xe1:cs_out_rev!{wi5Frame5munchK!#3}@2!#4E<prod!#6?-!sF81!t-B1!uHpwmono!sxi3Mem7mem_in!w<p3stkC56Stdlib6ZArith6BinInt1Z3add!#:0=Z03!#9cF!vrj4Step8rw_cell!#4{fB?Zl_dparamsA_kit4FRMP!#7772ex!|Wh!tA45SINVP!w&@!v]f1B8RT_iface3ART!x^<2le!xz=sub!tXp6rt_sp0!szp9STACK_WIN!vq@2!tCp:U!tD%TO!yS;q00!vv<6modulo!t`p7rt_ceilC4!tC&5Lists4List2I!#;Vo7dchunks!u6tlive!s{g6Z!|w%shome!z'qrt_frame!usgP6Z!#?F%l_S!unn3zs!#<B<3nat!#JO-!sE71!#?d13Nat3addI!s\@!~5h:Zlib!w2&ZA_FRAMES!}qq!sz%_MAX!w:hL_libA5LIB_A!|to<dlayA_ranges!#7e=t!zHn5dl_A!t;=3pow!t<s!swtp!swsh!swsb!y=o6di_top!syo:dlay_below!xy=mul!#4am:shad!{R%!#:_'9micromega;ZifyClasses7rew_iff!#<K<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_l!t\C6mkapp2!sn+5!sm$8PeanoNa!#67'!t6>7inj_!#HB/!#?,11!sc>9is_nonneg!tv69SatDivModCZ_mod!sP&!sW'!v^;>pow_po!t#'!#@m74True!#@o=:pow!sf9!#9&+:comparison!sp>7!sL%eI!uV5:ZM!wY,!s\$!zB$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#<?<4uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#@5<!v>%!uvG3!t5E3!u#I!spF7!u#<!#e:&2!y$<8B!u%&!sH6!{Q-CZ!sT$Checker_sou!y]?bool!#Xo>!sF$1!t@A=!t@0!sR6!|M&4find!#9~f6Shadow3SHB!sun4shad!#Cxhayout@K_HIGH_SHADOW_hi!#<qn5io_!#\5f1Z6ZIface7z!#an$!#@ZqNO!vpg>Zl_defl!#Ho$A@ZA_DPARAMS_STACK!#?Om<ART_of_munch!s~owclient_cons!#=b8or01I!s@;!#Xbp=!t[&static!t%p7in!#TVk!#S]+in_ffra!#T\q@!s}+_s!~b$K!#5??!#?+/2!#8cC5Psatz06!sOK2!tLN!#:x6!#@4+3!sD@1!{=n;!{='nil!#56n=zs_call!#fW$!#Fz9x!#l%3!#v%,!u\h!#Vl,7za_s!z?s:rt_pres_f!#N_fB<Z!#5},6slow_W!t~p6rt_vsh!~:qrt_credit!#AvD4K!zyj!$#H+1!#Jy<div_modC!yz8not!#R[<div!sC<=mod_pos_bound!sMAneg!sM25!v5$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3mM3!#4jJ4!x&>3Pol!#HYG7!#H6H!#K%E5!#<675False!#<9h!#5V%9zsh!#>j%!tc5!#U_-;!#W=%_rev!sQB9and_morp!szC8or!sN'!ud68!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#Y#Dapp!xTF6!sJF!#|ao=disjoint_fromC!#3Hl>LIB_A!#D\o!#A$/!#fY%!#:ffD_lib!#7i$LIB_FP!u}n<!sx%!#`+%!u{o8SEGTOP!#jVf!x},7outsid!txq7a!#A>$C!$<}?;bv_unsignedK!#^6F2K!#_D<!|2j9LiaTuning9zify_done!#CPn9DST_agre!s|p?ag_blocks!}2k!$+}'>!$+}&!#<h%!z9iCells:!s~%size!$6~;3appI!tBn4cell00K!syt1!{RA7Z_to_b!$3_e!#VO0!$Age!$9r5next_in!vDu2!t}t;cs_avail!t~x5!t~xtotal_!$Alg!t'1<!v'+out!t+x!u1%!t+i!$/H+msg_ptr!u$t6cs_msg!tzo:di_zcalloc!#8fo!s}$f!#8fh!w}5data_typ!t+u8cs_adle!x'gA8ZG_dview!#9l+!#;r$!#IH7eq_ind_!tHq8!t?$_iv!tB86!tB%!ubq!t@'!#G^k!zk-out!#?Uk!$Mg-5unbox!u~qbytes_a!u#n!#;p%3zb8!$%7<eq_dec!#S%16Specif7sum!#rs$!t]e!$K&&2wa!xRo;d!sY$ll_ofI!s~n8!s~'!$Xup6io_l!$5-papar!#:-o8sh_!s{k!tt':zb8_!#s[$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** Model facts over [DAB_ParStmt]'s definitions (the projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzDAA/DAA_ParTop.v proofs, unchanged) *)

Lemma dparams_strmB : forall s level strategy, ds_strm (set_strategy (dparams_set_level s level) strategy) = ds_strm s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.

Lemma W_set_strategyB : forall s v, za_W (set_strategy s v) = za_W s.
Proof. intros s v. apply za_W_same; reflexivity. Qed.

Lemma W_dparams_lvB : forall s level strategy, za_W (set_strategy (dparams_set_level s level) strategy) = za_W s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; apply za_W_same; reflexivity.
Qed.

Lemma dpf_rangeB : forall s level strategy, 0 <= dparams_forced s level strategy <= 1.
Proof.
  intros s level strategy. unfold dparams_forced.
  destruct (deflateStateCheck s); [lia|]. destruct (_ || _ || _ || _); [lia|].
  destruct (dparams_flushes _ _ _); [apply dfc_range| lia].
Qed.

Lemma dpf_okB : forall s level strategy, deflateStateCheck s = false -> dp_valid level strategy ->
  dparams_forced s level strategy = if dparams_flushes s (dp_level level) strategy then defl_forced_core s Z_BLOCK else 0.
Proof.
  intros s level strategy HC HV. unfold dparams_forced. rewrite HC. unfold dp_valid in HV.
  replace ((dp_level level <? 0) || (9 <? dp_level level) || (strategy <? 0) || (Z_FIXED <? strategy)) with false; [reflexivity|].
  symmetry. rewrite !Bool.orb_false_iff, !Z.ltb_ge. lia.
Qed.

(** the level change's state, as the table walk writes it (P.Zl_dparams.dp_set_level_eq for the ASan library's model copy) *)
Lemma dp_set_level_eqB : forall X level strategy,
  set_strategy (dparams_set_level X level) strategy = P.Zl_dparams.dp_tbl_st (P.Zl_dparams.dp_pre X) level strategy.
Proof.
  intros X level strategy. unfold dparams_set_level, P.Zl_dparams.dp_tbl_st, P.Zl_dparams.dp_pre.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|];
    destruct (configuration_table level) as [[[g l] n] c]; reflexivity.
Qed.

(** the two copies of the flush test agree (the front walk states Z.DeflateParams'; the statement the ASan library's model's) *)
Lemma dpf_same : forall s level strategy, DeflateParams.dparams_flushes s level strategy = dparams_flushes s level strategy.
Proof. reflexivity. Qed.

(** ** After the prologue: the frame written, nothing else (the entry lemma of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzDAA/DAA_ParKit.v, on bsegs and 112) *)
Section ENTRY.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis LO : lo + Zl_defl_ifaceA.ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.

Lemma SINVP_entry : forall (d : deflate_state) (m1 : mem) (j0 : list byte),
  denvA RT Σ0 me L sp_ lo -> DREP haI bsegs me L d -> din bsegs me L inp -> dout bsegs me L rest0 (ds_strm d) ->
  Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  munch [(lo, sp_)] me m1 -> wmono bsegs me m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp_ + -112) ->
  rw_cells bsegs m1 (sp_ + -112) (FRMP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0) ->
  exists zp1 zp2 zp3 zresv, SINVP RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me Σ0 0 d m1 j0 zp1 zp2 zp3 zresv.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_ParTop ()) [] "#+Idp%1p%2p%3p%4p%5p%6p%7p'2p'3p'4g0000g001QS10g0024S11g002RS12Q!s%1g0037S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g003\Q10Q11Q15!sE%:O1S1;pB1!t?%4>S1<Q!s<%=g004^S1>p,2RTp,3Σ0p,2mep,1Lp,3sp_p,2loO6S1?g0061g007BS1@g008RS1A!sT+f3O5g009eS1Bg00:@S1CQ1@Q!sI-g00;PS1Df4O1!sS$<iS1E!sK2f4!sA$>9S1F!s>/p,3inpO4S1Gg00?IS1H!sE15rest0Q1Df6!t,&@ZS1Ig00AoS1Jg00BIS1Kg00BiS!t[$CGS1MQ1Df7O1O1O2Q1KQ1:!sp'O2S1NO2O1g00DcS1Og00F5S1Pg00FUS1QQ1LQ1LO2S1Rg00G5!s6%!vN$!vY%O4g00GUS1SQ1RO1S1TO3S1U!u&$f7O3g00H5S1V!u>'f8!s:$IGS1WQ1Af9O2g00JYS1XQ1Af:!t%$g00KiS1Y!t1%g00LFS1Z!yD2LdS1[Q1[Q!yJ'\O1S1]!u]$1S1^O1S1_O2S1`!tr$MIS1aQ1Af;Q1`g00N]S1bp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:O>!t/$P6S1cQ1=!s%$!s/89Q!z{$PPS1d!zK0!xh'!w]'!v~-!tpf!yV&3Σ0g00QjS1efAf@f?f3f2f1f0ONi205zresvpB0120O2i213zp3!s5$1O2i223zp2!s5$2O2i233zp1!s5$3O2!},%!s+Mf0Q!|F4!{:+Q!|<57O5Q1GQ!{s=9!s_%IQ1J!{F$LQ!{Z%:!{Z'!{J$Q1OQ!zX':O3Q!zS-;O3Q!zN%<O2Q!zI%=!wL$Q1`O4Q!yP%>Q1`Q!yKi=O>O4f=Q1?Q!#4GCQ!ymFQ!yh~!yh@Q1efFfEfD!yc,!yZ'!yS'!yL'!yE'f0g00RHS1f!uo3!wL'!s3%!wO&!t;&!#3x0SYS1gg00T5S1hg00TR!sr-O2S1ig00UfO2!#8%$2Q1gQ!#3V,W=S1jQ16O1S1kO2g00W[S1l!s0$Y3S1mQ1Lg00YMS1n!s[%Q1kO2S1oQ1!tt$g!sq+Ym!tH2pO2Q1Rg00[BS1qQ1R!uf$[YS1rp,1LO1O3Q!s>%1g00\!se3sO3!|4%i241cpB1124g00^BQ1sg00_S!sV2tQ!s~'g00`jS1u!t4&4g00b:!v_'Q!s>'g00cIS1vQ!s%Ig00chS1w!#6S$xO1S1yO1S1zO1S1{O1S1|!sA%}O1S1~!#6|$!s8$20O4Q1Jg00dG!}L$Q!vs%d^S21O2S22Q1tO2S23g00e=S24O2S25g00fVS26O2S27g00gn!x|%1g00i?Q1@!{C&LAYO3Q1BQ1Bg00jXS28Q1eg00k4S29!uz&2!sG$m!~p$nQ!s='!x:%2:!x:'Q1Y!sB-j!#@#0[!s+1[!s2'!#9k$2;O1S2<O1S2=!ur,!uz,>O2S2?g00lES2@!t''!sb&A!s6$[Q2=O1S2BO1S2CO2S2DO2O2S2EO2S2F!uY%Q!uT'lbS2G!uT9G!uT0H!uT0G!uT:!s%57!u5/I!s,%J!s,%KO1S2LO1S2MO2S2NQ!tx'OO2S2P!tx2n3S2Q!tx9Q!tx0R!tx0!sB'2MO2!t/+SO2S2T!t/2oDS2U!t/9U!t/0V!t/0U!t/7WO2S2X!t/110US2Y!t/9Y!t/0Z!t/0Y!t/-S2[!t2+\O2S2]!t/+!}H+O2S2^!t,0!s@'!wu$5O1S2_O2S2`!t5$S2a!sS$!t;$!sP0^O1S2bO2S2c!tC$Q1gg011fS2dQ1@O1!t@0e!tc%fO2S2gO2S2hO2S2iO2S2jO2S2k!ui%2FQ2k!#9x~!#9xg_f^f]!#9xN!uN'BQ2PQ2j!uW~!uWicfbfa!uWQ!uN%BQ2TQ2i!uW~!uWigfffe!uWQ!uN%BQ2XQ2h!uW~!uWikfjfi!uWQ!uN%BQ2]Q2g!uW~!uWiofnfm!uWQ]Q2gp,3BELg0139!u#%!#Co+!#=u$gQ2M!#CL%S2l!s9'?!s9+m!s9'N!s9+n!#5w+!#9F&g014PS2oQ!#<d$!#:j$pO2S2qO2S2r!sb+s!sb-!#8y'!sJ$t!sJ+u!tA'[!s9+v!s9'c!s9+wQ1g!uE/2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!xR~!xRitfsfr!xRQlQ2~!{'$mQ2}!uW~!uWixfwfv!uWQ!uN%BQ2nQ2|!uW~!uWi|f{fz!uWQ!uN%BQ2sQ2{!uW~!uWhp+01Ap+01@f~!u]Q!uT%BQ2uQ2z!u]~!u]lEp+01Dp+01C!u`Q!uW%BQ2vQ2y!u`~!u`lIp+01Hp+01G!u`Q!uW%BQ2wQ2x!u`~!u`lMp+01Lp+01K!u`QwQ2xg014m!#U?,16CS30Q27!#:n$g016jS31Q23O1S32Q31Q24O1O2S33!s3$6!s3%4g017JS35Q21Q1LQ1JQ31!#Jk$7oQ25Q33g018QS36Q21!s%&1L!s%%g0197Q31!s%&!tE$9WQ23Q32g01::S37Q1LQ32O2Q24!tS'Q!s<&!ta'OBQ26!tc'!sC-!tq$O<S38fcO4Q!tz$:TS39!uL&:!ub$e!t,$S3;Q39!sh%!s<&!u[,<!sA$4!sA0!v'&=g01;9S3>!#V013?!sR&!#V^-!s7$!sE%@!sE':O2S3A!#cy-S3BQ3>!#TR13C!sW'!#U$+!sk,HO2S3D!sk1Eg01;jS3FQ2AQ2CO2S3G!#P\%2AO2S3H!sd'CO2!s?'DO!#ex%S3I!s/'J!sN'!s\$Kg01<RS3Lg01<nS3M!t,%f1O3pB0000i252Ha!z-$5S3NQ3KQ3L!si'DO2S3O!tw+!sI$PQ3>!#QS+2_O2S3Q!vK'!#Q<+3R!sk'_!vj+2`O2S3S!uo1TQ3>p!#_o,3U!sT%!s:%!vV/1oO2S3V!se1W!wC$!#Tc/3X!t>'Y!wC6ZO2S3Y!sk1Z!sk$!#VY/3[!sW'U!sk6VO2S3\!sk1]!sk$!#XO/3^!sW'Q!sk6RO2S3_!sk1`f6Q37g01=RS3ag01>8S3b!x>'O2Q3HeS3cO1S3dQ3Ip-0p-0!}U$Sg01>YS3eO1Q1<Q3eO1g01?ES3fQ1Lf!wZ$gg01?cS3hQ!#3M%@AS3ig01@eS3j!s;'APS3kg01AoS3lQ3lg01BOS3mg01BoS3nQ!sQ&Q3kQ!sG$Q!sB$CSS3o!sB:D7S3p!#3I$DbS3q!u$$eO2S3rg01EES3sg01ElS3t!sA$3O2S3uO4g01FOS3vO7S3wQ!tI<FoS3x!sB7f3O6S3y!s`:Q!t~9Q!ty'GSS3zQ1LQ3uQ!u&%2bO2S3{O3S3|g01H6S3}g01H]S3~!sO$!sL%AO2S40Q11Q2BO1O3S41O4Q!u=$42Q!ty:4O6S43O7O7O7g01I@S44Q3lO1!u4WQ3rQ3}Q3u!tF+5!sVBuQ3sQ!tv+O7O8g01Ib!sY,mO2S46g01JDf0f2!ze%K6S4!s-$VS48O2Q1mQ!s6$L6f0f2O2Q48O3dg01Lb!xb%f1O3O4S49i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#tH$9i2:4__!#tV%:i2;4__!#ts%;!{z-!#_v%f0O2S4:Q1Bf1!#Oj'f0!x<%4;!#5>$4<f2O!s$$!sI'e!|C$4=Q28f1!#`z%!#5b,9!s+$:!s+$;f0Q2eQ2a!#5Y'f\O4i2<7__arith!u;$<i2=7__sat18!s7$=i2>!s7&2!s7$>i2?!s7&3!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B!s7&6!s7$Bi2C!s7&7!s7$C!t:'D!s=&9!s7$Di2E!s7%20!s7$Ei2F5cstr1!s5$Fi2G!s5$!sD%Gi2H4cstr!s4$Hi2I4FRS!sB%I!vS'g01MAg01NP!#8Z+1S4>!#:Q$4>g01O`O2O2g01Q<!#la%g01RNQ!#Bn&O2S4?Q31Q1NO1S4@!#Bv0IOO7Q!#fG,SaS4A!#9k'4B!x&+Q4@O2S4!#<v$YQ!sK'!s=&D!#Ty%O2S4EO2S4Fp,2LO!sS%!sB$g01U2O2!#9|&g01VV!#Dn%2AF!#Ds&2mep+01N!#yt$lofpfmp+01Cp+01Bg01Wn!u6-Q1TQ1sQ1!#Vm$!z`&!#VH%f0!vB$f0!t@'!tB$YF!sI/1!sI%1Q1l!u1%Gg01Y`S4Hg01Z:f1O1Q!s2$[UQ1s!sU$!s5$\jQ1tf1!sx$^A!s2&!{R&!#Dt$34Q38fhO4!s0$:Q!#B=,!#B,,3=Q39!w^&IQ4CQ3?Q3BQ3CQ3EQ3GQ3JQ3NQ3PQ3QQ3TQ3UQ3WQ3XQ3ZQ3[Q3]Q3^Q3`Q!#:X,!s%/Q!#E>&!s%7PQ3eg01__S4Jg01`KS4K!#7K$a4S4!sJ%}O2Q!s<$Q!s7&vQ1w!y-%M!s9'wO2O3S4NO3S4Og01a]S4PO2Q1SQ3e!#7Q$Q!#<,,bIS4R!sx$!s+$!#<9$3O2S4Sf2g01bgS4TQ!z<$4f1Q!sR/!sX/8O2S4Uf4Q!sS,9!sA&6O2O4S4Vf9!s^69O2f5!s[,S4W!s^+7O2S4XO4O4O4Q!#=g%Q3i!#808!#96VuQ3}Q!#<}%!#u/%2S4Y!#9F'Z!sfA4YQ3s!sf'4O2S4[!#9Q'Q!#:w'!t~nr!t>-!#wq$4O1S4\O1O2!u'+]!#<k:;O6S4^!ti~!ti-5!ta0_!ta;<O6S4`!ta~!ta-\O1S4a!td-b!td;=O6S4c!td~!td-2!$7j,4dO1S4e!tq-f!tq;>O6S4g!tq~!tq&2<!t\-h!t\;?O6S4i!t\~!t\&4\!t\+!tY;@O6S4j!tYF!tB@z!t<$[!#Fj%1kO2S4kO3Q3}!s9'!$#pC!s%a2L!$&l2!s$SS4lO2S4m!vN'!#H7A!#5BH!su+O7O8!s$1Q46Q4!#BT$!#C&$!#Bw$8!#FK&J4__x!#F=$Ji2K4__x!$<O$Ki2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x6!s4$Ni2O4__x7!s4$Oi2P4__x!t0%Pi2Q4__x9!s4$Q!#G[$!#GS$i2R4__!$=e%Ri2S4__p!t<%Si2T4__p!t<%Ti2U4__p!t<%U!#=UQBQ1gf0!#Gv$nQ28f1!#H;$S4o!#Ht+9O2S4pf:!#D{$4p!$<`$!s0$>!s0+@!s0+B!s0+!$%G$Q1Yf9!zN$Q4l!#Eg&f8f9!#Al$9!s<$O!$?yS!#Ib,J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!#J:-!s+$R!s+$S!s+$T!s+$Uf0Q2EQ2OQ2SQ2WQ2\Q2f!#YP,!$,C'!#tZ'!$/g'!#\Z&!#]D&!#Db$fA!#DU$@fbfcfgfkfofsf~OG!z'$<!#I|$!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!sP-D!s+$Ei2V5cstr!#Kl$V!s+$F!s+$!t'%H!s+$IQ4GeO3i2W2Hx!y>$Wi2X1!s1%Xg01cE!#F~,O3O8O<Q!$>&0+01NO3!#fNHa!$:`51d\S4q!#Jw%Q!#jb$TO1!#eH'7O4i2Y4!$FO'YO2i2Z2!{g&ZO2i2[2!#PX%[O2i2\2!#Pt%\!#h3~!#h3jU!uf$p+01S!#h3Lp+01I!w3UQ!w-3V!w-1!v~'!vx'!vr'!t5cWO1f4!t5C!ws~!wslYp+01X!uI$!#m$O!vX\YO1f6!vX=!s|ZZO1f7f3!s|9!wN~!wNl]p+01\p+01[!wNW!vGL\O1f9f5!vG3!skQ]O1f:!x4$!sk-!w+~!w+lap+01`p+01_!w+Q!v6I_O1f<f8f4!v6%g01f6S4r!v5~!v5idp+01cp+01b!v5Kf=Q!uO9!uF~!uFL!uA%!x_$f@!uFAf9!u>1!u5~!u5Lb!zi,f?f;!u57f5!u,$!|b~!|bX>!~u$!t|+f1g01fPS4sg01fk!tu0!sh&O4Q1B!$\S1+01_!|d%`!#C'$6S4tQ1Bg01hB!#CC&3sp_g01iZ!uh%!ub4O4S4u!t|%!}P$6S4!$;K$!$_='!s>%3S4w!s>$!~>$+01_!$_,kp+01^O>O4S4x!t1$!$aq&!uW'!vX$O5S4y!tP3!#3h:`O1f=!#7g$O7S4zO4S4{!sc$H!t#0!v-&!s\,O5S4|!sO$!$be2!sG'!$bh&S4}O1S4~Q!$lk$!sy,3!$lk$50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2Q4sQ1mQ1<!$k?$58!x#$s!$Al%!s?$22O1S59Q1tQ1tO3S5:!sB'LQ1iQ1iO3S5;!s:'=g01k2!y>-O2S5<Q5<O3S5=Q1gQ1hg01lF!sI2>Q1eO2Q5>O2S5?O2S5@O2S5AO2Q37Q!tf$!t|%5:Q5A!s:$9Q1t!s:&;Q5@!$+N%1i!s:&=Q5?!s:$=Q5<!#i51wO4S5B!#i8B!#i0c!t^$!#gU$!#gP&Q3g!#eZ+!#yJ@m]S5CQ!#e7%r!#Y,%!#wL&!#U~@!tG$gQ1hf!}t$2f0O2!#QT$f0Q5>O!#qm$!#ON_!s+$!#OE;!#h<$O4Q4sQ4tQ57g01n@!#3E>f@p+01Rp+01Qf~Q!wd~!wdK!#^0[3uQ!#]}&!#{l'!#\#+!sfF!$#001_O2S5DO3S5E!t#,!#\1'8!xyIYf0!#X@$2!#XR'Q1Yf1!t,&F!#X]+!#Ws-!#sk&p,3SPHO!#U'$!yN~!tg'`!t]%1lO2eg01oSS5G!s<'g0204S5H!#42&k!$]h$5IO1S5J!s<'`Q1YQ2oQ1kg020MS5K!sf'S5LO2Q1n!s6,MO2!$jO&g020jS5N!tQ+!$_M%!sN$OQ!#y&'5M!sB%5M!sB$!vT'g021QS5P!se0!to$2S5QQ!#]W%k!se%1g!se$e!se028S5R!se+5I!uF&5L!u\$!sM,^S5S!sM6MQ1`!sM'!s[$!s:%LQ5G!x8%!uA&TQ!vI'!s='!vL&Q5K!sO0UO2Q1o!v?,S5VQ5N!sI-Q!v5%3V!uQ$o!v,&S5W!tS'P!sS0!u{-1!$pb&o!u{0Q5R!sX0!uR+U!uy-Q5S!sK81!#??&!sN+U!s=%Q1Lf5Q37Q3aQ!$5=$!tw%Q5OeS5XO!$'u'!$+2$5YQ28!|A&O2f=Q!sI18!#a`$8!sk'1!#y{723DS5Z!#y`$g0240S5[!s1&Y!sM$Z!#v+&5\!#ym&{O2O3!#z;0yO2S5]!s:1xO2S5^Q!sv$Q5\Q4MO3!s$%Q!t@'!sQ'|!#{3'!sT+5]!t2+5^!sb+Q4JQ4NQ4P!#~/%!#{0'!#5u'!#yn44O2f2!#yn,5_!#z{'!sG%5O2f3!sG,!#yyE!s=8g025:S5`!#7:T4kg025^S5aQ3r!#63&6S5b!#79I!#sj'!wp&cQ5a!#7I$g026ES5d!t4%!#rI&;O2S5eO3Q4YO3!#7K,!#r2W!$6JIk!#{wL!s=9!v+Lz!yJ$cQ5DO3!v#+Q!uz+4[O3Q3u!uoO!#p=A!w}/!trJu!s[0S5f!#pkH!s+$J!s+$K!s+$L!s+$MQ!~;25Ig026hS5g!#5h&h!#4'$f3!#6D'!{]$2!#64+Q1BQ!$8,&!#3~&!s\&Q1Yf5Q1_O2!sd,6O2f3!sd/!t,$4!#;/%iQ5i!#n61!#nBIf0f4f;!#5x$f3f:f9f1f@p,2ALO!v6%<i2]2H!$6j$]i2^2H!$8J$^i2_2!$7F%_i2`2q!s2%`i2a2H!$9Z$ai2b2H!vr%bi2c2H!w+%c!sh'd2H!$9Q$di2e1!$8,$ei2f1q!s1$fi2g2H!$:+$gi2h2H!#?V$hi2i2H!#F2$i!th'j1!#>q$j!#DY~!#DY/!#D\4!#5>-2O2S5jf1!#5b-k!#5BB4Z!{9I5EQ3}Q!$/y'!{0I!u'&4nQ1gQ5Ff!$?:6Jf0Q1p!#Cj%+01LO!wE%!#Ci}fzfyg027EQ1A!%5a&!#SV120fxp+01Tg028Z!|J$H!$<L&>Q31Q20O1S5lO2S5m!#V{$2S5n!%/x'Q4>O2S5!s<$pQ3L!#xM%!sj-1jQ1]O1S5qO2S5!$l#'5sQ!s\%t!s\$g029EQ!si$Q!s9$g029nQ5nQ5oQ!sR$Q3!%?t%!t%$Lf0!wA$!$O|$L!#8q$:VS5uQ1gf1f0O2O1i2k1y!sM$k!sS&5mQ5rQ36!#3o2!~z$!s|0!s19!#?2$L!#R_$g02;4!tK+;WQ1Y!tH&4O2i2l1m!s]$li2m1n!s1$mQ4>!vv$7!yE$>O2Q5lQ5qg02<;!$Z4-!$Z+&!tT82!$YW+f0O!#`H&XQ20Q5q!sA&5qO2O<OB!#[G%2lo!s?%!wE&O<Q5uQ5oO1O6Q5uQ3L!s0%!~>~!~>&!$$24!$$8D!$=T+!$<{5!s+&Xf9!$<w/4WO4f2Q4V!$=Z$SO4S5v!#Q$e4Y!#PC&{!s/'!$0-&2IO1S5wO2!$P@&MO2S5xO3O3S5y!#P[$5c!#<O3!#@4P^!#@4F!$1iY[!s%Q!%3-$!s$_S5z!$56'!$9t~!$9t%!$3o$;O1S5{!$=E,Q4`O7S5|!tN~!tN'!$@H/Q4cO7S5}!tF~!tF%6!tA-gO7S5~!tA~!tA%]!tA-iO7S60!v|~!v|+dO1S6!w#/jO7S62!tI~!tI$5{!$=<CAO6S63O7S64!#Hu_!$<{q!~;;!~kF4a!~2:65!s?9!s$OS66O2S67!#Bj/!vW,!wv8g02<`S68!vsV!#a<05qO2!#a1%Y!xEBBO6S69O7g02=D!sH7O5S6:!$>z4!#M7Z!s+$!#sS$O!s+$P!s+$!$></!s+$R!s+$S!s+$T!s+$Ui2n4__p!$?2$ni2o4__p!t>%o!#=+V!#cq$1Q1YQ2bQ1YQ5wQ2MO2O2S6;O2S6<f!$_^$f:!#NL$5z!#X:$!$>Y&:O2S6=f<O2S6>Q1BQ6=f>O2S6?!s3&@O2S6@!s3&BO2S6A!s3&DO2S6B!s3&FO2S6CQ1gQ66f9!#EX0f9!x=$f:O2fIO2Q3LO!$>kV!$>q~U!s+$n!s+$of0Q5o!$?$6g!#=eV!}AG!#E]$!$@0]!#E4$4>fQfSfqfrfvfzf~p+01Cp,3LOSOJ!{A$!#oj~4g02=hS6DQ1UQ4>Q5lO3eO9fwg02?B!#Lg-Ufvp+01T!#I'$@\g02B3f0O2g02CI!#I6$!#b[%2M!$`''g02Da!$_A3zO4S6E!#GY~!#GY[1PQ3eQ4J!#b~0~O2S6FQ4NO3Q!$^`0!#H/'!#GKE!#EpX!$\&%!#:^O!#:--!%TD&6!{8D!s$'S6G!#E4N!#8pG!#I>S!#E,D!#D/D!#C6D!#B=D!#A<D!#@$a!#=C$!#{|,!#=C?Q!#h-:!$T[;69O7O6Q!#<<~!#<<N!s+$!#U+$!#<+XBf9!#;]$!zd$2Q1gQ6<f3O2Q6>Q6?Q6@Q6AQ6BQ!#:y'8!#4H%BQ1gf9!#:q'!#dK&!#:z~!#:zj28fB!#s<%2!#;+82M!$UZ$!$S8]!#XC$f@fTftfufyf}p+01Bp+01F!#:0~!#:0-g02F7S6HQ1Uf2O2ei2p2Rx!sB$p!yK$W!s+$XO6OBQ4sQ4vQ56Q19g02GK!$7902H`S6IQ18!#\I$Q6HQ4uQ!s8%1O2!$OQ$Wf2Q!#:%~`Q5G!%/-16J!#zw'!s@-!#zz+!sU1O2Q2R!#zz,6KQ5N!sI/!#y#$g02IJO2S6LQ5OeS6MO3S6NQ1BQ3_Q28Q2R!#{<&6Og02J0S6Pg02JLS6Q!tn3ReS6SQ6R!u1$!%1~/6!#}&+!s@-!u1/U!u12V!u1/U!u1$!sI,Q!tu%V!tu$\!tu$V!tu+WQ6PQ6Q!tP3XeS6YQ6X!tk$!%4X/6Z!tk-Y!tk7Y!tk2Z!tk/[!tk$Y!tk3\!tk$Y!tk$Z!tk+]!tk'!tP1^eS6_Q6^Q5TQ!$#k0!st&`Q5!uN&!$$P-6aeS6bQ6aQ5G!}x-_O2S6cQ!$+u'2_Q1eO3O1!#qL&u!u[02_Q5K!se1O2Q2`!u[/dQ5N!sI/Q6L!%;E&_O2eO3S6e!ug$S!ug$`!sl&S6f!ug&!tl2geS6hQ6g!wT$!%=K/6i!wT-G!wT7G!wT2H!tw/j!wT$G!wT3k!tk$D!tk$H!wT+l!wT'!tP1meS6nQ6m!tk$!%@0/6o!tk-9!tk79!tk2:!tk/p!tk$9!tk3q!tk$A!tk$:!tk+r!tk'!tP1seS6tQ6sf0Q3LQ3KfL!$g9$i2q1!%?$$qS6uQ3KQ3!#93$qS6vfMQ3cO1S6w!#F]$!#;],!#rV7!#rL$SO4S6x!#EuY!#?VS!#FKE!#D3'O7O6S6y!#U|:5O6S6z!#AJD6y!#@m%!#@]Q:!va1BQ4o!#>T'f3!#>t-1f!xt$8f!#{;$!#>{:!#>K6:f0Q1B!}|$!$0i$!|P'!#:$$YO2S6{!$6E$6{Q2cO2!&&c$!sY-!yQ+!sO/?!sO7G!sO6N!sO7Q!sO6r!sO7U!sO6t!sO7Y!sO6[!sO6!%3C'!sO-4D!sO&3LO2!s$/!#5|%6{!#@%$WO!#~%$!#?g-Ci2r2z!%8b$r!t8/!#Sf$!w+%UO2S6|!t>&|!#B$&!tA+ei2s3H!%7q%si2t3H!%9K%ti2u3H!%8J%ui2v3H!%8h%vi2w3H!%9-%wi2x3H!%9L%xi2y3H!%9j%yi2z3H!%:0%zi2{3H1!#~f${i2|3H1!$$3$|i2}2H!tO%}!s+$a!s+$b!s+$!$$,%!s+$d!s+$g!s+$!ul%!$#W%!s+$j!s+$!$@Ar6HQ1U!vi&!w^$eO2i2~2Ho!|V$~!s+$!$uq$qQ4veQ4sQ4wQ55p+01S!s4$xQ54p+01P!s4$yQ53g02Kf!&42-!$QD/p+01Xg02M<!sI$U!sI2,3LAY!#W7$!#v{~!#v{+!#6f9!$%wD!#dpN2>!#dp3S6}!#5UC!#f986}Q43O7!#5qR!#5k-!%Ca&>O2f1!#aW11!s=%2!$1~$!#5^>:f0!$%-+!%Uj+!}V%!s6'fiO!|L%!$HI~!#]~$!#6M'2>O3e!yV~!yV~!yV35x!yN4~!yN[~!yNYS70!yQ6M!yQ9M!yQJS71!yT0G!yT2!s6&fe!yT~!yT2!#SD'M!yT~!yT~!yT7!$@k$0!#45&pO2O3!yg372!ygZ72!yg[3!yg6q!yg9q!ygL4!yg0Q!yg2!s6&fa!yg~!yg2!#Z6'q!yg~!yg/Q73Q!u}2U!u}2!s6&f]!u}~!u}2U!u}~!u}:0Q!#3e1Y!u}2!s6&fY!u}~!u}2!&:u,3eO<O8Q4sQ4{Q52g02NX!$xK5zf0O5Q1BQ!%gM%!&:M,31g02P2S75Q4zO1O1O2Q2@!&'c%17O1S76O2S77O2!$hU$!%_}%!#Rz%31Q75g02QIg02QfS78Q1PQ78g02S9S79g02TLS7:Q18Q1Yg02U2S7;!tJ%g02VC!$lE%!$%%$!#J&%!sg&W_S7<Q!sb$g02Y2!sQ2!sO,ZOS7=Q1z!%:V$PQ78Q79!s_+[b!s_9!sJ+Q!%WW-31!$n02!s]+!tm/Q!th-]?!t/;!tc$:!tc7^]!sZ5SQ78O1!$Wi&!$Wq'!sb4`;Q1@g02aO!v[;!uQ,!#B'+!sB4g02bgQ1@!sC;d>!sC;!$]@$!v$6eT!v$@6!v$7g2!we<f!v5>!s$$1O1Q2bO3e!zL/!$t83aO1!$x=%2O7!sZ+S7>eQ7>g02hL!#K#-a!$u%<bO1f?f;f7f3O7S7?f2g02ihS7@!{|%!#{@$jFS7A!#_a/!s2'f0O2S7!#{{+bO4i301zpB0130g02k\!u<,7?O1O1S7C!zK$!}q'7BQ!}A%!sZ%f1Q2bf0O6!sH,2c!sH&g02l8S7D!#M1-b!#`,,cp+01W!#iRL9!vz7hO1fEfAf=f9O7O1S7EO1S7FQ1gQ!%xY$7EO1O2S7G!#7-NFQ2AQ!#3~$HQ!%w1'76O!$hY&77!#=V&S7!%w1&7J!%vL%!%vt$76!%vt+!#Q4$S7K!%vn/77O2S7L!#>F,5S7M!#8T-f3!#_4$7NQ7If9!s3&O!#BP,!$pIT!$:p9wQ3y!#]^,45!#A>G:S7P!%kD+4:!%bc$=!#@i3:S7Qf0!%Fo-fx!$RD/E!#:=,!%F,T31!%iP%1pB2131i32!s7&2!s7$2i335cstr!tA$3!tG%!#;-=!zQJ7FQ!ynP7HQ7JQ7KQ!xT1Q!xM$Q!xF'!#yX,!xLl!%ui;43!s@<2Q6z!%tM$!#G|+!#Hz?|Q3}Q!%uo$40Q18O3S7R!#dv&!ydH!s+$!#}/&!v$0!%r%$f!#G{$<!#ci$O2!#H'+bO2S7S!}N-!z;/!s+$!#zg%!%qp'2^!zJ/!#`D-!zJ`p!z?$!s+$!z:%!z'~!z'fQ!#Nux|!$B}NQ!$Bx_!%&}%|!$ih$!$B{1!#\Md4;!#O251hQ7S!#}9$!#\MS!z3'!#I8&!zC+\!#I8/!zC~!zC7DQ1U!#>r,hQ2c!tx-O3eO9i342Z!tA$34Q7Cf0O6O7i352EZ!s;$5!sA&4sQ4|Q51g02mT!#di4!%6-3p+01Vg02nkQ4}p+01UO2Q!#>u0_!%ww,!s]$!#e&~!#e&'Q7PQ7Qf0Q4E!tN+fR!$es~!$es$!uRv!#9pN!$4YN!$?536FQ4O!$?&<!#xC-!$`84Uf:!$`8,4!$lI/:O2f6!$za-f3!s]'Wf:Q!%urK!#3ZD5c!$=b+e!$=bI!#<2:`!s@<c!#55I4YO3S7T!$?@/S7U!%vV~!%vV,!$^L1!%pt\4]Q!%o|]4_Q!%o/G!sd:bQ63!sd]fQ69!sd]!%s/;CO6!$EQg5e!%:GZ!yl%!#C%'S7V!$Au~012Qi365__x10pB0136!#C{5B!$B+s!#eo&2Q6;!#=A%1Bf;Q1Bf<!#=g&f2O2S7W!#E,+!$W/&;O2S7X!%nN&7X!%nN&7X!%nN&7X!%nN$!s0$F!s0+H!#Es';Q1!%=H0!$C#$!#F%0!s+S!$BrY36!#G74!s+$!$Bx?!$Bk34CQ4B!#Tx,!$UoZ@!#<E+TfU!$Bq7SPHOK!z1$!#AMu!#<q~!#<q3!$Tk<!zh-!#HU1!$5&[6z!#8L;!#4<86O6S7YQ!#9O2!#H~{7T!#H~,!#:w,Z!to;7O6S7[!#IDTK!#3k5!w?6Bf3Q1Bf4!#q|&f1O2S7\!~w%]!~s'!#Iy1W!#Iy%3O2S7^f6!#I|@K!}25!#J6-!&?~+!|n%!|25RO!u[%!#lQ~!#lQ$!#H<'1hQ4D!ti-O3eO9O9Q4sQ4~Q50p+01Ug030!$/J0Q!#k%+31\S7_!%Wy%1!#a%$7@Q2!#i]%!&CK'7`Q21Q7A!sa+Q1Y!s2,!%$^'!t1'`!%j&%mg032kQ4?Q1eO2g033KS7a!#ee%!s<%3S7bQ5HQ7bO1S7cO2Q7aQ7bQ7c!t=<4?O2S7d!#ej+O4f0!sZ$@!yD$e!{%$!sc9f0!tu-c!tu%3!#^`&1g!sN0!%Eu%!tH-1eO2S7eO!$b/2|O4!#}\~!#}\A!#Ht/!#HQ$f2!s<:3g!%&=$!#Hx,2!saJ5j!sa3S7fO!&@>x!$xh'e!#gF$gQ!&@N+[!s<+h!#B/&!#B#@hQ3s!#58%7gQ3r!%Aq+!#e$,3!#W&YBQ!&/j%!$#E$!%M|$O2f3!#Vl>mQ1;p+024g033kS7ifAO1O!%gz$Q!s4'O3f!{&,f@!#y8~!#y8$!uR$!$<4&!|N/7e!#nS-eQ4?f0O6i372Z!#DZ$7f0O1Q7cg0358!#lq&4?Q!&OW4!#_7E39Q7`O1S7j!#m>,!s7$kO2S7l!|Y`6JQ6KQ6NQ6OQ!$Vc$6TQ6UQ6VQ6WQ!$U0$6ZQ6[Q6\Q6]Q!$SU-!$SD%bQ6aQ6cQ6dQ6eQ6fQ!$Q8$6iQ6jQ6kQ6lQ!$O]$6oQ6pQ6qQ6rQ!$N&,6uQ6vQ6w!%^^[45!#K_B!$MK95fO6!sa,w!#J`DQ1LQ5Y!%GB%1Q1eO3!$K@+!#HR$!&7'4!%d1$7kfSfX!#Z,5!zU%r!#qa&kO2e!s8$s!s+$!&[g$u!s+$v!s+$w!s+$!$_i$y!s+$z!s+${!s+$|!s+$!$F0~!$F0=!#`GC!uZ%4?O2eO8g036PS7m!|-;O6Q!sC=!}F1!#;B+dO4!$OF$!vm&!sI&O2S7!'0+'!tP%S7o!#;&&dQ2DO2g037g!t;&!tU/4S7pO2S7qO2O2S7rQ4F!#B9%4D!'B+$1gQ!'?Q&!#?c,2g039:S7s!#=@-!&ZJ/4Q!sC2!$A@-!sC5!$;/,!sC5!$4c,!sC5U!sC?Y!s}>!#ML+b!sC%!u5-!t|5!sC0!t|3!sC0!t|3!sC0U!sC?Y!s}>!t|0g03:!$_e,!w>/3f@Q7r!#f402F!yf0+02;!#@a-p+01!xy$t!#@g~!#74~!#74T!#B@B7f!%Q2-!#}a]!#a0Y}Q7g!#pI-!#]7D!%`[V7g!%Zz/!#9$,45!#\bO!#A\1:!s+$=!$Tn$!#9I%2!#9I11g!#9I;!#Ay17qQ4?!#AT+hf{!$Z96!s+$r!#5[%!#5r+!#9g~!#9g~!#9a>!}_u!#nT:!}k~!}kK3KfI!#U\$!#F+%3KQ7!#_H$qfJQ3cO1Q7If3!sR&Q!sR06vfR!sI%!#[+5!#|XT!#h$93!#[CU!#g5D!#gj+7Y!$++17V!}RPB!#Yh=!$'P$f!'Hf&7\Q2DO2f4!$']+7W!$'S8J!#Y<77pQ7oQ7n!}i0mO!tq%!#ap-!{Q%!%c<$!{u%!|%%r!#@E%77!#D\~!#D\~!#cbL!~#E7jQ!#Lt~!#Lt~!#Lt7!#m@9!$sX8_!$sX%!}NZ7Y!s@<[!#ekQ8O6!$Vp;U!~'A4[!%62/S7u!~'%!#f[[7ZQ7u!#eUZL!~qF!~w'4Q1Bf5Q1Bf6Q4HQ7]Q1gf3f0O!$pA'!#e`%7^Q1gf4!#eZ$!#eODL!#3?7!$P\$!#E~+kO2S7v!#qd$7lQ7n!#no-7k!#3c+iO!$pM$!#>L7!%hv,!t%+1hQ7v!#>a,!'sX-!#N@&!#Mr,w!uJ&!#Qq~!#Qq~!#QqD!vD<d!v#0x!vG,!v3,!#hv%!w~,x!$3i%84NI0'!tN$8i393_H7pB0139i3:3_H6!s3$:i3;3_H5!s3$;i3<3_H!#e~$<i3=3_H3!s3$=i3>3_H!$Kq$>i3?3_H1!s3$?i3@5SEPiS!s5$@i3A!s5$b!s5$Ai3B!s5$h!s5$Bi3C!s5$p!s5$Ci3D!s5$w!s5$Di3E!s5$s!s5$Ei3F!s5$o!s5$Fi3G3_H!#^B$Gi3H2_H!s2$Hi3I3NI!s?%If@f?f>f=f<f;f:f9f8f7f6f5f4!&P3'Ai3J5fi_nii3K!s/$oi3L6fi_imgi3M5fi_ioi3N!s/$si3O!s/$wi3P!s/$pi3Q!s/$hi3R!s/$bi3S!s/$Si3T5fi_osi3U!s/$wi3V!s/$pi3W!s/$hi3X!s/$bi3Y!s/$Si3Z5fi_zon60!s#$1!s,&A113J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Zi3[3IO!xh%[i3\2NZ!v:$\f0O1i3]1si3^1en200113]00021113^1112m!s\$]!#XP0v!#o5+O4e!+4\$Q!#o0+O2g03;`!s5+6O7Q50e!&A&&!s$5i3_2Z!yF%_pB!&N2$f0O2!t`$!uu%12112X00!$OV$j!s+$1!sL+1!sL>2!sLH3!sL=i3`4ART!#?#$`i3a3L!vk&ai3b3NO0!s3$bi3c2SR!s2$ci3d3Bl!{K%di3e2B!uU%e!uO7!xJ%!t[%i3f2B!|:%f!sREg2B!t2%g!u57!sR1h2B!|t%h!sREi2B!}9%i!sREj2B!}V%j!sREk4Bimg!sT$k!sT=i3l4BEL!w&%li3m2R!v\%mi3n2R!v<%n!sf'1!t<<o2R!v<%o!sREp2R!v<%p!sREq2R!v<%q!sREr2R!v<%r!sR?2!sR$s4LIBm!sT$si3t3F!um&ti3u3ZS!#54$ui3v4FRM!#55$vi3w2LV!s2$wi3x3SP!s?%xi3y3AL!tJ%yi3z3TOP!s3$zi3{3LOW!s3${i3|3ST!sZ%|i3}3M!#67%}i3~4AR!sA&~!#6;;<i406de_arti415de_mii426de_stki436de_lowi446de_topi457de_al16i46!sO$p0i477de_livei488de_framei496de_zshi4:9!s<'si4;!s}$ib!#5w/101<114014114214314414514614714814914:14;i4<4ENV!yx$4<i4=3FR1pB014=i4>4STK!s4%>i4?3MI!s3%?i4@3WM!s3%@i4A3MU!s3%Ai4B3RMd!s3$Bi4C4DOUT!s4$Ci4D3DIN!s3$Di4E2S!s?%E!vv$_!~BD4F3EN!xO$4Fi4G2j!s?$4Gi4H2m!tM%Hi4I1!tK%Io").
Qed.
End ENTRY.

(** ** The post "the continuation at this state" (KQP (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzDAA/DAA_ParKit.v), on bsegs) *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQPB (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQPB_close : forall T Σc ms0 c, evt bsegs (KQPB T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.

(** ** The theorem *)
Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDEFL : deflate_in_cpsG4 RT.

Theorem deflateParams_proofB : deflateParams_cpsA RT.
Proof.
  unfold deflateParams_cpsA.
  intros until lo. intros FDO MST -> -> -> -> DR DIN DOUT ENV DEPTH CRED BEL IO INO ONO SYE RLA RAI SN0 MA0 PATH AVN ROOM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold DAB_ParStmt.ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  assert (DEPTHk : lo + Zl_defl_ifaceA.ZA_DPARAMS_STACK <= sp_) by exact DEPTH.
  pose proof (st_lay _ _ _ _ _ _ (proj2 DR)) as LAY.
  assert (G_LO : lo + 512 <= sp_) by lia.
  destruct PATH as (HST & RLV & RSG & RLF & RLI & RSI & PV).
  pose proof (dsc_ok d HST) as DSC.
  pose proof (proj1 (dpf_rangeB d level strategy)) as FO0.
  assert (WP0 : forall X, za_W X = za_W d -> 0 <= za_wpost d X (dparams_forced d level strategy)).
  { intros X EW. unfold za_wpost. rewrite EW. apply Z.div_pos; lia. }
  revert PV ROOM Hk. generalize (deflateParams_core_bad d level strategy DSC) as EBAD.
  generalize (deflateParams_core d level strategy) as R. intros R EBAD PV ROOM Hk.

  (* the returns *)
  assert (KX : forall Σc k X rc, R = (X, rc) -> k <= za_wpost d X (dparams_forced d level strategy) ->
            SKPret RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k rc X).
  { intros Σc k X rc ER KB.
    apply (dpA_epi RT AF Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTHk G_LOS G_SPH T Σc
             (za_wpost d X (dparams_forced d level strategy)) k rc X KB).
    intros c' Hc'. apply Hk. rewrite ER. cbn [fst snd]. rewrite Z_to_bv_mod64. exact Hc'. }
  (* the level change: W kept *)
  assert (KLV : forall Σc k lv X, 0 <= lv <= 9 -> 0 <= strategy <= 4 -> k <= za_wpost d X (dparams_forced d level strategy) ->
            dparams_lvA lv strategy R X ->
            SKPlv RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σc k lv strategy X).
  { intros Σc k lv X RL9 RS4 KB (RLX & RMX & HEQ & HNE).
    apply (glue_lv RT AF MSET Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTHk G_LOS G_SPH LAY BEL IO ALs INO ONO
             T Σc k lv strategy X RL9 RS4 RLX RMX).
    - intros NE Z0 M0. exact (proj1 (HNE NE) Z0 M0).
    - intros EQ. apply (KX Σc k (set_strategy X strategy) 0 (HEQ EQ)). unfold za_wpost in KB |- *. rewrite W_set_strategyB. exact KB.
    - intros NE.
      apply (glue_tbl RT AF Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTHk G_LOS G_SPH LAY BEL IO ALs ONO
               T Σc k lv strategy (P.Zl_dparams.dp_pre X) RL9 RS4).
      rewrite <- dp_set_level_eqB.
      apply (KX Σc k (set_strategy (dparams_set_level X lv) strategy) 0 (proj2 (HNE NE))).
      unfold za_wpost in KB |- *. rewrite W_dparams_lvB. exact KB. }
  (* the room for the output so far *)
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. destruct (dp_valid_dec level strategy) as [HV|NV].
    + destruct (PV HV) as [PFL PNF].
      destruct (dparams_flushes d (dp_level level) strategy) eqn:EF.
      * destruct (PFL eq_refl) as (PG & _ & _ & _ & _ & OLE1 & _). cbv zeta in PG. destruct PG as ([OLE0 _] & _).
        eapply Nat.le_trans; [exact OLE0|]. eapply Nat.le_trans; [exact OLE1| exact ROOM].
      * destruct (PNF eq_refl) as (_ & _ & E1 & E2). destruct (Z.eq_dec (ds_level d) (dp_level level)) as [EL|NL].
        -- rewrite (E1 EL) in ROOM. exact ROOM.
        -- destruct (E2 NL) as [_ ER]. rewrite ER in ROOM. cbn [fst] in ROOM. rewrite dparams_strmB in ROOM. exact ROOM.
    + rewrite (EBAD NV) in ROOM. exact ROOM. }

  pose proof DR as [(zp1 & zp2 & zp3 & zresv & ZS0) ST0'].
  refine (KQPB_close RT AF PMc MST T Σ _ c _ Hc). unfold entry_st.
  eapply evt_cut.
  { exact (dpA_frontw2 RT AF Σ L lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL LOW LV m d level strategy
             ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (fcv fc) zp1 zp2 zp3 zresv
             ST0 MI0 ART0 LIBm ST0' ZS0 ZSH HST RLI RSI RLV RSG RLF). }
  intros ms (m1 & j0 & PST & MU1 & WM1 & MI1 & STK1 & FR1).
  destruct (SINVP_entry RT AF Σ L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m DEPTHk G_LOS G_SPH LAY BEL IO ALs d m1 j0
              ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zq1 & zq2 & zq3 & zqv & SINV).
  destruct PST as [[NV (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->)]
                  |[HV (y5 & y13 & y14 & y15 & y16 & y17 & ->)]].
  - (* Z_STREAM_ERROR *)
    apply evt_done. intros c' Hc'.
    exact (KX Σ 0 d (-2) (EBAD NV) (WP0 d eq_refl) x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
  - rewrite dpf_same.
    destruct (PV HV) as [PFL PNF]. pose proof HV as HV'. unfold dp_valid, Z_FIXED in HV'.
    destruct (dparams_flushes d (dp_level level) strategy) eqn:EF; cbv iota.
    + (* deflate(strm, Z_BLOCK) first *)
      apply evt_done. intros c' Hc'.
      destruct (PFL eq_refl) as (PG & RAI1 & RSS1 & RLA1 & RBS1 & OLE1 & RRC & EM2 & EM5 & LVP).
      assert (FE : dparams_forced d level strategy = defl_forced_core d 5) by (rewrite (dpf_okB d level strategy DSC HV), EF; reflexivity).
      assert (KB : 0 + za_wpost d (fst (deflate_core d 5)) (defl_forced_core d 5) <= za_wpost d (fst (deflate_core d 5)) (dparams_forced d level strategy))
        by (rewrite FE; lia).
      assert (PF : SKPfl RT Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m T Σ 0 (dp_level level) strategy d).
      { apply (glue_flush RT AF HDEFL Σ PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTHk G_LOS G_SPH LAY BEL IO ALs INO ONO
                 T Σ 0 (dp_level level) strategy d ltac:(lia) ltac:(lia) PG AVN SYE RLA SN0 MA0).
        - unfold DAB_ParStmt.ZA_DPARAMS_COSTG in CRED. rewrite FE in CRED. exact CRED.
        - eapply Nat.le_trans; [exact OLE1| exact ROOM].
        - cbv zeta. split; [exact RAI1|]. split; [exact RSS1|]. split; [exact RLA1|]. split; [exact RBS1| exact RRC].
        - intros Σ' E. exact (KX Σ' _ _ _ (EM2 E) KB).
        - intros Σ' NE HC. exact (KX Σ' _ _ _ (EM5 NE HC) KB).
        - intros Σ' NE A0 S0. exact (KLV Σ' _ (dp_level level) _ ltac:(lia) ltac:(lia) KB (LVP NE A0 S0)). }
      exact (PF ra y5 t1 t2 y13 y14 y15 y16 y17 s3 s9 s10 s11 t3 t4 t5 t6 F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
    + (* no flush: the level change *)
      apply evt_done. intros c' Hc'.
      exact (KLV Σ 0 (dp_level level) d ltac:(lia) ltac:(lia) (WP0 d eq_refl) (PNF eq_refl)
                ra y5 t1 t2 (wz (dl_S L)) y13 y14 y15 y16 y17 s3 s9 s10 s11 t3 t4 t5 t6 F fc m1 j0 zq1 zq2 zq3 zqv c' SINV Hc').
Qed.
End THM.
