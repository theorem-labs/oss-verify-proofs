(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_slow_kit Zl_dparams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Zg_defl_ifaceA Zg_defl_iface2A Z_slowA_defs Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zl_defl_ifaceA Zl_dparamsA_kit Zl_dparamsA_kit2 Zl_dparamsA_epi Zl_dparamsA_tbl Zl_dparamsA_lv2 Zl_dparamsA_front Zl_dparamsA_flush.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4 DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflateParams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DAB_ParTop () := KReplay.lz_vm "#$pCI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00!vVpB6ZA_env5denvA00C!t'oA7ZG_drep4DREP!t%pB7Z_dimgA3haI!t$o3Lib6ImageA5bsegs!wU25Logic3and!vK{3dzsC!|&}7ds_strm!u3zDST!v5{in!z\zdout!|dpP:Z_slow_kit3Box!~345Peano2le00C!~o<lengthI!#4G<Z!zAr!y?1:cs_out_rev!|os5Frame5munchK!#5E@2!#5e<prod!#7_-!sF81!t-B1!uRzwmono!t&s3Mem7mem_in!wZz3stkC56Stdlib6ZArith6BinInt1Z3add!#;n=Z03!#;IF!w8t4Step8rw_cell!#69pB?Zl_dparamsA_kit4FRMP!#8a72ex!}Er!tK45SINVP!wH@!v{p1B8RT_iface3ART!y-<2le!yJ=sub!tbz6rt_sp0!t+z9STACK_WIN!w7@2!tMz:U!tN%TO!z,;q00!w<<6modulo!tjz7rt_ceilC4!tM&5Lists4List2I!#=<y7dchunks!uJ~live!t,q6Z!}o%shome!zg{rt_frame!v9qP6Z!#AT%l_S!v4x3zs!#><<3nat!#Mi-!sE71!#Ar13Nat3addI!s\@!#37q:Zlib!wP&ZA_FRAMES!~s{!t+%_MAX!wXrL_libA5LIB_A!}vy<dlayA_ranges!#9A=t!{+x5dl_A!tE=3pow!tF}!t%~p!t%}h!t%}b!yyy6di_top!t'y:dlay_below!y]=mul!#6%w:shad!|J%!#<c'9micromega;ZifyClasses7rew_iff!#>Y<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_l!t\C6mkapp2!sn+5!sm$8PeanoNa!#7W'!t6>7inj_!#K>/!#A;11!sc>9is_nonneg!tv69SatDivModCZ_mod!sP&!sW'!v^;>pow_po!t#'!#B{74True!#B}=:pow!sf9!#:J+:comparison!sp>7!sL%eI!uV5:ZM!wY,!s\$!zL$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#=_<4uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#AU<!v>%!uvG3!t5E3!u#I!spF7!u#<!#it&2!y$<8B!u%&!sH6!{Q-CZ!sT$Checker_sou!y]?bool!#\1>!sF$1!t@A=!t@0!sR6!|M&4find!#::p6Shadow3SHB!t#x4shad!#E@rayout@K_HIGH_SHADOW_hi!#=Kx5io_!#_mp1Z6ZIface7z!#ev$!#A\{NO!w@q>Zl_defl!#Ji$A@ZA_DPARAMS_STACK!#@Gw<ART_of_munch!t0ywclient_cons!#>d8or01I!s@;!#\-z=!te&static!t3z7in!#W\u!#VY+in_ffra!#Wb{@!t/+_shadowK!#6i?!#@V/2!#:5C5Psatz06!sOK2!tLN!#<J6!#A^+3!sD@1!{ox;!{o'nil!#6Lx=zs_call!#k/$!#H`9x!#q%3!#{y,!upr!#Yr,7za_s!zg}:rt_pres_f!#PmpB<Z!#7;,6slow_W!u:z6rt_vsh!#32zrt_credit!#D6D4K!{gt!$-B+1!#MC<div_modC!z^8not!#U/<div!sC<=mod_pos_bound!sMAneg!sM25!v?$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4eM3!#5bJ4!x4>3Pol!#J{G7!#JXH!#MKE5!#=V75False!#=Yr!#6N%9zsh!#@F%!tm5!#X3-;!#Yi%_rev!sQB9and_morp!szC8or!sN'!un68!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#[SDapp!x^F6!sJF!$&Oy=disjoint_fromC!#3fv>LIB_A!#FLy!#BR/!#jC%!#;rpD_lib!#8W$LIB_FP!vCx<!t&%!#c2%!vAy8SEGTOP!#nhp!ya,7outsid!u4{7a!#C-$C!$E'?;bv_unsignedK!#aZF2K!#bh<!}&t9LiaTuning9zify_done!#EJx9DST!sM%!t-y?ag_blocks!~4u!$3c'>!$3c&!#>:%!zusCells:!t0%size!$>R;3appI!tLx4cell00K!t'~1!|@A7Z_to_b!$:wo!#Z/0!$JGo!$Ad5next_in!vb~!$3uq!u91;cs_avail!u:~ell05!u:~;cs_total_!$JLq!t51<!vI+out!t6~<!uE+!t6s!$6V+msg_ptr!u<~6cs_msg!u6y:di_zc!sG$!#:`y!t/$f!#:`r!xW5data_typ!t6~e8cs_adle!x]qA8ZG_dview!#;p+!sS$!#Ll8eq_ind_!tR{8!sJ$_iv!tL86!tL%!uv{!tJ'!#K&u!{Y-out!w#&!t/o!$W]-5unbox!vD{bytes_a!u;x!#>0%3zb8!$/k<eq_dec!#W;16Specif7sum!#yO$!tgo!$Tn&2wa!y+y;d!sc$ll_ofI!t0x8!t0'!$d%z6io_l!$<xzapar!#<2y8sh_!t,u!u0':zb8_!#zK$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** Model facts over [DAB_ParStmt]'s definitions (the projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParTop.v proofs, unchanged) *)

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

(** ** After the prologue: the frame written, nothing else (the entry lemma of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParKit.v, on bsegs and 112) *)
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
  ltac2:(KReplay.run1z (kr_t_DAB_ParTop ()) [] "#+Idp%1p%2p%3p%4p%5p%6p%7p'2p'3p'4g0000g001[S10g002>S11g002\S12Q!s%1g003AS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g003fQ10Q11Q15!sE%:O1S1;pB1!t?%4HS1<Q!s<%=g004hS1>p,2RTp,3Σ0p,2mep,1Lp,3sp_p,2loO6S1?g006Eg007`S1@g009:S1A!sT+f3O5g00:WS1Bg00;2S1CQ1@Q!sI-g00<LS1Df4O1!sS$=oS1E!sK2f4!sA$?IS1F!s>/p,3inpO4S1Gg00@cS1H!sE15rest0Q1Df6!t,&B>S1Ig00C]S1Jg00D7S1Kg00DWS!t[$E5S1MQ1Df7O1O1O2Q1KQ1:!sp'O2S1NO2O1g00F[S1Og00H7S1Pg00HWS1QQ1LQ1LO2S1Rg00I7!s6%!vN$!vY%O4g00IWS1SQ1RO1S1TO3S1U!u&$f7O3g00J7S1V!u>'f8!s:$KSS1WQ1Af9O2g00LoS1XQ1Af:!t%$g00NIS1Y!t1%g00NfS1Z!yD2ODS1[Q1[Q!yJ'\O1S1]!u]$1S1^O1S1_O2S1`!tr$OiS1aQ1Af;Q1`g00QGS1bp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:O>!t/$RjS1cQ1=!s%$!s/89Q!z{$SDS1d!zK0!xh'!w]'!v~-!tpf!yV&3Σ0g00ThS1efAf@f?f3f2f1f0ONi205zresvpB0120O2i213zp3!s5$1O2i223zp2!s5$2O2i233zp1!s5$3O2!},%!s+Mf0Q!|F4!{:+Q!|<57O5Q1GQ!{s=9!s_%IQ1J!{F$LQ!{Z%:!{Z'!{J$Q1OQ!zX':O3Q!zS-;O3Q!zN%<O2Q!zI%=!wL$Q1`O4Q!yP%>Q1`Q!yKi=O>O4f=Q1?Q!#4GCQ!ymFQ!yh~!yh@Q1efFfEfD!yc,!yZ'!yS'!yL'!yE'f0g00UFS1f!uo3!wL'!s3%!wO&!t;&!#3x0VaS1gg00W=S1hg00WZ!sr-O2S1ig00Y8O2!#8%$2Q1gQ!#3V,ZYS1jQ16O1S1kO2g00[7S1l!s0$\YS1mQ1Lg00]3S1n!s[%Q1kO2S1oQ1!tt$g!sq+]S!tH2pO2Q1Rg00_2S1qQ1R!uf$_IS1rp,1LO1O3Q!s>%1g00`g!se2sO3!|4%i241cpB1124g00bFQ1sg00ca!sV2tQ!s~'g00eBS1u!t4&4g00f\!v_'Q!s>'g00h5S1vQ!s%Ig00hTS1w!#6S$xO1S1yO1S1zO1S1{O1S1|!sA%}O1S1~!#6|$!s8$20O4Q1Jg00i3!}L$Q!vs%iJS21O2S22Q1tO2S23g00iiS24O2S25g00kLS26O2S27g00ln!x|%1g00nIQ1@!{C&LAYO3Q1BQ1Bg00olS28Q1eg010HS29!uz&2!sG$m!~p$nQ!s='!x:%2:!x:'Q1Y!sB-j!#@#0[!s+1[!s2'!#9k$2;O1S2<O1S2=!ur,!uz,>O2S2?g011cS2@!t''!sb&A!s6$[Q2=O1S2BO1S2CO2S2DO2O2S2EO2S2F!uY%Q!uT'2@S2G!uT9G!uT0H!uT0G!uT:!s%57!u5/I!s,%J!s,%KO1S2LO1S2MO2S2NQ!tx'OO2S2P!tx23[S2Q!tx9Q!tx0R!tx0!sB'2MO2!t/+SO2S2T!t/256S2U!t/9U!t/0V!t/0U!t/7WO2S2X!t/26QS2Y!t/9Y!t/0Z!t/0Y!t/-S2[!t2+\O2S2]!t/+!}H+O2S2^!t,0!s@'!wu$5O1S2_O2S2`!t5$S2a!sS$!t;$!sP0^O1S2bO2S2c!tC$Q1gg017lS2dQ1@O1!t@0e!tc%fO2S2gO2S2hO2S2iO2S2jO2S2k!ui%2FQ2k!#9x~!#9xg_f^f]!#9xN!uN'BQ2PQ2j!uW~!uWicfbfa!uWQ!uN%BQ2TQ2i!uW~!uWigfffe!uWQ!uN%BQ2XQ2h!uW~!uWikfjfi!uWQ!uN%BQ2]Q2g!uW~!uWiofnfm!uWQ]Q2gp,3BELg019I!u#%!#Co+!#=u$gQ2M!#CL%S2l!s9'?!s9+m!s9'N!s9+n!#5w+!#9F&g01:jS2oQ!#<d$!#:j$pO2S2qO2S2r!sb+s!sb-!#8y'!sJ$t!sJ+u!tA'[!s9+v!s9'c!s9+wQ1g!uE/2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!xR~!xRitfsfr!xRQlQ2~!{'$mQ2}!uW~!uWixfwfv!uWQ!uN%BQ2nQ2|!uW~!uWi|f{fz!uWQ!uN%BQ2sQ2{!uW~!uWhp+01Ap+01@f~!u]Q!uT%BQ2uQ2z!u]~!u]lEp+01Dp+01C!u`Q!uW%BQ2vQ2y!u`~!u`lIp+01Hp+01G!u`Q!uW%BQ2wQ2x!u`~!u`lMp+01Lp+01K!u`QwQ2xg01;G!#U?,1<gS30Q27!#:n$g01=NS31Q23O1S32Q31Q24O1O2S33!s3$6!s3%4g01=nS35Q21Q1LQ1JQ31!#Jk$>SQ25Q33g01?5S36Q21!s%&1L!s%%g01?[Q31!s%&!tE$@;Q23Q32g01@^S37Q1LQ32O2Q24!tS'Q!s<&!ta'OBQ26!tc'!sC-!tq$O<S38fcO4Q!tz$A8S39!uL&:!ub$e!t,$S3;Q39!sh%!s<&!u[,<!sA$4!sA0!v'&=g01A]S3>!#PW13?!sR&!#Q,-!s7$!sE%@!sE'VO2S3A!#cy-S3Bg01BNS3CQ2AQ2CO2S3D!#Oo%2AO2S3E!sd'CO2!s?'DO!#e3%S3F!s/'G!sN'!s\$Hg01C6S3Ig01CRS3J!t,%f1O3pB0000i252Ha!yA$5S3KQ3HQ3I!si'DO2S3L!tw+!sI$MQ3>p!#^2,3N!sT%!s:%O2Q!u^+1oO2S3O!u^1PQ3>!#U813Q!t>'!#Uf+!vK,RO2S3R!sk1S!sk$!#ZM/3T!sW'9!sk6:O2S3U!sk1V!sk$!#Xd/3W!sW'G!sk6HO2S3X!sk1YQ3>!#Sl+2_O2S3Z!uv'!#SU+3[!sk'_!y'+2`O2S3\!sv1]!tc$!#V=/3^!sW'Y!tc6ZO2S3_!sk1`f7Q37g01D6S3ag01D\S3b!y''O2Q3EeS3cO1S3dQ3Fp-0p-0!}U$Sg01E=S3eO1Q1<Q3eO1g01EiS3fQ1Lf!uA$gg01FGS3hQ!#3M%FeS3ig01GIS3j!s;'H4S3kg01HSS3lQ3lg01I3S3mg01ISS3nQ!sQ&Q3kQ!sG$Q!sB$J7S3o!sB;[S3p!#3I$KFS3q!u$$eO2S3rg01KiS3sg01LPS3t!sA$3O2S3uO4g01M3S3vO7S3wQ!tI<MSS3x!sB7f3O6S3y!s`:Q!t~9Q!ty'N7S3zQ1LQ3uQ!u&%2bO2S3{O3S3|g01NZS3}g01OAS3~!sO$!sL%AO2S40Q11Q2BO1O3S41O4Q!u=$42Q!ty:4O6S43O7O7O7g01OdS44Q3lO1!u4WQ3rQ3}Q3u!tF+5!sVBuQ3sQ!tv+O7O8g01PF!sY,mO2S46g01Phf0f2!ze%QZS47g01R:S48O2Q1mQ!s6%Zf0f2O2Q48O3dg01SF!xb%f1O3O4S49i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#tH$9i2:4__!#tV%:i2;4__!#ts%;!{z-!#_v%f0O2S4:Q1Bf1!#Oj'f0!x<%4;!#6'$4<f2O!s$$!sI'e!|C$4=Q28f1!#`z%!#6O,9!s+$:!s+$;f0Q2eQ2a!#3@'f\O4i2<7__arith!u;$<i2=7__sat19!s7$=i2>!s7&2!s7$>i2?!s7&3!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D!s7&8!s7$D!tK'E!s=%20!s7$Ei2F5cstr1!s5$Fi2G!s5$!sD%Gi2H4cstr!s4$Hi2I4FRS!sB%I!vS'g01Seg01U!#6X+O1S4>!#;>$4>g01VXO2O2g01X>!#la%g01YZQ!#Bn&O2S4?Q31Q1NO1S4@!#Bv0IOO7Q!#fG,[7S4A!#7R'4B!x&+Q4@O2S4C!x[%Q!sK'!s=&D!#Ty%O2S4EO2S4Fp,2LO!sS%!sB$g01\RO2!#;a&g01^@!#Dn%2AF!#Ds&2mep+01N!#yt$lofpfmp+01Cp+01Bg01_b!u6-Q1TQ1sQ1!#Vm$!z`&!#VH%f0!vB$f0!t@'!tB$aD!sI/1!sI%1Q1l!u1%Gg01a^S4Hg01b8f1O1Q!s2$c]Q1s!sU$!s5$e<Q1tf1!sx$f]!s2&!{R&!#Dt$34Q38fhO4!s0$:Q!#B=,!#B,,3=Q39!w^&IQ4CQ3?Q3BQ3DQ3GQ3KQ3MQ3NQ3PQ3QQ3SQ3TQ3VQ3WQ3YQ3ZQ3]Q3^Q3`Q!#:X,!s%/Q!#E>&!s%7PQ3eg01hES4Jg01i1S4K!#7K$iZS4!sJ%}O2Q!s<$Q!s7&vQ1w!y-%M!s9'wO2O3S4NO3S4Og01jCS4PO2Q1SQ3e!#7Q$Q!#<,,joS4R!sx$!s+$!#<9$3O2S4Sf2g01kMS4TQ!z<$4f1Q!sR/!sX/8O2S4Uf4Q!sS,9!sA&6O2O4S4Vf9!s^69O2f5!s[,S4W!s^+7O2S4XO4O4O4Q!#=g%Q3i!#808!#96VuQ3}Q!#<}%!#u/%2S4Y!#9F'Z!sfA4YQ3s!sf'4O2S4[!#9Q'Q!#:w'!t~nr!t>-!#wq$4O1S4\O1O2!u'+]!#<k:;O6S4^!ti~!ti-5!ta0_!ta;<O6S4`!ta~!ta-\O1S4a!td-b!td;=O6S4c!td~!td-2!$7j,4dO1S4e!tq-f!tq;>O6S4g!tq~!tq&2<!t\-h!t\;?O6S4i!t\~!t\&4\!t\+!tY;@O6S4j!tYF!tB@z!t<$[!#Fj%1kO2S4kO3Q3}!s9'!$#pC!s%a2L!$&l2!s$SS4lO2S4m!vN'!#H7A!#5BH!su+O7O8!s$1Q46Q4!#Cy$!#C&$!#Bw$8!#FK&J4__x!#F=$Ji2K4__x!$<O$Ki2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x6!s4$Ni2O4__x7!s4$Oi2P4__x!t0%Pi2Q4__x9!s4$Q!#G[$!#GS$i2R4__!$=e%Ri2S4__p!t<%Si2T4__p!t<%Ti2U4__p!t<%U!#=UQBQ1gf0!#Gv$nQ28f1!#H;$S4o!#Ht+9O2S4pf:!#D{$4p!$<`$!s0$>!s0+@!s0+B!s0+!$%G$Q1Yf9!zN$Q4l!#Eg&f8f9!#Al$9!s<$O!$?yS!#Ib,J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!#J:-!s+$R!s+$S!s+$T!s+$Uf0Q2EQ2OQ2SQ2WQ2\Q2f!#W7,!$,C'!#tZ'!$/g'!#XH&!#Y#&!#Db$fA!#DU$@fbfcfgfkfofsf~OG!z'$<!#Ik$!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!sV-Ei2V5cstr!#Kl$V!s+$F!s+$!t'%H!s+$IQ4GeO3i2W2Hx!y>$Wi2X1!s1%Xg01kk!#F~,O3O8O<Q!$>&0+01NO3!#fNHa!$:`51mLS4q!#Jw%Q!#jb$TO1!#eH'7O4i2Y4!$FO'YO2i2Z2!{g&ZO2i2[2!#PX%[O2i2\2!#Pt%\!#h3~!#h3jU!uf$p+01S!#h3Lp+01I!w3UQ!w-3V!w-1!v~'!vx'!vr'!t5cWO1f4!t5C!ws~!wslYp+01X!uI$!#m$O!vX\YO1f6!vX=!s|ZZO1f7f3!s|9!wN~!wNl]p+01\p+01[!wNW!vGL\O1f9f5!vG3!skQ]O1f:!x4$!sk-!w+~!w+lap+01`p+01_!w+Q!v6I_O1f<f8f4!v6%g01o0S4r!v5~!v5idp+01cp+01b!v5Kf=Q!uO9!uF~!uFL!uA%!x_$f@!uFAf9!u>1!u5~!u5Lb!zi,f?f;!u57f5!u,$!|b~!|bX>!~u$!t|+f1g01oJS4sg01oe!tu0!sh&O4Q1B!$\S1+01_!|d%`!#C'$6S4tQ1Bg021F!#CC&3sp_g022h!uh%!ub4O4S4u!t|%!}P$6S4!$;K$!$_='!s>%3S4w!s>$!~>$+01_!$_,kp+01^O>O4S4x!t1$!$aq&!uW'!vX$O5S4y!tP3!#3h:`O1f=!#7g$O7S4zO4S4{!sc$H!t#0!v-&!s\,O5S4|!sO$!$be2!sG'!$bh&S4}O1S4~Q!$lk$!sy,3!$lk$50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2Q4sQ1mQ1<!$k?$58!x#$s!$Al%!s?$22O1S59Q1tQ1tO3S5:!sB'LQ1iQ1iO3S5;!s:'=g024J!y>-O2S5<Q5<O3S5=Q1gQ1hg025h!sI2>Q1eO2Q5>O2S5?O2S5@O2S5AO2Q37Q!tf$!t|%5:Q5A!s:$9Q1t!s:&;Q5@!$+N%1i!s:&=Q5?!s:$=Q5<!#i51wO4S5B!#i8B!#i0c!t^$!#gU$!#gP&Q3g!#eZ+!#yJ?27IS5CQ!#e7%r!#Y,%!#wL&!#U~@!tG$gQ1hf!}t$2f0O2!#QT$f0Q5>O!#qm$!#ON_!s+$!#OE;!#h<$O4Q4sQ4tQ57g027l!#3E>f@p+01Rp+01Qf~Q!wd~!wdK!#^0[3uQ!#]}&!#{l'!#\#+!sfF!$#001_O2S5DO3S5E!t#,!#\1'8!xyIYf0!#X@$2!#XR'Q1Yf1!t,&F!#X]+!#Ws-!#sk&p,3SPHO!#U'$!yN~!tg'`!t]%1lO2eg029IS5G!s<'g029jS5H!#42&k!$]h$5IO1S5J!s<'`Q1YQ2oQ1kg02:CS5K!sf'S5LO2Q1n!s6,MO2!$jO&g02:`S5N!tQ+!$_M%!sN$OQ!#y&'5M!sB%5M!sB$!vT'g02;GS5P!se0!to$2S5QQ!#]W%k!se%1g!se$e!se1nS5R!se+5I!uF&5L!u\$!sM+<TS5S!sM6MQ1`!sM'!s[$!s:%LQ5G!x8%!uA&TQ!vI'!s='!vL&Q5K!sO0UO2Q1o!v?,S5VQ5N!sI-Q!v5%3O!uQ$o!v,&S5W!tS'P!sS0!u{-1!$pb&o!u{0Q5R!sX0!uR+U!uy-Q5S!sK81!#??&!sN+U!s=%Q1Lf5Q37Q3aQ!$5=$!tw%Q5OeS5XO!$'u'!$+2$5YQ28!|A&O2f=Q!sI18!#a`$8!sk'1!#y{72=:S5Z!#y`$g02=fS5[!s1%>O!sM$Z!#v+&5\!#ym&{O2O3!#z;0yO2S5]!s:1xO2S5^Q!sv$Q5\Q4MO3!s$%Q!t@'!sQ'|!#{3'!sT+5]!t2+5^!sb+Q4JQ4NQ4P!#~/%!#{0'!#5u'!#yn44O2f2!#yn,5_!#z{'!sG%5O2f3!sG,!#yyE!s=8g02?0S5`!#7:T4kg02?TS5aQ3r!#63&6S5b!#79I!#sj'!wp&cQ5a!#7I$g02@;S5d!t4%!#rI&;O2S5eO3Q4YO3!#7K,!#r2W!$6JIk!#{wL!s=9!v+Lz!yJ$cQ5DO3!v#+Q!uz+4[O3Q3u!uoO!#p=A!w}/!trJu!s[0S5f!#pkH!s+$J!s+$K!s+$L!s+$MQ!~;25Ig02@^S5g!#5h&h!#4'$f3!#6D'!{]$2!#64+Q1BQ!$8,&!#3~&!s\&Q1Yf5Q1_O2!sd,6O2f3!sd/!t,$4!#;/%iQ5i!#n61!#nBIf0f4f;!#5x$f3f:f9f1f@p,2ALO!v6%<i2]2H!$6j$]i2^2H!$8J$^i2_2!$7F%_i2`2q!s2%`i2a2H!$8;$ai2b2H!vr%bi2c2H!w+%c!sh'd2H!$9Q$di2e1!$8,$ei2f1q!s1$fi2g2H!$:+$gi2h2H!#?V$hi2i2H!#F2$i!th'j1!#>q$j!#DY~!#DY/!#D\4!#5>-2O2S5jf1!#5b-k!#5BB4Z!{9I5EQ3}Q!$/y'!{0I!u'&4nQ1gQ5Ff!$?:6Jf0Q1p!#Cj%+01LO!wE%!#Ci}fzfyg02A;Q1A!%5a&!#SV120fxp+01Tg02BZ!|J$H!$<L&>Q31Q20O1S5lO2S5m!#V{$2S5n!%/x'Q4>O2S5!s<$pQ3!$>r%!sj/1jQ1]O1S5qO2S5!$l#'5sQ!s\%t!s\$g02CEQ!si$Q!s9$g02CnQ5nQ5oQ!sR$Q35!y2'gQ1Lf0!wA$X!s4%!#8q$DVS5uQ1gf1f0O2O1i2k1y!sM$k!sS&5mQ5rQ36!#3o2!~z$!s|0!s19Y!sS&37!t@%E4!tK+EWQ1Y!tH&4O2i2l1m!s]$li2m1n!s1$mQ4>!vv$7!yE$>O2Q5lQ5qg02F;!$Z4-!$Z+&!tT82!$YW+f0O!#`H&XQ20Q5q!sA&5qO2O<OB!#[G%2lo!s?%!wE&O<Q5uQ5oO1O6Q5uQ3I!s0%!~>~!~>&!$$24!$$8D!$=T+!$<{5!s+&Xf9!$<w/4WO4f2Q4V!$=Z$SO4S5v!#Q$e4Y!#PC&{!s/'!$0-&2IO1S5wO2!$P@&MO2S5xO3O3S5y!#P[$5c!#<O3!#@4P^!#@4F!$1iY[!s%Q!%3-$!s$_S5z!$56'!$9t~!$9t%!$3o$;O1S5{!$=E,Q4`O7S5|!tN~!tN'!$@H/Q4cO7S5}!tF~!tF%6!tA-gO7S5~!tA~!tA%]!tA-iO7S60!v|~!v|+dO1S6!w#/jO7S62!tI~!tI$5{!$=<CAO6S63O7S64!#Hu_!$<{q!~;;!~kF4a!~2:65!s?9!s$OS66O2S67!#Bj/!vW,!wv8g02F`S68!vsV!#a<05qO2!#a1%Y!xEBBO6S69O7g02GD!sH7O5S6:!$>z4!#M7Z!s+$!#sS$O!s+$P!s+$!$></!s+$R!s+$S!s+$T!s+$Ui2n4__p!$?2$ni2o4__p!t>%o!#=+V!#cq$1Q1YQ2bQ1YQ5wQ2MO2O2S6;O2S6<f!$_^$f:!#NL$5z!#X:$!$>Y&:O2S6=f<O2S6>Q1BQ6=f>O2S6?!s3&@O2S6@!s3&BO2S6A!s3&DO2S6B!s3&FO2S6CQ1gQ66f9!#EX0f9!x=$f:O2fIO2Q3IO!$>kV!$>q~U!s+$n!s+$of0Q5o!$?$6g!#=eV!}AG!#E]$!$@0]!#E4$4>fQfSfqfrfvfzf~p+01Cp,3LOSOJ!{A$!#oj~4g02GhS6DQ1UQ4>Q5lO3eO9fwg02IL!#Lg-Ufvp+01T!#I'$K0g02LQf0O2g02N1!#I6$!#b[%2M!$`''g02OS!$_A3zO4S6E!#GY~!#GY[1PQ3eQ4J!#b~0~O2S6FQ4NO3Q!$^`0!#H/'!#GKE!#EpX!$\&%!#:^O!#:--!%TD&6!{8D!s$'S6G!#E4N!#8pG!#I>S!#E,D!#D/D!#C6D!#B=D!#A<D!#@$a!#=C$!#{|,!#=C?Q!#h-:!$T[;69O7O6Q!#<<~!#<<N!s+$!#U+$!#<+XBf9!#;]$!zd$2Q1gQ6<f3O2Q6>Q6?Q6@Q6AQ6BQ!#:y'8!#4H%BQ1gf9!#:q'!#dK&!#:z~!#:zj28fB!#s<%2!#;+82M!$UZ$!$S8]!#XC$f@fTftfufyf}p+01Bp+01F!#:0~!#:0-g02Q3S6HQ1Uf2O2ei2p2Rx!sB$p!yK$W!s+$XO6OBQ4sQ4vQ56Q19g02RQ!$791T0S6IQ18!#\I$Q6HQ4uQ!s8%1O2!$OQ$Wf2Q!#:%~`Q5G!%/-16J!#zw'!s@-!#zz+!sU1O2Q2Z!#zz,6KQ5N!sI/!#y#$g02TZO2S6LQ5OeS6MO3S6NQ1BQ3_Q28Q2Z!#{<&6Og02U@S6Pg02U\S6Q!tn3ReS6SQ6RQ5!%;l+!%21$6TQ!$$c'2_Q1eO3O1!#m:&u!uA02_Q5K!se1O2Q2`!uA/UQ5N!sI/Q6L!%7x&_O2eO3S6V!u9$\!u9$`!sl&S6WQ6PQ6Q!tl3XeS6YQ6X!w:$!%5#/6Z!w:-G!w:7G!w:2H!tw/[!w:$!sI,Q!v~%\!tk$X!tk$H!v~+]!tk&!tP2^eS6_Q6^!tk$!%7Y/6`!tk-9!tk79!tk2:!tk/a!tk$9!tk3b!tk$U!tk$:!tk+c!tk'!tP1deS6eQ6d!tk$!%:3/6f!tk-Q!tk7Q!tk2R!tk/g!tk$Q!tk3h!tk$R!tk$R!tk+i!tk'!tP1jeS6kQ6jQ5TQ!$'a0!st&lQ5!y$&!$+F-6meS6nQ6m!uK$!%@0/6o!uK-U!uK7U!uK2V!uK/p!uK$U!uK3q!uK$A!uK$V!uK+r!uK'!tP1seS6tQ6sf0Q3IQ3HfM!$g9$i2q1!%?m$qS6uQ3HQ3!#9E$qS6vfNQ3cO1S6w!#F]$!#;],!#rV7!#rL$SO4S6x!#EuY!#?VS!#FKE!#D3'O7O6S6y!#U|:5O6S6z!#AJD6y!#@m%!#@]Q:!va1BQ4o!#>T'f3!#>t-1f!xt$8f!#{;$!#>{:!#>K6:f0Q1BQ5H!#M4%!#4b'!#:$$YO2S6{!$6E$6{Q2cO2!&&c$!sY-!}c+!sO/?!sO7G!sO6N!sO7Q!sO6r!sO7U!sO6t!sO7Y!sO6[!sO6!%3C'!sO-4D!sO&3IO2!s$/!~-&6{!#@%$WO!#~%$!#?g-Di2r2z!%8b$r!t8/!#Sf$!w+%UO2S6|!t>&|!#B$&!tA+ei2s3H!%9>%si2t3H!%8+%ti2u3H!%8J%ui2v3H!%8h%vi2w3H!%9-%wi2x3H!%9L%xi2y3H!%9j%yi2z3H!%:0%zi2{3H1!#~f${i2|3H1!$$3$|i2}2H!tO%}!s+$a!s+$b!s+$!$$,%!s+$d!s+$g!s+$!ul%!$#W%!s+$j!s+$!$@Ar6HQ1U!vi&!w^$eO2i2~2Ho!|V$~!s+$!$uq$qQ4veQ4sQ4wQ55p+01S!s4$xQ54p+01P!s4$yQ53g02W@!&42-!$QD/p+01Xg02X`!sI$U!sI2,3LAY!#W7$!#v{~!#v{+!#6f9!$%wD!#dpN2>!#dp3S6}!#5UC!#f986}Q43O7!#5qR!#5k-!%Ca&>O2f1!#aW11!s=%2!$1~$!#5^>:f0!$%-+!%QM+!}V%!s6'fiO!|L%!$HI~!#]~$!#6M'2>O3e!yV~!yV~!yV35x!yN4~!yN[~!yNYS70!yQ6M!yQ9M!yQJS71!yT0G!yT2!s6&fe!yT~!yT2!#SD'M!yT~!yT~!yT7!$@k$0!#45&pO2O3!yg372!ygZ72!yg[3!yg6q!yg9q!ygL4!yg0Q!yg2!s6&fa!yg~!yg2!#Z6'q!yg~!yg/Q73Q!u}2U!u}2!s6&f]!u}~!u}2U!u}~!u}:0Q!#3e1Y!u}2!s6&fY!u}~!u}2!&:u,3eO<O8Q4sQ4{Q52g02ZF!$xK5zf0O5Q1BQ!%e4%!&:M,31g02[jS75Q4zO1O1O2Q2@!&'c%17O1S76O2S77O2!$hU$!%_}%!#Rz%31Q75g02]Kg02]hS78Q1PQ78g02_ES79g02`bS7:Q18Q1Yg02aHS7;!tJ%g02bc!$lE%!$%%$!#J&%!sg&dIS7<Q!sb$g02ef!sQ2!sO,gMS7=Q1z!%:V$PQ78Q79!s_+hj!s_9!sJ+Q!%WW-31!$n02!s]+!tm/Q!th-jQ!t/;!tc$:!tc7l9!sZ5SQ78O1!$Wi&!$Wq'!sb4maQ1@g02o?!v[;!uQ,!#B'+!sB4g030aQ1@!sC;2B!sC;!$]@$!v$533b!v$@6!v$635J!we<f!v5>!s$$1O1Q2bO3e!zL/!$t83aO1!$x=%2O7!sZ+S7>eQ7>g036n!#K#-a!$u%<bO1f?f;f7f3O7S7?f2g038TS7@!{|%Q1Lg0392S7A!#cs/!s2'f0O2S7B!t9+bO4i301zpB0130g03:R!u<,7?O1O1S7C!zK$!}q'7BQ!}A%!sZ%f1Q2bf0O6!sH,2c!sH&g03:nS7D!#M1-b!#d?,cp+01W!#iR2!v^6eO1fB!v`%O!~o$EO1S7FQ1gQ!%x=$7EO1O2S7G!#7-dCQ2AQ!#3x$HQ!%wp'76O!$hS&77!#=P&S7I!s/'J!%w3%!%w[$76!%w[+!#Q-$S7!%wU077O2S7!%wU07M!#8T4f4!#_4$7NQ7If:!s3&O!#BP,!$pIT!$:p9wQ3y!#]^,45!#A>G:S7P!%kD+4:!%bc$=!#@i3:S7Qf0!%Fo-fx!$RD&i31!%hf%1pB2131!#:B,!#:`W31i32!sy&2!s7$2i335cstr!tA$3!tG%!#;-=!zQ-7FQ!ynf7HQ7JQ7KQ!xT7Q!xM$Q!xF'!#yX,!xLl!%ui;43!s@<2Q6z!%tM$!#G|+!#Hz?|Q3}Q!%uo$40Q18O3S7R!#dv&!ydH!s+$!#}/&!v$0!%r%$f!#G{$<!#ci$O2!#H'+bO2S7S!}T-!z;/!s+$!#zg%!%qp'2^!zJ/!#`D,!z?g!s+$!z:%!z'~!z'fQ!#Nux|!$B}NQ!$Bx_!%&}%|!$ih$!$B{1!#\Md4;!#O251hQ7S!#}9$!#\MS!z3'!#I8&!zC+\!#I8-!zC~!zC8DQ1U!#>r,hQ2c!tx-O3eO9i342Z!tA$34Q7Cf0O6O7i352EZ!s;$5!sA&4sQ4|Q51g03<T!#di4!%6-3p+01Vg03>5Q4}p+01UO2Q!#>u0_!%ww,!s]$!#e&~!#e&'Q7PQ7Qf0Q4E!tN+fR!$es~!$es$!uRp!#9pT!$4YN!$?536FQ4O!$?&<!#xC-!$`84Uf:!$`8,4!$lI/:O2f6!$za-f3!s]'Wf:Q!%urK!#3ZD5c!$=b+e!$=bI!#<2:`!s@<c!#55I4YO3S7T!$?@/S7U!%vV~!%vV,!$^L1!%pt\4]Q!%o|]4_Q!%o/G!sd:bQ63!sd]fQ69!sd]!%s/;CO6!$EQg5e!%:GZ!yl%!#C%'S7V!$Au~012Qi365__x10pB0136!#C{5B!$B+s!#eo&2Q6;!#=A%1Bf;Q1Bf<!#=g&f2O2S7W!#E,+!$W/&;O2S7X!%nN&7X!%nN&7X!%nN&7X!%nN$!s0$F!s0+H!#Es';Q1!%=H0!$C#$!#F%0!s+S!$BrY36!#G74!s+$!$Bx?!$Bk34CQ4B!#Tx,!$UoZ@!#<E+TfU!$Bq7SPHOK!z1$!#AMu!#<q~!#<q,!$TkB!zh-!#HU1!$5&[6z!#8L;!#4<86O6S7YQ!#9O2!#H~{7T!#H~,!#:w,Z!to;7O6S7[!#IDTK!#3k5!w?6Bf3Q1Bf4!#q|&f1O2S7\!~w%]!~s'!#Iy1W!#Iy%3O2S7^f6!#I|@K!}25!#J6-!&?~+!|n%!|25RO!u[%!#lQ~!#lQ$!#H<'1hQ4D!ti-O3eO9O9Q4sQ4~Q50p+01Ug03?!#I_0Q!#k%+3A:S7_!%Wy%1!#a%$7@Q2!#i]%!&CK'7`Q21Q7A!sa+Q1Y!s2,!%$^'!t1'`!%j&%mg03BSQ4?Q1eO2g03C3S7a!#ee%!s<%3S7bQ5HQ7bO1S7cO2Q7aQ7bQ7c!t=<4?O2S7d!#ej+O4f0!sZ$@!yD$e!{%$!sc9f0!tu-c!tu%3!#^`&1g!sN0!%Eu%!tH-1eO2S7eO!$b/2|O4!#}\~!#}\A!#Ht/!#HQ$f2!s<:3g!%&=$!#Hx,2!saJ5j!sa3S7fO!&@>x!$xh'e!#gb$gQ!&@N+[!s<+h!#B/&!#B#@hQ3s!#58%7gQ3r!%Aq+!#e$,3!#W&YBQ!&/j%!$#E$!%M|$O2f3!#Vl>mQ1;p+024g03CSS7ifAO1O!%gz$Q!s4'O3f!{&,f@!#y8~!#y8$!uR$!$<4&!|N/7e!#nS-eQ4?f0O6i372Z!#DZ$7f0O1Q7cg03Dj!#m5&4?Q!&OW4!$X;E39Q7`O1S7j!#mZ,!s7$kO2S7l!|Y`6JQ6KQ6NQ6OQ!$Vc$6TQ6UQ6VQ6WQ!$Tl$6ZQ6[Q6\Q6]Q!$S9$6`Q6aQ6bQ6cQ!$Q^$6fQ6gQ6hQ6iQ!$P'-!$Or%nQ6mQ6oQ6pQ6qQ6rQ!$N&,6uQ6vQ6w!%^^[45!#K_B!$MK95fO6!sa,w!#J`DQ1LQ5Y!%GB%1Q1eO3!$K@+!#HR$!&7'4!%d1$7kfSfX!#Z,5!zO%r!#qg&kO2e!s8$s!s+$!&[g$u!s+$v!s+$w!s+$!$_i$y!s+$z!s+${!s+$|!s+$!$F0~!$F0=!#`GC!uZ%4?O2eO8g03FLS7m!|-;O6Q!sC=!}F1!#;B+dO4!$OF$!vm&!sI&O2S7!'0+'!tP%S7o!#;&&dQ2DO2g03Gm!t;&!tU/4S7pO2S7qO2O2S7rQ4F!#B9%4D!'B+$1gQ!'?Q&!#?c,2g03IJS7s!#=@-!&ZJ/4Q!sC2!$A@-!sC5!$;/,!sC5!$4c,!sC5U!sC?Y!s}>!#ML+b!sC%!u5-!t|5!sC0!t|3!sC0!t|3!sC0U!sC?Y!s}>!t|0g03J!$1L-!w>-3f@Q7r!#f402F!yf0+02;!#@a-p+01!xy$t!#@g~!#74~!#74T!#B@B7f!%Q2-!#}a]!#a0Y}Q7g!#pI-!#]7D!%`[V7g!%Zz/!#9$,45!#\bO!#A\1:!s+$=!$Tn$!#9I%2!#9I11g!#9I;!#Ay17qQ4?!#AT+hf{!$Z96!s+$r!#5[%!#5r+!#9g~!#9g~!#9a>!}_o!#nT@!}k~!}kK3HfJ!#U\$!#F+%3HQ7!$hu%fKQ3cO1Q7If3!sR&R!sR06vfS!sI%!#[+5!#|XT!#h$93!#[CU!#g5D!#gj+7Y!$++17V!}RPB!#Yh=!$'P$f!'Hf&7\Q2DO2f4!$']+7W!$'S8J!#Y<77pQ7oQ7n!}i0mO!tq%!#ap-!{K%!%c<$!{o%!{{%r!#@E%77!#D\~!#D\~!#cbL!~#E7jQ!#Lt~!#Lt~!#Lt7!#m@9!$sX8_!$sX%!}NZ7Y!s@<[!#ekQ8O6!$Vp;U!~'A4[!%62/S7u!~'%!#f[[7ZQ7u!#eUZL!~qF!~w'4Q1Bf5Q1Bf6Q4HQ7]Q1gf3f0O!$pA'!#e`%7^Q1gf4!#eZ$!#eODL!#3?7!$P\$!#E~+kO2S7v!#qd$7lQ7n!#no-7k!#3c+iO!$pM$!#>L7!%hv,!t%+1hQ7v!#>a,!'sX-!#N@&!#Mr,w!uJ&!#Qq~!#Qq~!#QqD!vD<d!v#0x!vG,!v3,!#hv%!w~,x!$3i%84NI0'!tN$8i393_H7pB0139i3:3_H6!s3$:i3;3_H5!s3$;i3<3_H!#e~$<i3=3_H3!s3$=i3>3_H!$Kq$>i3?3_H1!s3$?i3@5SEPiS!s5$@i3A!s5$b!s5$Ai3B!s5$h!s5$Bi3C!s5$p!s5$Ci3D!s5$w!s5$Di3E!s5$s!s5$Ei3F!s5$o!s5$Fi3G3_H!#^B$Gi3H2_H!s2$Hi3I3NI!s?%If@f?f>f=f<f;f:f9f8f7f6f5f4!&P3'Ai3J5fi_nii3K!s/$oi3L6fi_imgi3M5fi_ioi3N!s/$si3O!s/$wi3P!s/$pi3Q!s/$hi3R!s/$bi3S!s/$Si3T5fi_osi3U!s/$wi3V!s/$pi3W!s/$hi3X!s/$bi3Y!s/$Si3Z5fi_zon60!s#$1!s,&A113J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Zi3[3IO!xh%[i3\2NZ!v:$\f0O1i3]1si3^1en200113]00021113^1112m!s\$]!#XP0v!#o5+O4e!+4\$Q!#o0+O2g03LD!s5+6O7Q50e!&A&&!s$5i3_2Z!yF%_pB!&N2$f0O2!t`$!uu%12112X00!$O\$j!s+$1!sL+1!sL>2!sLH3!sL=i3`4ART!#?#$`i3a3L!vk&ai3b3NO0!s3$bi3c2SR!s2$ci3d3Bl!{K%di3e2B!uU%e!uO7!xJ%!t[%i3f2B!|:%f!sREg2B!t2%g!u57!sR1h2B!|t%h!sREi2B!}9%i!sREj2B!}V%j!sREk4Bimg!sT$k!sT=i3l4BEL!w&%li3m2R!v\%mi3n2R!v<%n!sf'1!t<<o2R!v<%o!sREp2R!v<%p!sREq2R!v<%q!sREr2R!v<%r!sR?2!sR$s4LIBm!sT$si3t3F!um&ti3u3ZS!#54$ui3v4FRM!#55$vi3w2LV!s2$wi3x3SP!s?%xi3y3AL!tJ%yi3z3TOP!s3$zi3{3LOW!s3${i3|3ST!sZ%|i3}3M!#67%}i3~4AR!sA&~!#6;;<i406de_arti415de_mii426de_stki436de_lowi446de_topi457de_al16i46!sO$p0i477de_livei488de_framei496de_zshi4:9!s<'si4;!s}$ib!#5w/101<114014114214314414514614714814914:14;i4<4ENV!yx$4<i4=3FR1pB014=i4>4STK!s4%>i4?3MI!s3%?i4@3WM!s3%@i4A3MU!s3%Ai4B3RMd!s3$Bi4C4DOUT!s4$Ci4D3DIN!s3$Di4E2S!s?%E!vv$_!~BD4F3EN!xO$4Fi4G2j!s?$4Gi4H2m!tM%Hi4I1!tK%Io").
Qed.
End ENTRY.

(** ** The post "the continuation at this state" (KQP (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_ParKit.v), on bsegs) *)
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
