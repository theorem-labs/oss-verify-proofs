(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 391 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_defl_model Z_defl_kit Z_defl_path
     F_memset Z_fw_model Z_fw_kit Z_fw_slide Z_adler32 Zg_adler32_iface Zg_defl_path Zg_defl_iface Zl_defl_iface Zl_dparams_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateParams FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zl_dparams () := KReplay.lz_vm "##`LI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tgs<ds_hash_sizeK!tJ?2!sD=8positive!sKI3!u<g6ZIface7arr_len!v7t7ds_headC!wp78eq_ind_r!x629Datatypes4list00I45stdpp9bitvector;definitions2bv00!w;>N02!uNfP5Z_kit4u16s!sug7Z_dview4av16!x9n8arr_fill!y5ssetC56Stdlib6ZArith6BinInt1Z3sub!yRt3NIL!|Z@1!yl,5Lists7ListDef6repeatC!yM@7Z_to_bv!uK<6to_nat!zy23Nat3mulK!zr;3nat!}x/!sE71C!sE;6lengthI!se@0K!#5O:1!zYo;av16_!t_%!s~g:Zl_dparams9u16s_zero!t#s!u&$zeroK!#3[@1I4!xf&9micromega:ZM!s1';!x{%!t_$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6I<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!|q4!sF31!t@A=!t@0C!y7<4find!#40;2le!#@q73and00!s]>t!#3f;4andb!#7n<le!sC?t!sC>ad!u>=3max!#:,rinb!sysget!wp+!u9&:!s,%_dec;Z_lt_le_dec!#B~F1!x%26Specif7sum!yx%!#AJ76eq_sym!sB83iff!s?,7Classes9Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subrelation!v5+4Bool!s'$=andb_true_!teBB!so-_proper!sU?:respectfu!t{6>!sM+_Prop@and_iff_m!s=&!us=flip!tE?F!tt/!tQ?!sY,@!sY1f!sS@Freflexive!uz&_proxy!wV@!sY,!sc0!s\7?R!wq'!s6%=iff_R!s\'!t4?N!sL+_partial_app!vp,!#AU;leb_le!sF>tb_l!#Db<8max_spec!#O+8or!#7&>list02K!#=YL2!#:%C5Psatz06!sOK4!#;F=3Pol01!#F;?3!t6K!u\O1!#@7?3!sD@2!#@7E8!sJF6!sJF5!sJF3!#?FD2!#?FH!#@8E4!z%<6option!t:K5!t:E3!#8G;ind!#?]A2!#705>andb_fals!#719!#631?or!#620!}x@g!~@=3eq!#>O<6eqb_eq!#=:m;!#=:%_set!s}slen!s}r<!t|'!#T:j!#Rz/8set!#YO$!t$f9!t$&Lz:clear_hash".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZL_DP_EPI : Z := 0x16ccc.
Definition ZL_DP_LV : Z := 0x16d64.
Definition ZL_DEFLATE : Z := 0x16e78.

Definition dp_frame (r : sregs) : list cell := [CB 8 []; C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition dp_tbl_st (X : deflate_state) (level strategy : Z) : deflate_state :=
  let '(good, lazy, nice, chain) := configuration_table level in
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X level) lazy) good) nice) chain) strategy.

Definition dp_pre (X : deflate_state) : deflate_state :=
  if (ds_level X =? 0) && negb (ds_matches X =? 0) then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X.

Lemma dp_set_level_eq : forall X level strategy,
  set_strategy (dparams_set_level X level) strategy = dp_tbl_st (dp_pre X) level strategy.
Proof.
  intros X level strategy. unfold dparams_set_level, dp_tbl_st, dp_pre.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; destruct (configuration_table level) as [[[g l] n] c]; reflexivity.
Qed.

Lemma u16s_zero : forall ws, Forall (fun w => w = wz 0) ws -> u16s ws = repeat (Z_to_bv 8 0) (2 * length ws).
Proof.
  induction ws as [|w ws IH]; intros H; [reflexivity|].
  inversion H; subst. cbn [u16s length]. rewrite IH by assumption.
  replace (2 * S (length ws))%nat with (S (S (2 * length ws))) by lia. reflexivity.
Qed.

Lemma av16_zero : forall a n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) -> Forall (fun w => w = wz 0) (av16 a n).
Proof.
  intros a n Hn H. apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [k Hk].
  assert (Hkl : (k < length (av16 a n))%nat) by (apply nth_error_Some; rewrite Hk; discriminate).
  rewrite av16_length in Hkl.
  pose proof (av16_nth a n (Z.of_nat k) ltac:(lia)) as E. rewrite Nat2Z.id in E. rewrite E in Hk. injection Hk as <-. rewrite H by lia. reflexivity.
Qed.

Lemma clear_hash_head : forall X, ds_hash_size X = 32768 -> arr_len (ds_head X) = 32768 ->
  u16s (av16 (ds_head (clear_hash X)) 32768) = repeat (Z_to_bv 8 0) (Z.to_nat 65536).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zl_dparams ()) [] "#$$-p%1p%2p%3p'2g0000g001QS1!s-$kS11g002IS12f0O1g003gS13g004ES14Q!s%Lg004jS15O1O1O1S16!s/'7!s/%!s$/S18O1S19O3Q10Q!tP$5OS1:!s1%6bS1;f1O1O2Q19O3g008;S1<Q11Q19!s+$0g008YS1=g0099S1>g009\S1?Q16O1S1@O1S1AO1S1Bg00::S1Cg00;IS1Dg00<ZS1E!t:%=nS1F!sy$;f3!uu$?AS1Gf0Q13Q!uC$2S1Hg00?^S1IO4g00A3S1JQ1HQ1JO5Q19O2!s^$AQS1KQ1Ag00B0Q1@Q1JO2S1Lg00BVS1M!sw$4Q18!u{&3S1NO3i201zpB0120Q1<Q1BQ!sk$Q!s^$C6S1Og00CMS1PQ1Pg00ClS1Q!va%Rg00DKQ1>Q1?Q!w+%Q1DQ!uP$Q!uK+2O1Q1G!vV$!uG,SQ1IO4Q1JQ1S!u=$S1T!u@$S1UO2S1VO2O3!t[$0Q1Bf0Q!ty%11l!ty$1Q1<g00DkS1WQ1MQ19O1Q1W!sT%!u7+Q1OQ1Rf0!sr%!sg$21n!sg$2g00EJS1X!sV$NO2Q1Vg00EdQ!tV&O6Q1CQ1U!vx$G<Q1Ug00HU!sE%g00InS1Yg00JNS1ZO1Q1=Q1Z!sS$K:S1[Q11!s3%XS1\!s3'L6S1]g00LZS1^!s;'MES1_g00MdS1`Q1`g00NDS1ag00NdS1b!y<%OOS1c!vo$!xB$dg00P2S1eQ!s<&!vX$f!y4$PYS1gO7g00Q9Q!t6&Q1aO2S1hg00Q[f0f2Q1Xg00RMS1ig00RmS1jO2!v]$ig00SMf0f2O2Q1jO3dg00T!{[%Jf1O3O4S1ki234__ffpB2123i248__varmap!s8$4i255__wit!s5$5g00TXS1l!x_$9O2f0i267__arith!sI$6!u^%U4S1mQ!sO$f0O2g00UOS1nf0!w[%2Q!};&i!sU&kS1oQ1og00VIS1p!tq%2g00VfS1qf1g00WCS1rQ1Jg00W`!z0%O2S1sO2S1tO2!sT$X=S1u!zt04O1Q!zd&S1v!un$2!sk%YPS1w!sL$!s=$n010!s#$20000S1x!~}%Q11f0Q1JO3!|j%S1y!u2':!t1,O2S1z!sW+!uM%Q!uH$Q!uC%2O2S1{Q1qf2Q!t|%!sB$!s8%!{@$!s9$JQ!ta&!u5'5!u5,f2!ts3!te0|Q!#5-+|g00Zcf1Q13g00[JS1}Q!s%K5!#6c4!s$/S1~!w0$[oS20Q1nf1Q1~O2S21!x\$~f1O2S22O2Q!sE%2!sE$!sB&2!zZ&!v@73O2S23Q1qf3!v@-!s8+9!vA<6!vA-3!vA8f!tX$3Q!u1&\OS24!tP$!tM-4O2S25Q1qf4!tM$S26O2S27!tS$!s>'9O2S28O2S2!s0$:Q1jg00\kS2;!}&%Q!s:$O3Q1m!s7'7!s7$S2<!s7'9!s7&=!zr&]DS2>p-0Q2;p-0p-0g00]fS2?f0f1O2i271y!xS$7i281x!s1$8S2@g00^DS2A!s~&!uC/5O2S2BQ1qf5!uC&CO2S2D!uC$!s>'!u9$EO2S2FO2S2G!u/3D!tv&H!s7'F!s7&IO2f0O7i295lemma!t`$9g00_:S2JQ27Q29O2Q2;Q2<!sv-5!se&K!s7'6!s7&L!v#&_[S2M!uy%p-0i2:1BpB112:i2;1A!s1$;S2Ng00`JS2O!sP+pB1000!t>$!s;&!s2$;O4S2PO4S2QQ1mg00a1S2RQ!s_112:!s_2g00ac!sI+Q2?O4S2SO4S2TO4S2UQ1gg00bAS2V!so7;g00c4!sq%O2S2WQ2PQ2TQ!sT'!sK%Q2W!s+$SQ!xi'Q2@Q2AO4O8O8S2XQ2H!vY-B!vH&Y!s7'C!s7&ZO2S2[f0Q2IQ2Ig00caS2\!u?+dT!s1+eJO3S2]Q2IO4O=!wy%Q2JQ25Q26!wt&=Q1mQ!wf,8!t3&^!wf&f:S2_!uj7T!s^$M!sA2!w]%S2`Q!wG$Q2RQ!v\$Q2XO7S2aQ2[Q!tz'Q2]Q2[O4Q2I!sQ$!u_+E!tR&bO2S2cf0O;!u118!u1&K!#9b%4O2O2Q2MQ2N!tE5Q2[Q!#:4'!|2$dQ!va%e!sM$YQ2df0Q2Z!s%$!ti/ZO4O6Q2c!sw$dQ!t]%f!s[0b!s%$!s[/bO4O6!w2'g00g5!tp&!sG$LQ1n!#3r%!u$?e!tA&1n!~&+gO2S2hQ!wR9P!sh'd!t[1dO4S2i!uO$gf0O;Q2f!s%$!sJ/f!y1,g00gUS2j!tp&!sH$^!u$&!#=W$!xy?aQ2h!t%1hO4Q2f!uB09O2S2k!sp<!u?/i!vz$kf0O;!xo,j!tZ&g00h5!#>N'2lg00hWS2m!xY$n!s?,n!#9q&sQ1S!#>E$!xz%S!#Bk$2o!sG-JO3O2O2S2p!s5$1!}s&11!#@>$i1S2qQ1Zg00iQS2rg00j=S2s!sD%jf!s-%kO!s-%l0!#GV%g00lNS2t!sn$P!s%$RO1S2uO1O2O3Q!sg$Q!sF%2uO2!s1&1QO2S2vO3O3g00m7S2wO2Q1YQ1ZO1O3!#F2,mc!t@%nAS2xQ11f2O2f1Q!#FF%O4S2yQ!#FF+n_S2z!#E1+_Q1`!s%$ag00oCS2{!sB;gS2|!sB910KS2}!sB7f4O6Q1]!sA7Q!#GD%10oS2~!uh$4!#K$&30g011RS31g!xe$11Q1f!#GT&!#KN&O3S32O4Q1gO7O7Q!tk9!tK@Q32Q1eQ1d!sl&Q!u;:5O6O7O7S33g012\S34Q1`O1Q!vf9!tAA!ua&5O2S35g013>S36!uQ'~O2S37!t\'!t5B!ugW1dQ1eQ35!t1&S38!v?B5Q36Q1f!sV+9O7S3:!ti,|!tiO!t<Hg013e!tz&30O3S3;!xS,3:O7O8O8O8Q1hQ1k!#L0$!#K|$!#Ks$i2<4__x1pB012<i2=4__x2!s4$=i2>4__p!sB%>i2?4__p!sB%?!~J/Q2mQ1mf!#F5%f1!#3A,2of!#3&$3<Q21!#9O+2O2!#Fw%!#LX%m!sB,3O2S3=!#Ed%r!#:O'!sL%!s?+!#Fj%!#</$!s+212<!s+$=!s+$>!s+$?f0!tn,JO3S3>Q2nf1f7f2f3f6O7!#NY$i2@2z0!s2$@i2A2H!s2%A!t=%!s$&4!#D~&jQ2:O3g014HS3?!s9&1i!#5{&i!#M0&!#H^29O!#H^+6!#H^7i2B1b!w2$BS3@Q1X!s`$JO2S3AQ2Gf0O6i2C1H!tl$C!sO$1f0O!#K$&3O2Q!#I7$2:g014dS3BQ!#HP-3BO3!x#$!#HP&3BO3S3C!s7'9!s7&D!#:g$!#B`/!sJ'G!sl3D!s[&E!s7'F!s7&F!#G5$!#;~&15DS3G!#G+-3C!sm-5!s\&!#G|'6!s7&I!#>F02mg015fS3J!#>K+3E!so-B!s^&!#C5'C!s7&LO2S3Mf0Q3FQ3F!#<u/3F!#D',3G!#D'-3DQ2mQ!te,8!st&N!#>'?2m!u$$`!u$%Q!t{-O7S3OQ3M!tN1MO4!tb$mQ!u-,E!t8&PO2S3Q!#Ci,!to&!#Ci%3I!xm$t!#Ci2!tE1!t@$!t+%!sS$5O2S3RO2S3S!#?N;!sh%3K!ty1KO4S3TQ3LQ3Rf0O;Q3QQ3Q!sJ1Q!#Ag-16WS3U!#Ag,3N!tS$9!u$'!vb=3OQ3S!t%1SO4!t=$!uB+9!uB%V!#Ag=!u?+3TQ3PQ3V!#Ag/!tj%!zR$lQ!#@f0!#5H0qQ1ZQ2r!#?t/1RO2!s71PQ1QO1O2Q!#@#$Q!#?z8Q!#?W+!#:[:33Q!#<4^37!#:f1W!su,!#@O7!s=<!#>086!#@EAQ3;!tO0!#>z<7O6!#:Q$!#:O:!#:G$!#:?$!#:7$!#:/$i2D4__p!#[1$Di2E4__p4!s4$E!x/63<Q22!}Q$mf6!yR$r!#9r%f2O2O2f7!#9R3!#9L7!s+$D!s+$Ef0!#4%+!#Vb$7O2!}o&X!z^&7!{M$3XQ!#9u/O8!#9s$!#9m$!#9g3!#9e&3BQ2:O3Q!#9`$3BQ3@!#aZ-Q1og0177S3YQ1S!{q%ZQ!#`z%;f8O!#=0+I!#:/&!s=$f5!#9y4y!#95%3ZQ1j!vS&!#Ss'3Yf1f0O!#db$!#;3$f2f1O3S3[!#Vh%!s;%1f0!sG&!s[$2f1!s[&!#RW%3\Q3[!sF,3!#e_'!sF%g017T!t9%f0n20!tr'1!ts$000i2F1m!xS$F!s+$2!xM'\!wY$F!s+$2f0Q1Sf6!xl'!}6%!}4,x!tx$O2!};DW!#E:Y!{R:3O6Q39!#F8,!#HKB31!|Q-!|2I>!uk'lQ1~!wy%mf2!#br%!#BZ%!sG%Sf2!w='!{Y4>f0!#B{%7O2f7f3f6O!t:%6O!tH%C!#AJ-3Z!zc+!#AE3Q1of0!zS,:!zS9:O1f7O3S3]!#fL:BQ!#tQ0!t//!tD$!#`v%!#R7$3^Q1qQ1S!#gl+IQ!t&=0Q1X!ss$oQ!s_'!vK&S3_!vP&!u_%_!u_@Q1j!w9%!uP-;O1f8!#hs<BQ3AQ3_f0O!~k%C!#ja+9O1O2f7O6!ud7u!sK,!vn79O1!#E>9eQ!#34$6O2!tC/!#F,0!#3A$!#F,$5O3g0184!sA0f5Q1IO5O6!#Eq%!#El2i2G1s!}w$12G010211121!s'$!sQ$GQ1zf2O6!ud'vO2g019K!t3&!#n_,!uu,x!u6&!tz&!#w/$v!#ve,f1!ty$:b!s@2f1O6O6i2H2Hi!tq$Hi2I1!s1%IO4!#uf$2f2O1f1!t=&BQ1CQ1DQ1;g01<:S3`Q3`f2!#xG4!s]$!#S{+!u%%2S3a!to';Q3aO1!tZ$GQ12!s4&!sV,JO5O!si$9!s,%N!uY$!tQ3=Tf2!#yy$!sM-i2J2HL!u=$Ji2K2HS!s2$Ki2L1X!s1$Lo").
Qed.

Lemma u16s_skipn : forall k ws, skipn (2 * k) (u16s ws) = u16s (skipn k ws).
Proof.
  induction k as [|k IH]; intros ws; [reflexivity|].
  destruct ws as [|w ws]; [rewrite skipn_nil; reflexivity|].
  replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [u16s skipn app]. unfold le2, Z_to_le_bytes. cbn. apply IH.
Qed.

Lemma av16_last0 : forall a, arr_len a = 32768 ->
  skipn (Z.to_nat 65534) (u16s (av16 (arr_set a (32768 - 1) 0) 32768)) = [Z_to_bv 8 0; Z_to_bv 8 0].
Proof.
  intros a HL. replace (Z.to_nat 65534) with (2 * Z.to_nat 32767)%nat by lia. rewrite u16s_skipn.
  pose proof (av16_length (arr_set a (32768 - 1) 0) 32768) as LN.
  pose proof (av16_nth (arr_set a (32768 - 1) 0) 32768 32767 ltac:(lia)) as NT.
  rewrite arr_get_set in NT. replace (32768 - 1 =? 32767) with true in NT by reflexivity. unfold arr_inb in NT. rewrite HL in NT.
  replace ((0 <=? 32768 - 1) && (32768 - 1 <? 32768)) with true in NT by reflexivity. cbn [andb] in NT.
  remember (av16 (arr_set a (32768 - 1) 0) 32768) as ws eqn:Ews. clear Ews.
  rewrite <- (firstn_skipn (Z.to_nat 32767) ws) in NT. rewrite nth_error_app2 in NT by (rewrite length_firstn; lia).
  rewrite length_firstn in NT. replace (Z.to_nat 32767 - Nat.min (Z.to_nat 32767) (length ws))%nat with 0%nat in NT by lia.
  pose proof (length_skipn (Z.to_nat 32767) ws) as LS. rewrite LN in LS.
  destruct (skipn (Z.to_nat 32767) ws) as [|w [|w' l]]; cbn in LS; try lia.
  cbn in NT. injection NT as ->. reflexivity.
Qed.

