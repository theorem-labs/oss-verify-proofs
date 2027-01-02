(** * DU/Zc/ZcU2TopU: uncompress2 on U, the straight-line walks around its inflate loop (mmap-port, ZC_U / ZC_P).

    uncompress2(dest, destLen, source, sourceLen) on the UBSan image (f_uncompress2,                                      ):
    a 176-byte frame (8 bytes at sp, the last of them the one-byte buffer used when *destLen = 0; the z_stream at sp + 8; s5
    .. s0 and ra above it), the two pointer traps, len = *sourceLen, left = *destLen (or 1 into the buffer), *destLen = 0,
    next_in = source, avail_in = 0, zalloc = zfree = opaque = 0, inflateInit_, then next_out = dest, avail_out = 0, the cap
    s5 = 2^32 - 1, the loop, and the tail (the stores to *sourceLen and *destLen, inflateEnd, the rc). The shapes follow unit-d's ZcC2TopU.
    This file: every straight-line walk outside the loop and the three calls. u2_pro (entry to inflateInit_), u2_epi,
    u2_fail / u2_ok0 (inflateInit_'s two returns), u2_exit (the loop's exit to inflateEnd, by dest), u2_tail1 / u2_tail2
    (inflateEnd's two returns to the rc and the epilogue; u2_rc0 is their common part). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZcU2TopU () := KReplay.lz_vm "#$jNI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v88not!vQ82eq00!uR@3!sD@!tY==mod_pos_boundK!tK19Datatypes4list01I4!sm&9micromega:ZM!s1';!t&%Proof!xj4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_s!yU6!zz,1!va=bool!{B/!sF81!tZA=!tZ0C!yQ<4find!{q<6modulo!sF<4lxor!}n9iff!s]<;lxor_nonneg!v?83a!y;H!xE$3!|D@2!{~F8!sJF5!zEE!t9G3!xD<6option02!vT<7!vT$eq!sG=div_mo!x==3ad!sC>mul!sC=div!#6/@neg!#6/$!sM+5!ux$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!|2<:comparison!#;~=7!sL%!#<'<>pow_pos!zJ&!#9_74True!t3>:pow!{29!#8-2!y77!#8z:3!{cD5Psatz06!sOK4!{$>3Pol!|~F!sp&2!u^<3nat!sEC1!u|N!vPO1!~f@3!}SF7!#3wH!#:0E3!sIE!#3WE6!sIE7!#@r=N02!{785Fals!{8?4log!#45<<log2_lt_pow2!#9O59SatDivModCZ_!~x$!|&$!#8=>!|q%1C99OSSVerify6!xC$s4zlib:api_driver3lib;asan_agrees3Lib9LiaTuning9zify_don!~P=;le_lt_trans!#5a=ax!sC<9!uv%xor!~q=max_lub_lt!sJ<6eq_dec!wh26Specif7sum!#>D$!#<K78eq_ind_!tP=3lor!vmZ7ZBridge:zb_lor_eq!#5R=l!#=^'!sJ<8!vN%!vM>3eqbC45stdpp9bitvector;definitions;bv_unsigned!sPA7Z_to_bv!#AtA!#<T=eqb_neq!v\Z6MState<!t|'_litC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbI!sS:?!s<2>!sc$!sE+=machine_state00I!vD@2bv!#KT=!#?q&0!u/I5bvmap!vNZ3Mem7mem_invC:!siT4D17b2DU5DUImg5psegs!tXZ5Frame3stk!sgZ4Step8rw_cellsI!tTZCells4cell00K!sje1!#SC8or!t+h2!sjf5!wv`5munch!#Mb<prod!#Mb>!sF$1!tQawmono!yK[Exec3evt!#3v`2MS!{]amkR!sgZ8PropExec7seg_rom!#:Q75proj1C!#53X5wview!#3h]2wa!#\39x00!s~^3mrd!#O8C!yta:!{G$_refl!sna!zd$!sne9stk_carve!#EtD4!#>1<sub!#AQ<of_na!{x[8StepFast;sf_evt_stepK!#;UC1!#?>@D!#?>%_obligation_1K!#;f?5Instr5instr08!sRHaluop0!s~B!#<f&4tree02!sSO!}7[:fetch_word!shZ8is_ecallI!vRM!#?fBDecodeC:d!s-$_any!yIc8sf_congTK!u\Y>!#Bd&result!w6=!u8%3Sem5alu64!#BHH4sext!#7Mb8alu_addi!z|N7!sRHmsize04!y8Z<write_to_mem!#7:^le8!xvc@sf_install_store!~{A6bv_ad!|%L6BvBase=Z_to_le_bytesI!y@D4core00K!sOJ1!u{g!us$8_direc!#qW,5Lists7ListDef6firstn!sE;5skipn!#AVZStepA!#G{&_cb_spli!#aO<3nat!#=i[!uq+=sf_addr_ztobv!#T2;!#VD$!}Fb9b_add!~8^!vA$D!#Q#'!#:G&!zO$!u/67f_equal!sC86eq_sym!#XK<add_assoc!w%c6!w%$!zcd7sf!#@b_Cells;!ym'_ok!so`8!so'!x9_>!{T+!#jn$!t__:!so%size!yt`!#TP%!~n%_cbytes!~0i!sx%!w>b5c!uX^!si%7cell_!#EL[!sk%6!v8e!xl,writ!uJa8!uJ$up!yZ[3TacA!wg%lb_of!zO&!#L_;length!t;eu!t;-!ss]5dfact!sg^?!{T&tx_introK!sq]4ibn!#Vf\!uD$ib!|4]3Tac9!uD+!sk^@!z\+frame_h!#lo5;ZifyClasses7rew_iff!sMB5mkre!#:088if!#80%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morp!vCC6eq_!$%e54Znat5Nat2Z9i!#zA&!#wJJ5!sOK7!#uoE6!yH[Mem:!~s%_le8!#k:<add_0_r!zW^6wds_okI!|o^wdesc!#dE[!si-!~E_>!#[5$!#Lz$w!#>;[Frame;!#[9$!#9>^3Tac;stk!t_&!#8&Z!#Fk'6v_addi!#RuD2w0!#N2@9bv_!#ro%!tbY!#dh%6w0_lit!#RkM5!sRG;branch_co!#8F]!#W>3!sod<sf_!th&pc!#Ix;i!#<f[!xW0ndi!~Q<4la!t3\!#z@&Binr64_!#vi/!sxa6zr!#wW$!#yY?bv_wrap!#``M:!vmc!#ZS$n!#ZSH!z:02!#C5;4negb!{^N6!z;c?!#YL,loa!#}`A:bv_extract!$-c?1!#YmQ@!#Yh&_to!#cX?!#_b09bvmap_set!u}gload!#YM'!svb!#SP$4!}hfsltu!#ky<b2z!$,F=tb!}2b:!tN%_b2z!|hN5!|hhsltu!{pN!~,d7!ub$iu!vQb;!sm&_b2z!tac9!u~&!tc\!sp+5v_!#8&d6zr!uLg7!#66%!#sr<ltb_ge!#o<Z!#Wd'!#@_C5low32!uFZ!#iN%4C3!#60$7tactics<!#`Z%_hel!$0PZ4Step=wa_of!#ar&!sp_D!#Zx3!#YK\!#X_$!sn%!#7Y$4'!#6+b=!#iL&_goal!#o>M3!x&^!#Ls+4!u6cA!#k\20!#4;eauipc!|2=shiftl!x3_F!#hm6_r!#IYDconca!#uJc7b!uY%!#82M!}a[!#Ju%;lit!uZ$!#JzP3!y5c:sf!#nU$MR!sqc7sf_btgtC;!snT!$<E&2Zc8ZcU2TopU<!$@-$_lit0'!$=AU2DU2Sp6USpTac:land7_mod8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma bv_eqb_lit0' : forall e, -2^63 <= e < 2^64 -> bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 0) = (e =? 0).
Proof.
  intros e He. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec e 0) as [E|E].
  - subst e. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 x)) = x.
Proof. intros x H. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. Qed.

Lemma bv_eqb_lits_u : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit by lia. reflexivity.
Qed.

(** the buffer path's left = 1 test: total_out <> 0 and err = Z_BUF_ERROR, as the four instructions compute it *)
Lemma u2_bufcond : forall err tot, -2^31 <= err < 2^31 -> 0 <= tot ->
  bv_eqb (Z_to_bv 64 (Z.land (Z.b2z ((err + 5) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? tot)))) (Z_to_bv 64 0)
  = negb (negb (tot =? 0) && (err =? Z_BUF_ERROR)).
Proof.
  intros err tot E T.
  assert (E1 : ((err + 5) mod 18446744073709551616 <? 1) = (err =? Z_BUF_ERROR)).
  { unfold Z_BUF_ERROR. destruct (Z.eqb_spec err (-5)) as [->|NE]; [reflexivity|].
    apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
  assert (E2 : (0 <? tot) = negb (tot =? 0)).
  { destruct (Z.eqb_spec tot 0) as [->|NE]; [reflexivity| apply Z.ltb_lt; lia]. }
  rewrite E1, E2. destruct (err =? Z_BUF_ERROR), (tot =? 0); reflexivity.
Qed.

Lemma bv_eqb_lits_s : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec a b) as [->|NE].
  - apply Z.eqb_refl.
  - apply Z.eqb_neq. intro E. apply NE. Z.div_mod_to_equations. lia.
Qed.

(** the rc's last test, beq s3,(-avail_out): left = -avail_out (mod 2^64) iff left + avail_out wraps to 0 *)
Lemma u2_negcond : forall lft ao, 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
  bv_eqb (Z_to_bv 64 lft) (Z_to_bv 64 (0 - ao)) = (wrap64 (lft + ao) =? 0).
Proof.
  intros lft ao L A. unfold bv_eqb. rewrite !unsigned_lit_wrap, ZIface.wrap64_mod.
  change (2^64)%Z with 18446744073709551616%Z. rewrite (Z.mod_small lft) by lia.
  destruct (Z.eqb_spec ((lft + ao) mod 18446744073709551616) 0) as [E|E].
  - apply Z.eqb_eq. Z.div_mod_to_equations. lia.
  - apply Z.eqb_neq. intro E'. apply E. Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================================================================
   zlib 1.4 (      ,           ): RE-CUT for uncompress2_z on the UBSan image (__libc_start_main+0x30; uncompress2 and uncompress
   are wrappers). Generated by                       from the plain re-cut DP/Zc/ZcU2TopP.v: the UBSan code is the
   plain code plus the two alignment traps of the prologue (`andi a1,a3,7 ; bnez` and `andi a1,s0,7 ; bnez`, to the
   unimp at +0x198), so u2_pro takes `dlc mod 8 = 0` and `slc mod 8 = 0` and every later offset is the plain one +
   0x10: inflateInit_ returns to +0x8c, the output refill is +0xcc, the exit +0x118, inflateEnd returns to +0x14c,
   the epilogue is +0x178. The 1.3.1 Section Pro follows as commented-out text (its code is gone).
   =================================================================================================================== *)
Lemma u2_or_nz : forall a b, 0 < a < 2^63 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 (Z.lor a b)) (Z_to_bv 64 0) = false.
Proof.
  intros a b Ha Hb.
  assert (N : Z.lor a b <> 0) by (intro E; apply ZBridge.zb_lor_eq0 in E; lia).
  assert (P : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  assert (R : Z.lor a b < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia|].
    destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia]. }
  unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact N.
Qed.

(** the rc's last test, `xor a1,a0,-5 ; or a1,a1,s3 ; bnez a1`, when err is not Z_BUF_ERROR *)
Lemma u2_xor_or_nz : forall e l, -2^31 <= e < 2^31 -> e <> -5 -> 0 <= l < 2^64 ->
  bv_eqb (Z_to_bv 64 (Z.lor (Z.lxor (e mod 18446744073709551616) 18446744073709551611) l)) (Z_to_bv 64 0) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcU2TopU ()) [] "#$u6p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%,!sD$!sH%9O1S1:O2S1;O1S1<f1O2g004LS1=f1Q1;O2!s7%hS1>g005AS1?Q10f2g005[S1@!sx$5!s{&S1AO1S1BO3S1CO1Q11Q!u#$69S1Df2O2S1EQ1=f2Q13Q!tm$!sb$!s%2!sq&F!tu,GO1S1HO2S1IO2S1JO2S1Kg006WS1Lf4!sn:!s%~!s%dG!uS'!s$~!s$6S1Mg007>S1Ng007^S1OO1g008JS1PQ!s3'jS1QQ10!s3$9HS1R!s3+fS1Sg00:JS1T!s;';5S1Ug00;TS1VQ1Vg00<4S1Wg00<TS1X!{&%=?S1YQ10Q1DO2S1Zg00=bS1[Q!s<&MO2S1\O4g00>IS1]O7g00>iQ!t6&Q1WO2S1^g00?Kf!z>%@=S1_g00@WS1`g00A7S1aO2Q1?Q!s6%Wf0f2O2Q1aO3dg00BC!tO%f1O3O4S1bi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1=Q1D!tz&cf0i237__arith!sG$3O3!{Y%Q1Dg00BbS1df4!sV&eO!sf%e!s6$!|d$CBS1fQ1df5!s:$!{,$8!|_'8!s%~!s%o9!z4E!s$yS1gO2!x?$!s%%!w?&Q1ff1f0!w%'`S1hQ1E!sB%f1O2S1iO2S1jpB1000Q1hQ1i!sD&0O2S1kO2!so,2f1O2O2!sR%S1lQ1j!sC,3f2!sC,g00D9!tG%f0n20010!s#$12!s-%0i241bpB0124i251a!s1$5!u3'lpB1124!s+$5f0Q1df7!yO&mQ1gg00D^!tH'mO2S1n!s4'gO2S1o!uD'o!s='df8!sf&p!tq'Q1nQ1_!t=$fQ1p!sa&q!|@&0f2Q1qO3S1reS1sQ1rQ1N!~q$Q!~y&Q!~t&Q!~o&Q1S!}U,UQ!~[$Q1WQ!~Q$Q!~A$E9S1t!~A'!t=$uO4Q1]O7Q1^Q1b!}/%!|{%!|r'of!s7%3S1vi265heq_a!s8$6i272_H!vX$7!ub$sQ1rp-!va%!t{1g00E`S1wQ10!xd%xQ!#4v+F>S1y!u27g00FbS1z!uN9!ueAQ1tg00GFS1{!s7$6O2S1|!ue&S1}g00GiS1~!sk7f3O6S20O7g00HMS21Q1VO1Q1}O8!vG;i284__x1!v+$8i294__p!s4%9S22!v4'1Q1kf1O2Q1i!xt%!yy$8!s+$9S23f0Q1=Q1df:!yE%2!#4^$Q24f5O3!wO%!wC%!w=%O4O3i2:1H!s;$:Q1keQ1k!yX%!yn$m!xW$Q1DO3S25g00Ho!z'%f0O3!sN'!z;$3g00IPS26f9!#5V%>!sF'M!sf&7O1S28!z^&:g00J1S29g00JNS2:Q1Mg00JkS2;!u5&!u/$O2O3!{X'L!s?&Q1c!#3$,df;!ud&<!#7<$2<!s6&=!~--KHS2>!sP&!vC$!td$2S2?!sq$!s7%df!sa'@!#3?$2@!sL$!sn/oS2A!sM&Q27!uZ&2;f=!t%&D!t~'g00LUS2B!s@'!sS+1df>!s9$f>!uR+2;!s:&!sG&?!tV&CQ10f5Q1_g00M;S2Dg00MaS2E!#:Z&!v+$eS2F!#C$%kQ1=f!#<q%2GO2!#3''f1!}k%2H!#3&';Q2HO3S2IeQ2Ig00NBS2JQ17Q1HO2S2K!#;i&7O2S2L!w6'HO!#<&'IO2S2M!#6O%2N!s/'O!sQ'!s_$Pg00NjS2Qg00OFS2R!t0%f1O3pB!#6K$;2H!#6A$;S2SQ2PQ2Q!si'!t1$T!{T-;S2UQ!tu&:O2S2VQ!tj,:!tj,;!#88'2W!s/'X!t&&!tR&:!tR,!tL'Y!tL1;O2S2Z!tL1[f1Q1_Q2DQ!wL&7!zi%LeS2\O1Q2Wf4Q!s0%N!}o'!#Ir%OjS2]Q1Og00PJS2^g00Q6S2_!sD%Q_S2`!s1%RH!sZ$@!#Gf$2S2ag00RiS2b!sF%SRS2cQ!s%'g00T1S2dO1O1S2eO1S2fO1S2!x]$hO3S2iQ!t3$Q!t-$Q2aQ!so$Q2fO2S2jO3S2k!s9'dO2S2lO3O3Q2^!s]'!sA%cQ2g!t]%m!s?'hQ2jO3!~\$TP!sT4dO1O2Q2l!sF$U<O2S2n!vK%]Q1O!t--!tn+!tU+eO2S2o!tU2!tE/!sB&!sv%!#8~%!s9$!#9&+UhS2p!vg$!#;2$f1Q!s6&wQ10f3O2S2qf2!sE'O4O4!#;U+!#9I7Q!#9`;VFS2r!#9`U\g00VjS2sQ1Z!#9U%O6Q!#9&'!sb@|Q2sg00WQ!y'%X4!sx%Q!#:R%AO2S2tO3!s6'8!yd+uO3!t:'8!t:,y!u5U2uQ2sQ!#>F+!srB!v@X|!t1$!#?\$BO2!vC6!u/:!#>7Tg00XW!s-%Y:S2v!tB$!tH%7O2S2wg00Y]S2x!#GP$3S2yO2Q1tQ!#>Y'!uBD1[Q2y!u:'!vO-!#?085O6S2zO8!s$%!#>|:!#>t&<4__x!s4%<i2=4__x3!s4$=!#?0$!#4<-Q27g00Z;S2{!#<M&?Q10f1Q29Q2:Q1Mf3O2f2!#<n-!#E/&gO3Q1CQ!s`,!#<z$<f3O2Q1=f3!#Vj%f7!#68'!s+5!#@F&<!s+$=!#@R$f0Q2{f:f9fIf?f@fFfGO8!#@F$i2>6__sat7!s6$>i2?!s6%5!s6$?i2@!s6%4!s6$@!s<'A!s<%6!s6$A!sb%!#A:$i2B2H!vg%Bi2C1r!s1$Ci2D1q!s1$Di2E2H!#Ah$Ei2F2H2!s2$Fi2G2H!wC%G!sf%!s+$:i2H1E!s1$!#FV$HQ1>Q25O1e!#AE'f1!#AD%|O1S2}eQ2}!wZ'=!#LC&2~!#?z$!#YQ&!#K~$Q1=g00ZXS30f3O1f2O2S31!#:y%32Q1=Q30f2O1!#DP$!wM$!sd$2O!sQ$!x5&S34Q3!t+$4!sF&3!#@o/[6f2f1f0O3S35!#Ll8!#;y,4!#Lh$S36!ym'~Q34!xS-!#Lt%S37f0f3Q1H!#K|,d!#DZ%S38!#@&$39!#@&'3Q39O3S3:eS3;Q3:Q2KQ2OQ2SQ2UQ2VQ2XQ2YQ2[g00[\S3<!#Au'2Q1Df>!s0'!t-&=!#D[+@!s9&>!uj'!{'&26!#BS%Q!#Ez'@!{r+Q2;!s_&O2Q3>!#Ek0!s?%!#Ek2A!t6&?!#?y$3!t'%!#N}'2>!sH&Q!#EX1B!s^&!#EX%3!#EX0Q2A!sH&!#ES/C!s[&A!#EV,Q2B!s>&!#EQ/!v1'Bf!#F$-\MS3Cg00\iS3D!sJ+EeQ3Ef4Q2FO1S3F!uV0E!sJ&G!uV&G!uV&S3Hf1Q2QQ2Pf:f0f1O2!y:'IQ2PQ2Z!y$'Jf;Q2\O1S3K!#Ak%!s[$?!s[1L!s[$T!s['Mf@!s[&NQ2N!uJ$!#R72x!#=[B!#9}]!#=:+S3O!#9xC}!#=_IZQ1[!#9:+S3P!#8<DS3Q!sa$!zg$0!#3Z$3R!#7:'S3SQ1i!#3Z%2!{Q1!#6{$S3Tf0fGfEfF!#P%/?!s+$@i2I2z!#^H$Ii2J!#6C$!sH%Ji2K!s6%!#5e$K!sL%!#5_$!tA&?O2ei2L2H!#74$L!s+$!#5q$F!s+$!#661M!sw%!uY%M!s}-J!t]%!s+$!ti%6g00^4Q30Q39O1g00^YS3U!s6$8O1S3VQ30Q1gO1S3WO2Q1Hg00_6Q38Q1gQ!#3R%2Q23f0Q2=Q2<f6!#Ry0!sJ&1v!s5%O4g00_YS3XQ3VQ3W!sw%`=S3Y!sz$DO2g00`]S3Z!|s&!s<%3S3[Q1>Q3[O1O2Q!sD+24!sD&\!sD$\O!~Z$30Q2<O1Q1HO2f!xE&Q2<!sQ&]g00a=S3^!xa$D!#8|%30f0!sY&i2N1z!y/$N!#6^+2@!#6T%_!#6T'6Q3_O3S3`eS3aQ3`!#[\bQ!#fr+H!#By'!#[T<=!#PO&!#[\'3!sN%6!uz&1D!uG&S3ceQ2@f0O6i2O2e!#9d$O!ug%>Q3]O1Q!#9g'11Q32Q34Q33!v6&4O1f3!#62'35f1!#:fJd!s},32!#:f6e!#`_$!#U'$S3f!#:q/3f!w9&g!w9+7Q3gO3S3heS3iQ3h!#:g:Q3<!#8J'!#bv%fBO2Q!#:Z'3BO2S3k!~$/S3lQ26!#8L'm!#:Y+D!#:Y/!#V%'3B!#:Y+S3nQ1L!#8:'oQ1cQ3H!sB'pQ2>!#82'q!#:C2F!s?&r!#:C%r!#:C/S3sQ2A!sK+t!#:I/!#8v$S3u!#:I,S3vQ2B!sA+w!#:O/H!s<&xfH!sV,yQ3CQ3D!sC+zeS3{Q3zQ!#:D1I!sF&|!#:D%|!#:D'}!#:D$3IQ3JQ!#9x,3LQ3MQ3N!#Tl0!|52!#PU$!#P[-!sz$~!#P[-S40f!|_+!#PhD!#9ED!#:UW!#Oa$FO2S41!#:`/S42O6S43!#Of_1ZQ1tQ41!sz+4!#NTZ}!#Lq:4O6S45!#MA,!#;d$!#;hD!#Lv$!#Lh23S!#L6+DO3S46!#L6,!}'$3O2S47Q11Q47f5!yN%1Df4O2S48!#<61!#L?<9!#eb'Q!zA%4!#Fj$fKQ49fEfIfJfLO7!#9o,?!#;0,!#<;$!#;B$!#<M5Q3|O2e!s8$!#<HA!s+$!#<>AQ3iQ3h!#k@8!#B+E!x@:20!#RjF1\!yQ+:!xR-4:!xLH!xF+1f1Q!#ct$=f1!w-$!w]4!wW$!~u$2CO2Q2Cf:!#>60O!#@9$:i2P2NZ!t-$Pf0O1i2Q1si2R1ei2S1nn211112Q01021112R1112S!sa$QQ3dQ!#8o$g!#8e/24!#8e$4;!#8e'4Q4;O3S4<eS4=Q4<!#<xgu!#<pIg!#<p+!xq&!tRgu!x?0!tR@g!{r%0!wF7O5O5!#=]%3O!#>L%4>e!sE'Q1J!va%g00a[S4?f3f8O!~+'@!#7W&1!#97%4?!#wn$S4!#M2$!~6$6Q2|!#:K'4BQ11Q2|Q3R!wd'Q4?!#x|$S4C!t#&D!#3&%4D!t&+f3!sB&EQ46!#SH,b8!#y1%!#?[:!#?U'!t{&4B!#?I-f0f5f:f1!$#f%?!#lp%D!#q#&f:!s3$O2Q!#CI$!#?6=!#Q:%4F!#51%AO2S4GQ!#Rm-!#>z%4H!#JB0S4IQ26!#?w&4J!#?@+C!#?@+3AO2Q4H!#?9,4KQ1L!sz+L!#Rr%3k!x>$!ss%!w>,MQ2>!#?e&4N!#?I/!#Pd$2Q3G!#??04OQ2A!#?}&4P!#??/!#?U$!#?<-4QQ2B!#?m&4R!#?</!#?R%4SfG!sV,T!#?<%!sC'UeS4VQ4U!#?</3x!#?2%x!#?2&4W!#?2G!#6`9!#?2/x!#>q-!#>}N!#7+942Q20!#eoD!#>ED!#=p,45!#<mK9i2T4__p!s:%T!u{-1Q3Rf1O2Q2|!#Qk+4XQ1Ef5!#<M?9!s+$Tf0Q2{!zQ&O!xc$fJfDfHfIO6!#3\,!#<CH2{!#<;k!s+$!#|>%!uk$HQ1>Q4@O1S4YeQ4Y!#4O,!ye$4AO2!s4$EQ1iO2S4!#su%!s:$iQ!$-A,4C!{n,[Q4Z!s='?!$-;3cB!$-;>!#406[!#404!#:],<!#:]%\!#:]'5Q4\O3S4]eQ4]!#GNB3~!{0P}!#lHu!#F$%!#G5%!$?>%!#Qg&S4^Q!#E9/!#E{<4^O7!#EQZ1k!xV%!#jE$!x`$47!#Z96!#Du3f<Q1IO2f<f7f6f9O!#ii$!#;~&!s-%:!x},4f9!#OT$6Q37f0Q4?f6f;O2S4_Q1H!#9,A4FQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4TQ!#5k'!#5PF!y1@!#w@+40!y1g!#M\x2t!#a324`!#MNe2t!z?+a!#LMY!yq,4XQ4E!#L:24O2Q!#K{Hf0fJQ4?fJfOO2fEfF!#6IY!#E8$4?fBfGO2!#Klo^Q10Q3UQ30f6O1Q30f;O1O!$/X$=f!#\q$!v4$NQ3X!sL1!{]$!#Hj$f7!s3$!#Z%@jQ3lQ3mQ3nQ3oQ3pQ3qQ3sQ3tQ3vQ3wQ3yQ!#Vm'!#VHFQ3QQ3Tf0fKfIfJ!#eF6!s+$!vuBfC!#O\s!}P7!#OYE!#{'Ev!|G$wQ2xQ1GO1S4bO3S4c!{X+d!#?6+d!{RC!xQ,IO2S4e!#OM%!s3$f!{2/f0f9f6O!#hf$!#Jv1Q3Yf;Q1D!#ec,!s6%3S4gQ1>Q4g!#f$/f!#eT%4h!sC$hO!#f#%f=O!#e~0f=!sO&iQ!#ex/1!}M$eO!$:j,4?f;!#wE$DO3O!#>A'?f<!#=X$Q4>i2U1P!uD$Ui2V1N!s1$Vi2W2H!$DF$Wi2X1l!v7$X!#?,+!uN$2MO2S4j!t>0:!sA%!t?3!v$%O!$8-+Q3!#gU%4k!#=|'<Q4kO3S4leQ4lQ!#f&'3ce!tM$U!s+$V!s+$Wf>f0f;f5f4O9!s8$!#f''4iO1!}4+?!#d^0>!tB&m!tB+:Q4mO3S4neS4oQ4n!#LN>!#J#$!#5B%E!#d[-4SO!#x,3!#J?%!#L8'G!#L8,uO2!sZ$!#w~-!#I|$Q1cQ4!$8P%Q2>!#bP%!#Kt0|!#Kt%|Q!#wR2!#b^$!#Kn/J!#Kn2Q2B!s;'!#Kh-K!s9$fK!sM+!#Kb$!s=%S4peQ4p!#cu2L!sC&q!#Ki$4q!#Ki%!#crO!#Ki@3~f3!#Ki/!sC&q!s=/!#cuf!#;Z,!sH;`!#LFo!#EDQ}Q2z!#bu7!#DNO!$0i63SQ4!xw&f!#s4$!#M9,rQ4r!{X&5O2S4sQ11Q4s!#XR$=Q1Df6!#E&3!#><C!s+$=!#EH-SQ1IO2Q4?fNfSO2fNfS!#c<&fMfPO:!#6a,!#:aNK!#:an4oQ4n!#c?u4d!#bj-d!#bjT4eO2Q!#:90!v{+4GfA!$I0$!#bZ6Y2NB!sv$Yf0O!#\/$12Q00!#bK4O5Q30Q4_O1g00cff6f;!#IQ%!v+Y!#H&,}!#=#Gk!$PU1f0f8f7!#<k0!#K3&!#|_%1=f=!#L9$=!#eU4O!#=A+1=Q4?f5f:O2!zF%!#<G$4!#9-$!$`a%dHS4tf0g00deS4uQ4bg00eOS4vQ4bQ1DO2S4wO2S4xO2g00f5S4yO3!#DP&!#=@-?Q1`Q4tQ4?f7f<O2S4zf0O2Q!sV-1!#Td'!sS&!#Sh$!sI$!$7C+2f1O3O1S4!#HU'!$7]'f0!#<o$!se'2f1!t0+!~8%|Q4{!sF,3f2!sF0g00fU!$\B@Z1y!t|$Zi2[1x!s1$[!u/&4|!wj$!$0J$[f0Q4z!#oR$!#PK&4xg00g6S4}Q1DQ!#~[I!#T6\!#Ma&!#iMF!#Dc'!#g{=4j!#gs12O6Q!y&$Q!x}%4_O2S4~O2Q4}Q4_!|8_!#F9,!|ZF!#VI<d!#VIF!x'$eQ1iQ1K!#7d4!#U3$8f=O2f2!x<+!uz/!|;'hA!u|$~Q4wO3!ym$ei2\1R!sQ$\!s+$U!s+$Vi2]2A!s>%]i2^2AN!s2$^i2_2A!tp%_!s+$5i2`2E!#7J$`!#D3$i2a2N!#DK$ai2b2H!s2%!$cq$X!s+$Ro").
Qed.

Section Pro14.
  Context {rc : runConstT}.

  (** the prologue, from uncompress2_z's entry to inflateInit_'s: the frame, the four argument checks, len and left
      read, next_in = source, avail_in = 0, the three hook words *)
  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32720 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    0 <= slen < 2^63 -> 0 < dst < 2^63 -> 0 < src < 2^63 ->
    (forall (m1 : mem) (j1 j2 : list byte) (a3' : word),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegs m1 (bv_unsigned sp + -160)
         [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 AddrU.d_lit_zlib_version)
                            (Z_to_bv 64 112) a3' a4 a5 a6 a7
                            (Z_to_bv 64 dst) (Z_to_bv 64 slen) (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcU2TopU ()) [] "#>:Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp'2p'3g00hnS10p-0pB1000g00j5S11g00Y]S12g002]S13Q!s%1g003BS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g00jXS1<Q11Q12Q16!s\%=O1S1>!tE%S1?g00k:Q!t@$3gS1@!t7$!t/&AO1S1BQ1;O2!sk'!t3$CO1S1DQ1;!s%qg0!ta$EQ!s%4g00kfS1Fg00liS1GfTO2g00n0S1HQ1GfUf7g00deS1IQ1:fQO2O4g000iS1Jg00J1S1Kf8g002?S1L!vs1@!s+'!s%8!v$&MO1S1NO1S1OO1S1PO1!s>%Q!s/%!s$'S1RO2Q!tS%RO2!ts$5AS1S!u:%BbS1T!sE&SO2Q1LQ!x%%U!sP$69S1VO3Q1J!sJ&!u\%1bS1WQ!u,&!t^&X!s6$!tt+!wo$Y!sA%ZO1S1[O2S1\!se$o1S1]Q1GfYf9g00OjS1^g0106S1_g011:S1`g00eOS1aQ1:f6O2O1g007>S1bQ1_O1O3!vl$4LS1cQ1Vf:O2Q!uI$Q1Tf;!tX$!zD$dO2Q!u7+Kf<Q!s8%!tU$12>S1e!uQ,YO2f=O2!sQ&=!sQ$f?!vQ&0NS1f!sA$Vf!z:$cf;Q1WQ!um&!{J$gO2S1hO2O2Q!uU%_f=Q1^Q1_Q1`Q!uA%;O2O1Q!u<-Q!u7%>!u7/?Q!u/3@!u/,Q!u&/_O2fA!u&+A!u&%E!tQ%!sM%KfD!s<%B!sM+B!s7%D!sM%!uL'!sm$cfA!uL-PO1S1iO2S1j!sR+!t|$G!sR%GQ!s?3F!s?%F!s?+?g008JS1kQ!~D%lQ1l!|i$FQ1Gf3O2Q!|=%4fOQ1K!uL&!tA$mg005[S1n!#3w1!yq&oO1S1pO1S1qO1S1rO1S1sO1S1tO2O4!wG&5!sz,jO2S1uQ1tO2!wZ3MO2S1vO1!s>%g012X!s@%Q1VO2S1wO1S1x!sD+3\S1yg00SRS1zQ!s%~!s%`g00T1S1{!~d'|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27!#3O0!#3W'28!s959!s95:!s93!sA,;f4!wL0wO1S2<!s7&!s/51yQ28!yB%!sY&f\!wt'Q1`f]!s3/^!s3/c!s3/d!s3/k!}<0!s$;!y^'6fO!yK3LO2S2=!sl/S2>!sW+7fNQ2>O4g014`S2?Q1^g015cS2@!#95$O2S2Ag016CS2B!#9K&!zj'mO2S2C!zj%2CO4Q1bQ2AO1S2DO3fqf8O3g016cS2EQ1Gfrf9!s7$7fS2!|e$tg018fS2Gg019gS2H!{5'L!|Z4@!#9j3!#9p'oO1S2I!wz'JO1S2K!s4'L!xC22S2M!t3'!u<'oO2!u9$O2S2Nfnfmflfkfj!v^&SO2S2O!s3&QO2S2PQ2N!tw1!#9C'!tw/!u1/7O1S2!#;71!td1R!uq:MO1S2SO1S2TO!uH$UO1S2VO2S2Wf7fgfffefd!tm&TO2!s0&OO2S!~|'fPO2S2Yf`f_f^f]f\f[fZfYfXfWfVOOfr!tI4@!s/4!s>56!u2%S2ZO1S2[!s4'\!uS3S2]O2S2^fqg00HMS2_Q1;O1S2`f:g01:hS2aQ1GO1O7O3!#B9$!s+Gi203a3'pB1120i212j2!s2$1i222j1!s2$2i232m!s2%3g01<0!#99%KO2S2b!#9I&!xs$eO2Q1hO2!{F$fQ1JfLf0!#8s$0!sI&fO2S2c!#9>%g004hS2dQ1SQ1>g01<KQ1Gfkg01=HS2ef1O1O3Q2_Q1=!}q$1g01>FS2fQ1=!s%$!s^&>`Q1GflQ2ef2O1!|-$?_S2gQ1=f0O2O3i241bpB0124O2O2!uu'51a!uO$5O2fCO3Q2bg01@AQ1^Q2AQ!}b/2c!}X&cO4Q2DO3S2hfjO2Q2?Q2hfjfj!tD$AI!u7$O2Q!}d%kfk!s>$BQ!to$fN!u}&hO2S2i!#88U!s%~!s%~!s%~Q2;!|<5j!s1,k!sD5l!s95m!s93!s$;S2n!s1,o!sD5p!s95q!s95r!s95s!s95t!s95u!s95vfF!ze'bg007^S2wO1Q1kQ2wO1g00UhS2x!#Iw$E`S2yQ1Ef2O2f1g008jS2zQ1EO1O4g009HS2{!s5$g00F>S2|g00:JS2}!s;';5S2~g00;TS30Q30g00<4S31g009fS32Q!sQ&Q2~Q!sG$Q!sB$<TS33!tR%WQS34!s1%GFS35!u0$4O2S36g00=?S37!s9$RO2S38O3g00E9S39Q!sQ&!#KK%2S3:!u&$>IS3;O7Q2_Q30O1Q!tR9Q!tM$Q36Q39g01CXS3<!s7$:Q!t>&LQ1sO1S3=O2S3>O3O4Q3;O7O8g00>i!sz+3!tI$?g00?Kf0f2g00@=S3@g00@WS3Ag00A7S3BO2S3CQ1SQ!s9%Wf0f2O2Q3BO3dg00BC!tC$Vf1O3O4S3Di264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x2!s4$:!x}'JQ1Kf0!vh$f1O2Q1Jf1g01D;S3Ef2Q3=!#5a+pB1129!s+$:f0Q1mfOfFO3i2;7__arith!tE$;O7Q1f!#I<%lfNQ3EQ2ig01DXS3FQ2vO1S3GO2O4Q2fQ!#Iv%]Q1GfmQ3EQ1mQ3GO2S3H!#Cs,v!#8q$!#B7'3IO4i2<4junk!uF$<!#K<'!tE$mfOQ3H!t05n!t0$u!t0$Q3IO4!sc'Q!#A^$oQ2GQ2Hfkfjfifh!#>4&fcQ!#=z'NO2Q1vQ2=fbfa!#>%8fUfTfSfRfQOOfm!#>39!#>90!#B#$S3JO1S3!s2&!#B1-2S3MflQ2`fnQ!#=],f0!ug&ofQ!uQ$IQ1:fkO2Q!w$9q!wS$C!uv7!sO1r!st,n!st&!sV-!vL&s!vL&o!#CR+!vT%Q!#CN'RO2Q2PQ2Y!vg'!vT?OOfqQ3MfpQ2`fr!u^3!ti't!ti,p!ti/!#54$Q!#5/-Q!#4w$!v]$NQ!#4d%!~[B4!~a'!~P%tO2S3OO3g00VjS3PQ!~q&6Q!~^-Q3?Q3D!}L%!}@%!}7%!}/%!sn$!#Tx$!|y$tO2Q3Ef0!|k%3!|e%!#A3'rO2S3QO1!|Z%!s_+!sD&qO2S3R!sj'Q3R!sk&g00a=S3!sS$3EQ3Q!s>$!sa$!vS$wf0!|]03!|]/O4i2=1z!t|$=f1Q1KQ3Q!uq&Tf0O6!sk&vQ3T!sl02!sl1Q!tN+!t{%sO2S3U!tX,!zh$xfZf0!y_&=f7!t;$U!t;&Vf1O6!sN&wfYQ3VO4g01E8S3WQ1GfyQ2Hfuftfsfrfqfp!z8%!z%&YO2S3!}\'XO2S3Y!s3&WO2S3Z!s3&VO2S3[!zl/!zY;OOfwQ3MfvQ2`fx!zM'g01FDS3\Q1C!#]v,!#I<4!#Ke4!s>A3!sq-NO1S3]!#=[13^!s3/_!sD1O1S3`!s95ag01FgS3bQ1CQ3aO2O3S3cg01GZS3dg01HFS3eQ3\Q1BQ1XQ3b!s/$LQ!ss$2O3!sA7_!sA-2!u2-!#a,$3fO1S3gO1S3h!sU$^O1S3iQ3bQ3hQ3i!tR%jO4S3k!v_$5O1S3lQ2Gg01I2S3mQ1;Q!s+@g01I!#LK%3nQ2gQ1;f[O2Q3nO4!s5&kO2S3o!s8/oO2S3p!sm'!s]'c!s]&S3q!sP+!zu$r!tE1!sV'g!t50Q3YO2!sI3_!sI&O4S3s!s{+uO2S3t!uH7!s^'i!tY+u!s8&mO2S3v!sN3a!sN+w!t++!~u$x!s~9e!sV+y!u+'[!u+5]!sL+zO4O4O4Q2`!wL=!s\'j!w<1nO2S3{!sK3b!v/+!s7&rO2S3|!sx9f!w#2Z!ty5^!sv+O4S3}!sP&!#Vj1tO2S3~!#3^$40O2S41!sp,!tG7h!tG2X!tG5`!xH,42!s:&pO2S43!sy9d!vr'4!up'lO2S45!sN3\!sN+6!uL%O4S47fw!#WP6@Q3LO1S4!#_Y+2S49!#4R1O7Q3@Q1<Q1DO1S4:!t6$DQ3cO2S4;O2Q1SQ4:g01JLS4<Q1GQ3MO2Q4;O3dQ3@!#Ee$f5S4=O2S4>!#Ex&1KNS4?Q3cO1Q4=!sR&1<Q2@g01LNS4@!#]^$4AO1S4BQ2gQ4AQ2BQ!s?$Q3kQ3lO4O2S4C!tR&Bg01M:S4D!s{&CO3dg01MkS4EQ!#p~%1O4S4FQ10Q2G!zP=!s+$46Q45!x4%43Q4!z0,!xt$GQ42!s8+vO2S4HQ3}O4S4I!{SB!#3P&3pQ3qO4Q3rQ3sO4S4J!st&!yw$K!s]1u!zW/fZO2O2Q!}i$!}_,yQ3vQ!}#%S4LO4O4fxQ49fwQ2`fy!#A7,2i2>1tpB012>g01P<S4MQ3eftg01PdS4NQ3hQ1:Q3jO3O3Q41g01QOS4OftQ3h!s=%5Q!#<3&!yr$!yK4Q!#:r8!#]37@!#;>?9O1S4P!#9~,4!#_x<!sI+RQ!#:D$4RO2O3S4Sg01RXS4Tg01SDS4U!#:%5!s~$!#:D,LQ14O1!sF-P!sF,!#:+$!u<35O1S4VO1S4W!tW'XO1S4Y!#:N%4Y!t\%ZO4S4[Q3lQ2GQ!}R8@Q!}J1\!v}$g01T0S4]fxQ2eQ1KQ40Q3FQ2uO1S4^O2S4_O1g01U4S4`fuO1O3S4a!xh,S4bQ3@Q!}y+4SO2S4c!}y'Q!}t%49O2Q4cO3dQ!}d'Q4?Q4S!}_/!}G5!uG$!}G%d!}G'Q4D!s^&d!}B%V3S4eQ1G!tb'fxg01WDS4fQ1:Q41Q!z;+4ZO3O3S4gQ22g01WiS4hQ2!#ya&uO2S4iO2Q4aQ1?Q4F!#3=$XfS4jQ1?O2S4k!ti$jQ1?g01YOS4l!~6'!}W-!}&'!#8?+4i!#85%m!|r$!|W,!tp%9!sP&3lO2S4nO3!|m$O5f0O4O2i2?1x!|g$!tb$10Q4bO2S4og01Z8S4pQ1GfxQ4!#Ge-ug01[IS4qQ1=Q2uf4O!#nI,yQ22Q!sA&2g01[hS4r!sO-3O2S4s!#n%-S4tQ2uQ4sQ4gfug01\FS4u!tF6v!#p4$!#Rd'4vQ!sa%22f1Q3CQ3@Q1k!sD$Q4!v0$wO:!#8X&_O1!vW$_Q4s!#4:$@g01]TS4xQ22O2S4yg01^3S4zQ4gQ1KQ3~Q1n!#{}$4{O2S4|Q4_g01_AS4}!wQ$g!wK-0!|:$S4~O2S50!s?&4|O2Q!sS5!y$$Q41O2!|o%2Q50g01__S51Q41!}/$ZO3g01`iS52!t''O6g01b:S53Q1E!xq+O1S54Q4~!u%'KQ1t!s}&S55g01bWS56Q1EQ55Q4~g01c3S57!sR$!sO$3O4O6!t&$cVS58Q3~Q4{Q1!vx$3!|7%{O2O5O5O<g01d]S59Q4oO1O;Q!wn-!wT4!#;|&eeS5:Q4v!sB%O3Q3BO3eQ4wQ1S!wv-g01fnS5;!sP-O3eO:!#N;%!t2%tO4g01h4S5<!#7r%m!zW/!z7'uf5!zR<Q!zM+5!zM%!zJ05=f0O5!#~C'Q4mO!#~d%Q4mQ3Fg01i?S5>Q5=!#5@$Q!$$o$g01jGS5?Q1Gfz!#5B%!#Bk'vO!#rW$S5@Q4^O2O1S5AQ1`fwO1fUg00\MS5Bg01kXS5C!si%5@!uO96!uOF6!|v&5D!uR1EQ2uQ5Dg01lfS5F!tP&O1f1!|455DO2S5G!#5n$!sA&g01miS5HQ!sp$O2Q5GO3eQ3@Q4xQ5FQ5DO1O2O:O7!$$]$Q4]fzQ5Ag01nnS5I!t?+O3O2g0202S5JQ1Gf{!vJ,w!vJ+K!uw97!uwF7!uw'L!uw1M!uw$LQ1`fxO1f2!um6LO2S5N!um0Q5HQ!sa$O2Q5N!uh1L!xr$5BO;!zf%Q4]f{!xn&5K!x\&Q!uq%x!uq%Q5Kg021=S5O!s}%!sB'3O4g022CS5P!v-,x!v-+QQ3GQ4^!zC$23PS5RQ1=!t%&y!zK%!uJ%CO6!z|&1KQ5Q!tS%2g0240S5S!t%,y!t%+T!t%+Q!s|/z!s|'S5Uf3!t#,!{A$5T!t#$Q5U!{k&Q!#3l$!t,+zO2S5V!#4?&!tR$!sa'V!#Z`$4^O2S5WQ57!s9%Q4^!u{&5=S5X!#[C%5W!sZ&4{O2O3O1Q2_!#~<$5YQ1<!s1&Zg026>S5[!}00|O2S5\!t</]!u[3}!u[,^Q5\g027IS5_!x~$!#5Q$S5`!s4&1VO2S5aQ2_!#^~%!s-&5YO5S5bf3f2g00D^S5c!u3']!u3$\!so&dO3Q1f!#]l+5]Q5!te$!yG%\!t0$O3S5f!#xI$NjS5gQ1fQ5gQ5gO2S5hO2S5iO2f1Q5cQ5fQ5iQ4}!su,!$5,$KQ5d!s1$S5j!t$'KQ4{!s:$O2S5kQ!#9<%!#wc%f0!sU&l!#H4$S5m!tk$df1O6!xH&5kQ5j!ws$\!sq&3O4O6!tV$gQ5hQ5B!s2'g!s2$BO4S5nO4S5oO4!xF$8KS5pQ5\!t&$eQ5bO4eO7g029LS5q!v,%!sE$b!sU$:QS5rQ1Gp+01B!xG0}O2S5s!z}&!yu%S5u!xA&~O1O1S5vQ5sQ5bf_!$-%2]!$9&0S5wf0fQQ3SQ4xQ22Q4x!$8;+`Q3FQ2!y5$x!{#+!tR%~O2S5y!tR&z!tR&{!#8~'5{Q3Ff0O1O2f`O2O2i2@1n!v}$@g02;]S5|!sQ'u!zT-v!zK%!uX$~!#~j%!}'+!#=q$Q5}!}'&S60g02<DS61!x:'JQ1Ef0!#CZ%!s4$Q1Eg02<iQ1Jf1f0O2O1i2A1y!sJ$A!sP%S62Q5~!t5,!sj-4YO1S63O2S64!s>/5}O1S65O2g02=GS66!yg-!yp,!t\0!s19K!sS&3@!tx%=m!u'+>PQ1K!u'&4O2i2B1m!s]$B!vg%S67Q5uQ64Q!tM_67Q5tQ5t!#@~%5!#35$Q63g02?4S68!y%$!s{'3FQ3F!ss:4x!sj&!xi'!v|'9Q2uQ4Y!#B0&YO2O<S6:OBQ5}Q65!s>&65!#9p%E!s=%O3eOBQ1hQ1h!sH&!x~%!#3F$hQ1hO3eS6;O<f3O4Q60Q!yj&VQ!zH+!#8U$z!#Ev$6<O2S6=Q!yE=62!sY$V!t>'VO2S6>Q5{!sm&!xw%?!w6dzQ5z!w6'z!w6'Q6:OBS6@O<f5O4Q6=!uF$f!u>,!}0$p+01@O2S6A!}3%6BO2S6C!|5&6B!#v@$6D!|0&EO2Q1fQ!sG0=!|N&O2S6Fg02?YS6GQ6CQ6E!sO0!u--3=O1S6HO2S6I!sb$g02@BS6J!s]$CQ3@p-0Q6!#Zz$!s1%Q6CO3eO3!w5A6DQ6I!vnc6B!uN$!y\%!v-$KQ3GQ6HQ!z|N69Q2vQ3=!{&'=!zd%L!zB+6;O<O6f9O4Q!vU$@hS6M!#<=-p+01BO1O1S6NO2S6OO1!x'&3FQ6OO1O2g00[\S6P!x:,!t}$QQ1U!zp+6Q!z{,UO2S6R!s4'T!s],DO2S6S!sG$!#}:,!$Sp$NBS6TQ1XQ1iO2S6U!$Gu$Q1XO2S6V!ss'iO2!s?'j!si'S6W!s/'X!sN'!s\$YQ5gg00OFS6Z!t$%f1O3pB0000i2C2Ha!vd$CS6[Q!sS$!sd'jO2S6\!$#',CS6]Q!tm&[O2S6^Q!tb,[!tb,\!tb,_!s/'`!t&&!tR&[!tR,!tL'a!tL1\O2S6b!tL1cQ6Pfh!#>j%JQ1Vfh!w6,dO2S6d!w6+fj!#>s%!w$/Q6Pfk!sf/kO2Q!s[/m!s[8!ui%gO2S6e!ui-g!ui,!}g$f!uc'g!s/'h!ul1g!ul5i!ul1!sn$j!ul1kg00IPS6lfn!u1%!$;\%EQ1dQ1VO3S6mO1S6n!s<%foQ1Kg00JNS6oQ1dg00JkS6pfo!uR&Q1T!s2+!$>Q&g006WS6q!s?&!uM'!vr$r!#4x,Tfp!s<&s!sL%6s!vP0g00KHS6t!sM&!sn$d!#73%u!$P,&dQ1Tfq!sn&v!wR%6v!#Dr$!sn-oS6w!sM&Q6m!ui&6pfr!t%&V!u3-LUS6x!s@'!sS+1Tf!tm%S6yfs!sU'Q5Bg00\iS6z!sE+{eQ6{Q6l!si+!vk'sQ1KQ!vf$Q6p!sU+|O2Q6y!v],Q6q!sB&Q!vM2t!sX&}!vM&}!vM0Q6t!sH&Q!v=2u!s^&~!v=&~!v=0Q6w!sH&!v80v!v83Q6x!s;'!v3/w!s9$fw!v0-Q6z!s=&S70eQ70Q6l!#4a+WO2S71!#5@$!z<,U!z<%72O1S73!s<'!sZ'XO2S74!v]'UQ6pQ74!#5L%Q1T!s3,!vc-!s;'!z>'UO2S7!#W},!#6E-YO2S76!sJ&7!sZ%77!#6U/Q6tQ!sI&!sx$!u#$2S78!w1'U!sx0ZO2S79!sx&:!w?%7:!w?3Q!sI&Q7!#@_&6p!sj,[O2S7;!tA&!wN/Q!s<'!s]+!tI/\O2S7<!sG&<!w^1Q!s?&S7=eQ7=f4Q3@g00M;S7>g00MaS7?!vL'O2Q75eO1S7@!vT9]O2S7A!sv&B!vT&B!sb&f;Q3@Q7>Q!sw&!#35$6reS7CO1S7D!sz/p+01!$\}$S7EO2S7F!sr$E!s]&fBQ!s[%G!s[3C!s[&H!tL&H!sX&S7If3Q5gQ6YfGf0f!#E\&5S7JQ6YQ6j!$H_$S7KfH!tw1X!tw%VeS7LO1S7MQ6gf6!sr&N!sr1N!sr$b!sr'OfOQ!s[%PQ6_f9!s[&S!s[1Q!s[$\!s['RfT!s[&SQ6WQ!#A75!s%%^Q2wg00PJS7Tg00Q6S7U!$@n$Q_S7V!s1%RH!sR$n!$@K&7Wg00RiS7XQ1EQ26O2O3S7YQ!sa$Q!s<&5O2S7Z!s:1!sc$[!s:'V!s+$W!sC&1|O2S7\O3!s6'zQ1{!t=%]O3S7^!$X8$S7_g00TPS7`!sn%g02AM!s-%B!#Cp$dO2!sj'{O2S7aO3S7b!tX17O2S7c!s:'!u123O2S7d!tu92!~n$S7e!sY01}O2Q7\O3S7f!$Z2'3g00U<S7g!yR%h!w4%Q!s/6TQ7_Q!uG'Q!tz,!to;4O2S7i!s:'!tY120O2S7jQ!tW/O3Q!tT%!$:#&!s='S7k!$:2+x!se$!s+/yQ1Ef6O2f4Q!$H8'f2!sD'!s8%f8!sN&!vq$lO4O4f1!sg05O2f3!s[:8O2S7m!$$&%7n!$;R'2|!$;R7!s=9g00VFS7o!$<,8!$<D?!$<;$UO2S7pQ3P!s7'VO2S7q!$Gl&6!$HnI:!sh$!$J>%X4S7r!w]$p!$It&N!#y&$!s3%!|-$s!$Hy,S7t!t6+!uuPQ!up^dO2S7uQ3PQ!ue-S7v!$KXL!uh&Q!uc&u!uV&2S!uc/6O2S7w!uc0x!ucC!tH@7qQ39!$AK&4!wD'OO3S7y!uR&!#|Q%7z!tC&S7{!tABg02B_S7!t]V!tQ&!uc%AO2S7}Q7uO3S7~!tv$6!$Bo'!$CjG!sa$80Q39Q7}!vR'7S81!vRC!u2X:!tqN!tc%!u_&!$<J%2S82!ts-3!xGaw!zK0S84!y>bg00=bS85!uX,S86!vf}!wv+!tfB!y-$!vV07!{wc85!tL,S88!suas!wM29!su`!{@%82Q38O3!yX$:!t$+:!t$+!w<W!|4&z!|oN7z!|o$!{\0O7O8O8S8;O8!s$3!$M[@!s+$:i2D4__x3!s4$Di2E4__x!$Jj$Ei2F4__x5!s4$Fi2G4__x6!s4$Gi2H4__x7!s4$Hi2I4__x!t$%IQ1!#C;972g00Z;S8<!#HS%!#Oo$2!#L8'f8O2f4!#K~+S8=Q6mQ!sV'S8>!sY3df8O2S8?f7!s\/@!#G<&KQ1Kf3!#aJ$8A!$%;&8B!#l<+7!#No$3O!$}Q&3!s7%7!sP%C!sP%f5!$,@$!sH$4!sH%6!sH%D!ta&:!#Nq$8E!#Mx$f6O2S8F!se&8!%$`$!se$;!#:[$8Gf9!sh%H!sX&<O2S8I!su&<!su&J!s\&<!$\@$;O2S8K!u5&8G!uX&<!uX&L!#fQ$8M!t;'Q8M!t{%;O!#Yq1!s+\!$]H'!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!#O%/jO2S8N!#@E$8OQ6pp+01L!#Sa%T!s3,p+01NQ1TQ!sS+Pp+01PQ8N!sK$fBfHfZfxfyf{f|p+01@p+01Cp+01Fp+01GOC!$UE$i2J7__sat24!s7$Ji2K!s7&3!s7$Ki2L2z!$_O$Li2M!sC&2!s7$Mi2N!s7&!$V=$N!sN'O!s=%18!s7$Oi2P!s7&!|r%P!sN'Q2H0!s2$Qi2R2H!}>%Ri2S3H1!t2%S!zJ,~!v$&KQ1KQ7!#iA%8Q!xC&R!xC,R!xC%~O2O2ei2T3H1!t$%Ti2U3H15!s3$Ui2V3H1!uo%Vi2W3H1!uk%W!tH%i2X3H1!uP%Xi2Y3H1!t{%Yi2Z2H9!s2$Zi2[2H!u^%[i2\2H!uY%\!uA']2H!t>%]i2^2H!t=%^i2_2H!t<%_i2`2H!ud%`i2a2H!tA%a!s+$Qi2b1H!s1$b!s+$!vZ%Oi2c!vq&!tV%ci2d!wR&!ts%d!s+$!wX%M!s+$K!s+$Ji2e!sO&!tf%ei2f4cstr!s4$fi2g3HB!sj%gi2h4dHa!s4%hi2i4dHl!s4%i!w_,_Q5xO2Q5u!wI+5u!s9$f_!wI$!#if%4!#y_$2g02CCS8S!s4$6!sm/3FQ5>Q5!$-q$!sw,5~!so&!$+c,p+01BQ2eQ5uO1Q5vO3f_Q5wO4Q!#{G'CQ5{!#k'+@O1O1S8TQ5yQ5bfb!#{&2_!#{&18Uf1fX!#{&8cQ!#zz&6B!#ze$8V!z=,V!#ze+c!#3^$012@Q!#z[+{!#z[+8TO2O1S8WO2S8X!#z[-6<Q8WO!#zS%8Y!#ox@8X!sY$!#nZ/8WO1S8ZO2!#t$c{Q6?Q6@Q8WQ8Z!#oQ%!t#$!#\=$!s=$!#vw-6;O<f4O4Q8Y!#v]+!v@+V!vV'!#9d%[!#vZF6>Q8!s_'63!uJe!#r\$6K!#vD,O<f6O4Q8[!#vA;AO2S8!$/C$S8]O2S8^!xb']!#vA$8_!wv&`O2Q1fQ!sG0!#vA,8aQ6GQ8^Q8`!sJ06HO2S8b!xv%6J!sH$^!#v#%8^O!#v#&!s=$!#v#E8_Q8b!vIc8]!u4$!xd%]O2!#u|&!#u;3:O4Q8aQ!#u64C!}1%cO2S8d!#u6-8d!~F$!#u1-CO2S8e!#cM%!yO%eO2Q!#t~7EO2S8f!#eO/!#Ap%6UQ6XQ6[Q6]Q6^Q6`Q6aQ!#q|$i!#9<%JQ1Vfi!#q<1!#qY$!#qq4l!s[/l!s[2n!s[8eQ6hQ6iQ6kQ6l!#oD&!#lL'pQ!#lL-!#nr$O2Q6s!#lI0!#o3%!#lI-!#nv$cQ6v!tE0Q6t!#nq'!#l?0!#mo$S8g!u7%8g!#l?3!#n|26|!#l81s!sG3}ft!#l11!#n,%8heQ8hQ6l!sZ+!uh't!uh0t!uh+}!uh1t!uh6~!uh&~!uh4u!uh8!v8%S8i!uh&i!uh4!#nY26p!#nB%!uo2w!sN21Tfx!s9$fx!uv2!s=%S8jeQ8jQ6l!#mg'!#n^'76Q!#nQ/6!#jV'7!#nI1!#mO%!#n>-!#m+$cQ7:!{U0Q6t!#m++!#ms0!#ld%S8k!u|&k!#mf4!#m/26p!#la&!#mY2<!sP27BQ7A!#mD2!#lL%8leQ8lQ!#lw:^O2S8m!sQ&n!uM%8n!v'+!#lY3!%J2$S8o!sQ&!#yD'!#lO4!%JG$S8p!sQ&!|f'!#lL$7JQ7KQ!#ki,7NQ7OQ!#kE,7QQ7RQ!#jyEQ7T!#gm3iO3S8q!s='d!#gn0~O2Q!#ia&!#g86!#jo&!sg,!#jm4jO3!#f|/!#fz3S8r!#ft8yQ1Ef4O2f2!#fn,!sJ2!#f?%5Q7lO4!#fV36Q!#fL'8s!#fLB!#cw\!#b~d1@Q3fO1S8tO2O3Q7}!#b{-8u!#[gC{!#ZLe!tX&MO!#[M&S8v!s}C!#_Eb}!#Zv1w!t?D!#^k+!#Xl2!#XhF!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!#X8<8=Q!#WR08?f6!#WH-xQ8B!#UM%8O2S8yQ!#VG'9!#UP%zQ8FQ8!%2p&:!#UV$9O2S8{!#Hw+9!~o&|Q!#U`$:!#CC%}!#PC%!$$s%1KQ8!#9S$!#Vs$!tU%!s+V!#UT^kO2S90!#6f$!#UQ$O!ta$p+01M!#57%!s8%Q1TQ!sP&S91p+01QQ90!sF$fBfNfZf}p+01Ap!#UK&Dp+0!#M&$HOA!x:$;!#Or$!#O~,L!#P8,N!s8-O!s+$P!s8-Q!s+$R!s+$!#TM+p!$JQ$!#TP+8m!$Om%YO2S92!w0+92!uM+BO2O2e!so$T!s+$U!s+$V!s+$!#T4%!s+$X!s+$Y!s+$Z!s+$[!s+$\!tY-]!s+$^!s+$_!s+$`!s+$!#SN%!s+$!#SI/!s+$c!s+$!#S3;!s+$!tp%!%:d$g!s+$!#X_$!#Ra,b!#Ra%!$KT/5xO2fbO!#Ra/p!#QA%2Q8S!s2'!#Rb,b!#Rb%8U!#Rb&!sx&8X!sp&!#Rb1CQ2eQ5{O1Q8TO3fbQ8UO4Q5cQ1!$RT&6BQ6BO3S9!$Rh,6AQ1K!s+$VO2S94O3S95Q5hO2S96O2Q5gQ5cQ93Q96Q6K!s2$5Q5h!$QN%94Q6Ag02DIS97Q6AO1O4Q5!$|`$5BO4g02DjS98!t/$!%K<06BQ6AO!%K4$Q1^g02ElS99g02Fo!$UJ&tO2S9:Q!$UM4!%VF$99O1O3S9;O3S9<eQ9<g02H2S9=!t;38]Q8\!t;&S9>p+01E!s'$!#N+%4^O2S9?Q6NQ8\Q5bQ9;f3f0fIQ3CO<Q2?Q!s[&!w2&EQ2eQ9?O1Q6N!#~F$2I<S9@!#Vn%F!s'$!$bj+6Q!$XV+O1S9AQ8cfIO6!%M]$!sS%!t#%FQ!sC$!sz&JES9B!sH&Gfh!t{$e!v5&C!|P$C!u1&D!#Mz+DO1O1S9EQ8eQ5bf5f>O:!%4H$!t2&G!u3$DO1Q9EO3fhQ9CO4!sB&H!u'-S!u'/!t-,E!t-%FO3Q1?Q3@Q1?f0O2S9G!yi$?f0!sr&I!sr,8f!sr9F!$bq%3!$xp$p+01K!$|XA!${a'!$|^&!${N$|O2S9H!s8-p!#TU%9I!sY-G!%$|$9J!sL/EO2S9!tE2!%%W&x!%&z0!#[g$iO2!%'%-43!%&z&9L!s~/GO2S9M!u39!t+%z!%&]&9N!s8&~O2S9O!sN,3|!sG&P!t$/CO2S9Q!v/4!uu%S9R!t|0g!t|13{!sL&SO!%0<L{!u}0p!$Ok%9T!s}-r!u{&!sI,DO2S9U!sw9w!vv7h!tx2p!sy&O4S9V!sP/Q!#Z&-FO2S9W!{|&XO2S9Y!%0>@y!tJ7j!tJ2x!xB+Z!uH,BO2S9[!s|33t!vp&\!t/&}O2S9]!sG-v!sG&^O!%03&9_!|0%4\!}+&`f1!%%ES3!%%E?3Q2ZO1S9!%<K,S9a!s3,!s$9S9b!%%E%9bO2O3S9cQ4TQ!%%;7!st$!%%;,d!sA-`O1S9dO!%%993Q4VO1S9eO1S9fO1S9gO1S9hO1S9!%<_&9!%<_$9jO4S9k!%%7%!vV'!%3f5!ux'3KO1S9lO1S9mO1S9!%Wx'O2S9o!w5'Q4]f1!#4O%9XQ3FQ2tO1S9pO2S9qO1!#=7,3S9!%II,S9sQ!%%N-9cO2S9tO!%%N1\O2Q9t!%%N29c!%%N@9!%3o'9uO!%%N,!s^$9u!su$!%%I/1!%#R%9Y!%%D+9jO3O3S9vQ22Q!%%?$6AO2Q9r!%%5%!%$},Q!%$x'!s+;9^Q9]!|>%9[Q9\!~@/!}1$wQ9Z!s;/HO2S9xQ9V!#3bC!#7V&9IQ9JO4Q9KQ!#6@+!~H6GO!$pD%9y!}d/!tu%N!~,0k!sG$9PO4Q!#6#'9RQ9OQ!#5N&O4p+01J!%'2&\Q4nO3!ys%!%'&+!#d,%!%&}$9sO2S9zQ!%&x$1Q9X!$ub,t!$ub&!s/+ufEO3S9{!$v3CtQ!sK$3O2S9|!#nK'!ug%!#nF-9}!xF%~!sY$|Q9v!z`$!$~H%!t^2uQ9{O2Q9}O3S:0Q!s[%22f=!%'419~O2S:1!%'469|!vc$4yQ4zQ9v!|8$WQ1n!%nj$:2O2S:3Q9q!%&E%9v!wy,9X!}u$S:4O2S:5!s?&:3!%&r'!sS/!xN$Q9YO2!~R%2Q:5Q51Q9Y!~e$jO3Q52!sy'O6!$pM&;Q54Q:4!te'KQ1t!sf&S:!$pF&:6Q:4Q57!sH$!sE$!%&Q%Q58Q9WQ:2Q1tQ2!$hL&:2!%&L&Q59Q9z!%&G,!v}$!vg4!~7%5:Q:0!s=%!%&B':1Q1!%&B+9~Q5;!sK-!%&=-!t$$9~O4Q!%&8$2Q9y!yoBFO3S:!$||DtQ:!$|}%!yl0H!%x~2S:8!%&Y09y!#Nb+y!#KN%:!%8r$!#nw&Q!%&O$3!%&O1!~_&!}]%:9Q9pO2O1S::!$c#+f@Q5BQ!%&K$3Q:9!ubBGO3S:;!ubG;!|S&:<!ue0I!ue5!sV%<Q5F!$df-!%&j6:<O2S:!&-P&!%#{+!si$O2Q:>!%#{/:<O!%&e33Q::!#JE$2Q!%&R$4!vM0I!vM+?!v%BHO3S:@!v%G@!v%'A!v%0J!v%5B!sV$A!#qV+!%&y6:AO2S:C!u|5B!u|&C!u|1AO!%&y44!y@&:?!y'&Q8cO3Q:?Q5O!so%!#s&,3O4Q!%&i,!u2%!vE'DQ3GQ9p!#|%+9E!%&^7:D!t8%2Q!%&Y,p+01K!sq+E!sq4F!zn%F!%&S3:E!st$Q:FO!%&S7p+01LO2S:G!#4:&!tJ%!sd&G!#Lo$9pO2S:HQ57!s9%Q9p!uc%!%&Q&:H!sU&:2O!%&Q$5YQ5ZQ!%&<0p+01NO2S:I!s}/J!%&?1!~K&!zQ$1S:KQ:IQ!%&='!#7f$LQ5`Q!%&27:Mf3f2Q!%&,':!v#$:I!s_&N!%&,1:JQ:KO2S:O!sM&!%+a$S:PQ!%%j+!s3$!%%j+:J!#[l':N!#`-$:Q!se&1KQ:!#[e$O2S:R!%%j+5m!t:$N!%%T,:RQ:Q!vq$I!s[&!%%T%o!#W/$p!s?$JQ:OQ:MO4eO7Q5q!u$%!s@$M!$+Z&f:!w'3OO2S:!#Rg$S:T!w-&U!v},IO1O1S:VQ:SQ:MfpQ!$+z1n!$+z1:Wf0f@!$+z8qQ!%$v2p+01PO2S:X!tP&Y!tP&Z!#7F':Z!$,:+qO!$,:5:U!y+,:V!xx%[O2S:\!%$o1:TQ9iO2Q:[!{G&S:]!$#;@:\!sa,!sC-9iO1S:^O2S:_!s>/:[O1S:`O!$'9c:UQ:_!skdTQ:T!#>6&T!|R$Q:^!$wYRtQ9i!sk&9iO2O<S:aOBQ:[Q:`!t''`!#66%E!s=%!$/F33O4Q:]!$/F+!xL+!#4t$Y!#B%%bO2S:c!$/II:Z!sb&!wN%d!vLdYQ:!%%x&:Y!vL+:aOBS:e!$~r%:c!$/W;QO2S:!#[K$S:gO2S:h!z^'g!$/W$:i!z3&jO2Q1fQ!sG0!$/W,:kQ6GQ:hQ:j!sJ06HO2S:l!$/W':hQ:h!$/W%:!%'@$!s1%Q:h!$/WE:iQ:l!vTdg!u4$!vT%!ul$m!$/Z;9O4Q:k!$/Z5L!#3i$nO2S:o!$/Z-:o!$/Z3SO2S:p!$/Z-:pO!$/Z9UO2S:q!$/ZQy!#7X%JQ1VfyO!$-}0!%:B&!ss1Pf|!s[/|!s[2~!s[8!$/Z/p!$km'!$+s'p!#~M$!$+v+p!#~^'O2Q8o!$%~/!sB,!$u11p!#nh'S:rO2Q1cQ:r!t^0Q6t!sK,!$,4/!$lj$JQ7H!$&+2p!$m7'!$,,-p!$#|'!$&00!s>-!$,3,p!#hk$!th$s!s3$!$&A0!sF/teQ:t!vE&D!vE5E!vE3!s^'uO2Q:s!vH4E!vH;F!s^&!$3=%:v!vH7F!vH5!sd%G!sd&w!vU%:w!vU7G!vU8H!vU:H!vU8I!s<$!s0$!vR5!sC%S:xeQ:x!$xn/hO2S:y!$0x1!sD+iO2S:zQ!$1,-:z!$-$&1T!s3,!$15-!s;&!$15/8P!v\%8P!}00Q6t!$NB&!$15/9!&-X$Q91!$1&3!#xp&!$wj7lO2S:{!$176!s<'!$wj7mO2S:|!sG%:|!$1L1!s?&S:}eQ:}!$1L;nO2S:~!sQ%;!&@n$Q;0!vJ'!$1L4Q!wY%;1O2S;!sT%1!yp&!$1O5T!sT&3!t#&!$VD$O2S;4!$1Rn!$o\,!$n2D!$-dD!$iBm!$i4'!#dN%;5!$'p&;!$c;C!$gED!$,SD!$eED!$dkD!$cPD!$b{D!$bND!$ang!v}+!$anF;5!$an;;7!$anX!s+$!$0+^!$`1,8A!#^_&;8Q8CQ8DQ8EQ8FQ8HQ8IQ8JQ!$^018L!#ER$;9!#=U%KQ;!$/o$!$]~~!$]~L2;O2S;!$@W$S;;!#8}%!%SP&T!s3,p+01_Q1TQ!sS+<p+01aQ;:!sK$!$]~$p+01Jp+0!$-A$Mp+01Np+01Qp+0!st%Wp+01X!$^2&!$+G,!$/`lP!u4&!#Mo$!%~F%;=!wO&>!wO,>!uP+PO!$/c~!$/c~!$/c2p!#Ra$:!#F>&KQ:U!$/c$pO!$/c3I!$/c,I!$/c0p!#c;&!%ur$!sx,:\!sp&!#]1-:Q2eQ:UO1Q:VO3fpQ:W!#Uh';Q:Z!#HZ+JO1O1S;?Q:XQ:Mfs!#UE2p!#UE1;@f1!#UE:t!#UE':g!#U,$;!&i5'Q;A!#U,+tO!#U,6Z!#U,+;?O2O1S;BO2S;C!#U,-:bQ;BO!#T}%;D!#La@;C!sY$d!s@/;BO1S;E!#TbeZQ:dQ:eQ;BQ;!%V-%Q!t#$!#?l$!s=$!$[A7;D!#Ry+!v@+V!vV'!#4~%F!#RvI;A!s_&:^!uJfg!s%$m!#Rk,!$[A%;F!#Rh;RO2S;!#aD$S;HO2S;I!xb'H!#Rh$;J!wv&KO2Q1fQ!sG0!#Rh,;LQ6GQ;IQ;K!sJ06!s|$M!#Rh';IQ;I!#Rh%;IO!#Rh&!s=$!#RhE;JQ;M!vIc;H!u4$!xd%H!$[AA;L!#Re5M!}1%NO2S;!%QQ/;O!#Re3TO2S;!#H/$!yO'PO!#Re9VO2S;Q!#H[/!#GS&!#Re<z!#7K%JQ1Vfz!#R01!#RM$!#Re4}!s[/}!s[%7F!sL1!#RV3!#Qn&!#O7,BQ!#O71B!#GU&:r!#O43!#Qp&rQ7I!s?'tp!#QX,!#Ng,!$RL$JQ8p!#NZ6!#Q[2:u!#NP4E!sJ3vp+01F!#NF4!#PZ%;ReQ;R!ua&E!ua5F!ua3F!ua+v!ua4!#Q1&!#Qo,!#P|$cQ:w!wZ0!uy&G!uy5!#=}$!#Pg$S;S!v-%;S!v-7!#Q42!to%!#Po$!v85I!sT2!t7%!#iw$!s0$!vB5!sC%S;TeQ;TQ6l!#P^+!#QU&8N!v>'UQ8OO2Q8P!#Q80!#Pa'!#x'-1!v2%91!#Q83!#Pa'!$[G0!#PA%S;!|^&;U!#QC3!#Pd36p!#P>&!#Q62|!sP2;0Q:~!#Py2!#PN&VeQ;V!#Py;oO2S;W!sQ&X!uM%;X!#Py<!$wu$S;Y!sQ&Y!yd'!#Pv4U!sQ&Z!sQ&Z!sQ&!#Psn!$Y[,!$XYf!$W:D!#P0E!$V]e!$V0O!#M-2!#M&~!#M&'xQ;8Q!$Ua$!$UT'!$UC'!$U9$8}!#H@%[O!#Br'[!xr$!$U/~!$U/@2<O2S;\!|N%!#3u$`!#3G'^!zw&!s8%Q1TQ!sP&S;]p+01bQ;\!sF$!$U/$p+01O!{z$p!#LK&Up+01Xp+01Y!$U2~1S!tp&K!vs$!$BX$!w3&^!w3,^!uP+SO!#LM~!#LM~!#LM2s!#LM%!#we/5xO2fsO!#LM3J!#LM,J!#LM0s!#LM%;@!#LM&!sx&;C!sp&!#LM-;Q2eQ:ZO1Q;?O3fsQ;@!$U/1:gQ:gO3S;_!s:-f!tn$f!$U/$;`O3S;a!$U/$;b!$U/';_Q;bQ:m!s2$a!$U/+;`Q:fQ97Q:f!$U&2Q98!s}$!$Sh0:gQ:f!$Sh%Q9;O3S;ceQ;cQ!$T;4;HQ;G!sQ&S;dp+01Vf=!#F{%!#M_$eQ:nQ;GQ:M!$T8&@!$T8'!sX&Q4]f=Q2eQ;eO1Q:nO3O3Q!$T0'Wf>!$4H+:p!$&D+O1S;fQ;Nf@!$T,-WQ4]f>Q!s@$!so%BQ1Gf?fy!te$P!#Ie%g!s4$!#OT&h!#F[+N!#F[$iQ;PQ:Mf5f@!$Sz,f?!tu$hO1Q;iO3fyQ;gO4Q4]f@!tr-q!tr/!t$,O!y8$3Q1?Q!$Sg/fA!sb,;Q!sb9!&L7$!$Sd/\!$CtA!$Bz+]!$OW1NO2S;j!s;2RO2S;k!s\-w!$LX$;l!sL/!z?$m!t03!sE+J!$NN6zO!$NN/9[!$NN&;!tO0XO2S;o!u99!sK+L!$Sm&;p!s;,PO2S;q!t0-U!sJ&r!t-/TO2S;s!v;4!$P+$S;t!u&0x!u&2T!sL&u!$SpLp+01M!$Ss3QO2S;!&_5,9K!v+&!sI,UO2S;w!sz<I!w&7y!t~2I!s|&O4S;x!sP/Q1KQ71!{k&yO2S;z!$Si?p!$6c%!t@4{!t@2Q!xD+{!s`,SO2S;!&_K39M!vl&}!sP,OO2S;~!sJ-O!sJ%<0!$So'<1p+01ZQ!$O`$Y!$SoX@!s+'!$So,!'45$S<2O1!s$AS<3!$SX%<3O2O3S<4!$SX;!st$!&Um/4VO1S<5!sI,2[O!&Up-9d!$S5&d!t'%6O4S<7!$S5%!ut'!$S52@Q!$Ru/<8!v;'!$Ru-;yQ3FQ2sO1S<9O2S<:!$Ru'PO1O3S<;!$Ru,<<!$Ru/<4O2S<=O!$Ru09oO2Q<=!$Ru2<4!$Ru@!uF$O!sx$!$Bi%!$Ru$!s^$<>!$Ru<;z!$Ru+<6O3O3S<?!$Ru+:XO2Q<;!$RuV<0Q;~!{G%;|Q;}!}B/WO2S<@Q;{!s;/YO2S<AQ;x!~gD!#6d&;kQ;lO4Q;mQ;!|W2!}G$4!}G%<B!|c/!s+$!#5>&!}+&!$O-$;rO4Q!#4z';tQ;qQ!#4I&!$Rk$[!$VK&o!$Rk'Z!$Rk:<<O2S<C!$Rk';!$Kz-s!$Ej&s!$FD5V!wM%D!$FFCsQ!sK$3O2S<E!$FF/QO1!s60X!$FV0S<F!s,%G!sk$EQ<?!zs$!$O1'!t{0tQ<DO2Q<FO3S<HQ!s[%!$S05<GO2S<I!$S06<!'Pu$!$S0$<?!#6,&nQ13Q3gO1S<JO1S<KO2S<LQ<:!$Rc%<?!x<,;y!}x$S<MO2S<!'D'&<L!$S8'!sS/1I!{C%O2!~U%2Q<NQ51Q;zQ3h!{O$Q52!sy'!$S81<M!tm'!$E|$!#|l$<O!#D#%<OQ<MQ57!#8>$Q9d!$S8-71Q<!s\$2s!#aB%<K!$S8-<C!$S8/;yQ!vo4!$S8'<H!s=%!$S8'<!%T@$!w4+Q5;!sK-!$S80;yQ<G!$S8,<B!z<KW!y0%P!z<GPO!$SC4R!z92Y!$Mi2O3S<Q!$SU0<!'Vn'Q<B!#Iq%<!&h#$!$SU<76!~=&RQ<9O2O1S<S!tR,!$SK0<R!uuKX!to%T!uuGT!}3'U!uh0S!ux2Z!ux7V!sh$U!$Sh+RO!$Sh9<UO2S<WO!$Pj2!si$O2Q<W!$Pj/<U!$Sh6<S!#Ft+!t8$!$St279!vl&X!vHKY!u?%Y!vHGY!vH'Z!v80T!vH2[!vH7[!sh$Z!v{,!$T/6<ZO2S<\!vC5[!vC&\!vC1Z!$T/=<X!yg&!vQ,S!vQ%Q<XQ5O!s{%!s@-!$T;+7;!vd&]Q3GQ<9!$P~5T!{=%!$T=5<]!tF%!$T=&7!%_3%<^!ss<!%%1%O1S<_!$T?3<^!sv$Q<_O!$T?27A!#54%!t?&1KQ8Q!s3$S<`Q57!%[:$Q<9!$T&0<`!sc&<K!$T&A_O2S<a!#N4$!s}%b!u56X!u5,cQ<a!$T&+!#8X$dQ:LQ!$T&7<e!$T&0<b!ug$a!s_&f!$T&1<bQ<cO2S<g!sM&!$V:$S<h!$T&,!s3$!$T&+<b!#Zd'<f!#dZ$<i!se&1KQ<K!#d^%S<j!$T&/<bQ<f!$T&,<jQ<iQ57!tl%Q!$T&5<a!s[$gQ<e!$T&'!u$$!s@$e!$T&<`O2S<k!y;&l!w-&m!v},!'jp$<nQ<kQ<ep!#p;$!|}&!#;r$p!$zG$!#}i/<o!$T0;p!%[1$!$T35aO2S<!#VD$S<q!tY&r!#7|+r!&PC+!$}5$!#~/4<m!y8,<n!y+%sO2S<t!$T61<lQ9dO2Q<s!{>&S<u!#x0@<t!sa,!sC-9dO1S<vO2S<w!s>/<sO1S<xO!#|-c<mQ<w!skdlQ<l!#?4&l!|^$Q<v!$T6RsQ9d!$T6&dO2O<S<yOBQ<sQ<!&U,&!uh$!|^&sQ<x!$T67<u!$$;+!xO+!#4m$q!#C#%zO2S<{!$$>I<r!sb&!wN%|!vLdqQ<q!uG'q!vL+<yOBS<}!$T6%<{!$$L;bO2S<!$3[%=0O2S=!#|x$KQ=0!$$L$=!z3&=3O2Q1fQ!sG0!$$L,=4Q6GQ=1Q=3!sJ06HO2S=5!$$L'=1Q=1!$$L%=1O!$$L&!s=$!$$LE=2Q=5!vTc=0!u4$!vT$!ul%6!$T6?=4!$$O5!#UF$=7O2S=8!$$O-=8!$$O3dO2S=9!$$O-=9O!$$O9fO2S=:!$$OPp+01!#7H$!sw%p!#Yg%!$$U,p!%Cs$!$$X6p!%rT$!sd0N!sd5P!sd8!$$p3!$I6$!#~5/RQ!#~51!#w_$O2Q;Y!#~53!sB%!$P~5!#m~$S=!'yZ$Q=;!t^0!#~B%!#nK%!#~B-!$J:$JQ;3!#~56!$J_$!#~52!#x}$!#~54U!sT2!th%!&O}%=<!s3$!#~84!sF'=eQ==!vE&U!vE5V!vE3!s^'>O2Q=<!vH4V!vH;W!s^&?!vH&?!vH7W!vH5!sd%X!sd&@!vU%=@!vU7X!vU8Y!vU:Y!vU8!#|r$!s0$!vR5!sC%S=AeQ=A!$TH-29O2S=B!$%q1!sD+:O2S=CQ!$TH-=C!$#%&1T!s3,!$&6-!s;&!$&6/;<!v\%;<!}B0Q6t!$Dd&!$&6/;]!y|&]!$&'3!#x1&!$TH62=O2S=D!$&86!s<'!$TH62>O2S=!&?/$Q=!$[S1Q!s?&S=FeQ=F!$&M:2?O2S=G!sQ&!&KA%=H!vJ'!$&M4!#DQ$S=IO2S=J!sT$!$/,$!$&P7e!sT&K!t#&!#Dp'=L!$TH~!$TH~!$THZ!#ea$=M!$TH&=N!$&0C!$TH~!$TH~!$TH~!$TH@!v}+!$THF=M!$TH;=O!$TH~!$THL!|;&P!$THK!||$!&k4&KQ=!#<w$!$TH~!$THMLO2S=R!#3r%S!#8}%!&f;%!#36$n!#8\&20Q1TQ!sS+Tp+022Q=R!sK$!$TH+[p+01\p+01^p+01_p+01bp+01ep+01hp+01i!$TH~1a!u4&K!w4$!$I9%=U!wO&!&'=+=V!#;-'aO!$-y~!$-y~!$-y1p+01B!#Ry$<!';^+<m!s9$p!%_g'!$/#/Y!$/#,Y!$/#/!st%!#d7%!'xu$!s~,<t!sv,!$TT3<mO1Q<!#n[%BQ<o!$TW,<r!#H{+Z!#H{$WQ<p!#Ur%E!#Ur5B!#Ur1=X!$T];p+01F!#Ur'=0!#UZ$=Y!xd,Y!#UZ/FO!#UZ6r!#UZ+=WO2O1S=ZO2S=[!#UZ-<zQ=ZO!#NE&\!#M6A[!sY$|!s@/=ZO1S=]!#U7erQ<|Q<}Q=ZQ=!&'@&!t#$!#@/$!s=$!$Tc7=\!#SN+!vC+V!vY&!#5A&^!#SKI=Y!w:'v!uJe!#Or$=6!#S@,!$Tc%=^!#S=;cO2S=_!~P&`O2S=a!xe'`!#S=%!&09$S=cO!#S=$!sG/!#S=-dQ6GQ=aQ=c!sJ0!#S=$e!#S=+aQ=a!#S=&aO!#S='aQ=a!#S=FbQ=e!vId`!u4$!xd%`!$TcA=d!#S:5]!}=%fO2S=g!#S:/g!#S:3eO2S=h!#G?%!yO%!v&$!#S:6gO2S=i!#Hv/!#Gn&!#S:?!&FA&!#RT&L!#RT4!#Rw$!#S:7O!sd2O!sd%;!#S$B!#R@&!#Oa,SQ!#Oa1S!#H#&=;!#O^3!#RB&rQ;4!s?'tp!#R&,!#R[-!$>H&Z!#O+6!#R,2=>!#Nz4V!sJ3?p+01W!#Np4!#Q+&jeQ=j!ua&V!ua5W!ua3W!ua+?!ua4!#Q[&!#RA,!#QN$cQ=@!w`0!uy&X!uy5!x6%!#Q9$S=!&-3%=k!v-7!#Q^2!to%!#QA$!v85Z!sT2!t7%!$J4$!s0$!vB5!sC%S=leQ=lQ6l!#Q0+!#R#&;:!v>'UQ;;O2Q;!#UO0!#Q3+!#Qb-]!v2%;]!#Qb4\!#Qb41T!#Pk&S=!#<T%=m!#Qm3!#Q636p!#Ph&!#Q`2E!sP2=HQ=G!#QK2!#Px&neQ=n!#QK;@O2S=o!sQ&!&0=%=p!#QK<c!vp&q!sQ&q!yd'!#QH4!#o>%=!%1Q%=!%1Q&!$Tr~!$Tr~!sH$!#PZE!$Tr~!$Tr6!#MX2!$Tr~!$Tr,=P!$TrE!xo$sO!#C+'!&>K$!$Tr~!$TrAMO2S=t!|N%6pp+021!#3G'o!zw%!s8&!}m$!sP%S=up+023Q=t!sF$!$Tr+`!{z$p!#Lu&fp+01ip+01j!$Tr~1!'Pq$Q!#Lz%o!$J^%!w3$v!w3,v!uP+!}-$!#Lw~!#Lw~!#Lw2E!#Lw%!#xO/!#Lw&EO!#Lw3Z!#Lw,Z!#Lw3E!#Lw%=!#~m%!s~+=[!sv,!$T~3<rO1Q=W!#Lw$EQ=X!$U%1=0Q=0O3S=w!s:,<~!tz$!'5^$S=xO3S=y!$U%$=z!$U%'=wQ=zQ=6!s2$y!$U%+=xQ<~Q97Q<~!$U%6<~Q!$TV1=0Q<~O!$U%-={eQ={!$U%5=`Q=_!sQ&S=|p+01g!$U%$=`!#N$%}Q=7Q=_Q<e!$U%4!sX&!$U%'=}O1Q=7O!$U%/h!$U%-=9!$'C+O1S=~Q=f!$U%0h!$U%$!s@$O!$U%,p!#q1$KQ=h!#J-$>0Q1KQ>!#Ox%>!$/},^O1O1S>2Q=hQ<e!$U+7>1O1Q>2!x5%KQ>0!$U/3=:!tx/!t',_!t'%3!$U2A=i!se9`!se%4O!$U5/m!$F4A!$E:+~!$Pq1_O2S>5!s;2cO2S>6!s\,<@!$Mv$>7!sL/gO2S>8!t03!sE+[!$Oo5p!#I2$!$Or-;|!$Or&>9!t+/iO2S>:!u<9!sK+!+1z'>;!s;,aO2S><!t0-!$WC%>=!t-/eO2S>>!t$3<A!sR&?!u,3J!u,2!%}r%>@!$U;P^!$U;3bO2S>A!t$-m!v/&!sI,fO2S>B!sz<Z!w0:K!u%2k!t#&O4S>C!sS/Q1KQ:!'^U%>DO2S>E!$U>C\!tC:M!tC2s!xM+F!sc,dO2S>!+/B1nQ;!+-3$S>H!sP,`O2S>!&1A,;q!sJ&J!$UA'>Kp+01kQ!$R+$j!&&2[3!&&2>1@Q9f!}2%!+Kl,S>MO1S>N!s8,!s$7S>O!$U`%>OO2O3S>P!$U`;>MO!$U`19eO1S>Q!sI-LO!++R59O1S>RO1S>S!$Up%>S!t;%TO4S>U!$Up%!vK'!$Up2!uX%mO1S>V!u0+2S>W!vr'!$Ux->DQ3FQ2rO1S>XO2S>Y!$Ux'\O1O3S>Z!$Ux,>[!$Ux/>PO2S>!$@b%!$Ux'<8O2Q>\!$Ux2>P!$Ux@!uN$O4O2S>!#]u%!$Ux$!s^$>]!$Ux<>E!$Ux+>TO3O3S>^!$Ux+7<O2Q>Z!$UxV>JQ>!$_8$Q>GQ>H!~#/hO2S>_Q>F!s;/jO2S>`Q>C!#3LC!#7O&>6Q>7O4Q>8Q!#63+!~%-z!~%&a!}B/!tk%;!}f3N!sJ$>=O4Q!#5e'>?Q><Q!#51&!$U{$l!vW&<8!$U{'k!$U{:>[O2S>b!$U{'>D!$Gp,r!$Gp&r!$HU>g!$GN%>c!$HWCrQ!sK$3O2S>d!$HG/a!$HW1b!s62i!$Hg2S>e!s,%f!s}$dQ>^!{;$!$R9'!u@0sQ>cO2Q>eO3S>gQ!s[%!$V@5>fO2S>h!$V@6>!#Rb$!$V@$>^!#7/&n!,1I$>iO2S>jQ>Y!$Uc%>^!xT,>D!~@$S>kO2S>l!s?&>j!$V8'!sS/1I!{[%O2!~u%2Q>lQ51Q>EQ3h!{g$Q52!sy'!$V81>k!te'KQ1t!sf&S>m!#E6%>mQ>kQ57!#98$Q>S!$V8-:yQ>iQ1tQ2r!#bo%>i!$V8->b!$V8/>DQ!vg4!$V8'>g!s=%!$V8'>hQ1!$V8+>fQ5;!sK-!$V80>DQ>f!$V8,>a!zQTh!y:'n!zQGnO!$VC4!z>3c!s62j!$P74O3S>o!$VU0>a!#L-'>a!#KK%>!#qD&!$VU:8N!~r&pQ>XO2O1S>q!#Fm+!$VU0>p!v:Ti!tz'r!v:Gr!}e's!v,@d!s62!,$?7S>!ys$>s!$Vr+^O!$Vr9>sO2S>!&;h%!$SU,!si$O2Q>u!$SU/>sO!$Vr5>qQ>2!$Vf29!+]|$S>v!vYTj!u>'w!vYGw!vY'x!vI@e!s62l!vY9!ts$>x!#Ka+!$W'6>xO2S>z!vT5y!vT&z!vT1xO!$W'<>v!z=&Q>3O3Q>vQ5O!so%!tR,!$Vw,:{!vu&{Q3GQ>X!#w,+>4!$Vk7>{!t-%!$Vk&:|!sg&|!sg3!#Mh'!&FY$!{x$}!$Vk3>|!sv$Q>!'}T&!$Vk+:!+<h&!t?&1KQ;=!s3$S>~Q57!%Ts$Q>X!$Vk0>~!sc&>i!$Vk@20O2S?!+dl%!s}$?1!u56d!u5+?2Q?0!$Vk+>iO2S?3Q<dQ!$Vk7?4!$Vk0?1Q1KQ?0!s_&5!$Vk1?1Q?2O2S?6!sM&!$X{$S?7!$Vk,!s3$!$Vk+?!#^O&KQ?5!#fS$?8!se&1KQ>!&|8$O2S?9!$Vk/?1Q?5!$Vk,?9Q?8Q57!tl%Q!$Vk5?0!s[$6Q?4!$Vk'!u$$!s@$4!$Vk;21O2S?!&fS%?;!w-&<!v},eO1O1S?=Q?:Q?4p!#r4$!|g&!#A{+Q!$#w1?>!$Vk?T!$Vk62!v#$?!tY&@!tY&!%Uq+?A!$$7/TO!$$75?<!y8,?=!y+%BO2S?C!$Vk1?;Q>SO2Q?!%U|'?!%U|A?C!sa,!sC->SO1S?EO2S?!$TV/?BO1S?GO!#~6c?<Q?F!skd;Q?;!#?g%?;!|^$Q?E!$VkRrQ>S!#@T&SO2O<S?HOBQ?BQ?G!t''!+Au&E!s=%!$Vk7?!%X$,?!%X$/?@!#CZ$?IO2S?J!$&FI?A!sb&!wN%K!vLd@Q?@!uG'@!vL+?HOBS?L!$Vk%?J!$&T:23O2S?M!{/&NO2S?O!z^'N!$&T$?P!z3&QO2Q1fQ!sG0!$&T,?RQ6GQ?OQ?Q!sJ06HO2S?S!$&T'?OQ?O!$&T%?OO!$&T&!s=$!$&TE?PQ?S!vTdN!u4$!vT%!ul$T!$Vk??R!$&W5h!#3u$UO2S?V!$&W-?V!$&W225O2S?W!$&W-?WO!$&W827O2S?X!$&WT\!#7g%!$%q&\O!$&W3!%C7$!$&W7_!sd2_!sd5a!sd8!$&i3!$i+%!$$--cQ!$$-1!#yX$O2Q=q!$$-3!sB%!$SI5!+Aj%?!%P%%?Y!t^0!$$;%!#pD%!$$;-!$L]$JQ=K!$$-6!$M&$!$$-2!#zv$!$$-4f!sT2!th%g!th&Z!s3$!$$14!sF'[eQ?[!vE&f!vE5g!vE3!s^'\O2Q?Z!vH4g!vH;!+,S$S?!$$Q%?]!vH7h!vH5!sd%!#>%$S?!%I`%?^!vU7i!vU8j!vU:j!vU8!'</$!s0$!vR5!sC%S?_eQ?_!$Vk/JO2S?`!$'j1!sD+KO2S?aQ!$Vk-?a!$$z&1T!s3,!$+/-!s;&!$+//=T!v\%=T!}B0Q6t!$G/&!$+//=!'KF%=u!$'|4t!$'|4!t~+NO2S?b!$+16!s<'!$Vk7OO2S?c!sG%?c!$+F1!s?&S?deQ?d!$+F;PO2S?!'Au$S?f!yB&!'AY&!$+F42!&'O$S?gO2S?h!sT$!zA%!$+I626!sT&!+7m%?!#Dp+j!$Vk~!$Vk~!$VkY!#f\%?k!$Vk&?l!$+%C!$Vk~!$Vk~!$Vk~!$Vk@!v}+!$VkF?k!$Vk;?m!$Vk~!$VkK!#`J%?n!$VkJ!#Ed$oO!#KK'!'A2$!$Vk~!$VkM]O2S?!$9&$S?q!$0e%!,fx&T!s3,p+02AQ1TQ!sS+rp+02CQ?!sX%!$Vk+lp+01mp+01op+020p+023p+026p+029p+02:!$Vk~2!&Wb$Q!#N%%!'';%?s!wO&t!wO,t!uP+2O!$0r~!$0r~!$0r5S!#Ry$?<!u`,<!$0r'!%aH$!$0r/e!$0r,e!$0r3S!#dM%?>!#dM%!s~'?C!sv,!$Vk3?<O1Q?=!#oK$SQ?>!$Vk,?A!#H{+!#x^$?uQ??!#Ur%V!#Ur5S!#Ur2v!$Vk?W!#Ur'?N!#UZ%w!v&,w!#UZ/WO!#UZ6A!#UZ,u!#UZ$xO2S?y!#UZ-?IQ?!t6$hO2S?z!#M6Ay!sY$!#Ly/?xO1S?{!#U7eAQ?KQ?LQ?xQ?{!#MW&{O!#SN'xQ?{!$Vk7?z!#SN,!vC'V!vY'!#5A%|!#SKJw!s_&?!&-te!#Or$?T!#S@,!$Vk%?|!#S=;4O2S?}!~P&~O2S@0!ws'~!#S=$@1!wv%@2O2Q1fQ!sG0!#S=,@3Q6GQ@0Q@2!sJ06HO2S@4!#S='@0Q@0!#S=%@0O!#S=&!s=$!#S=E@1Q@!+_lc?~!u4$!xd%~!$VkA@3!#S:5i!}=$@5O2S@6!#S:-@6!#S:36O2S@!+Fh$!sN&@7O!#S:98O2S@8!#Hv/!#Gn&!#S:?!&?-&!#RT&]!#RT4!#Rw$!#S:7`!sd2`!sd%=J!sR1!#S$3!#R@&!#Oa,dQ!#Oa1d!#H#&?!%&m4!#RB&rQ=L!s?'tp!#R&,!#R[-!$@8&r!#O+6!#R,2?\!#Nz4g!sJ3]p+01h!#Np4!#Q+%@9eQ@9!ua&g!ua5h!ua3h!ua+]!ua4!#Q[&!#RA,!#QN$cQ?!#Wt0!uy&i!uy5!x6%!#Q9$S@!+L`%@:!v-7!#Q^2!to%!+YB&!v83k!sT2!t7%!'f}$!s0$!vB5!sC%S@;eQ@;Q6l!#Q0+!#R#&=!%0h'UQ=SO2Q=T!#Qb0!#Q3'!#Qb-u!v2%=u!#Qb4t!#Qb41T!#Pk&S@!#<T%@<!#Qm3!#Q636p!#Ph&!#Q`2c!sP2?fQ?e!#QK2!#Px%@=eQ@=!#QK;QO2S@>!sQ&!%/T%@?!#QK<!++p$S@!$\q%@!$\q&!#QH5!+,v$S@!-+&$Q@!&b'&!$Vk~!$Vk~!sH$!#PZE!$Vk~!$Vk6!#MX2!$Vk~!$Vk,?n!$VkD>SO2S@!%ZK+@!-2<%!$Vk~!$Vk@^O2S@!$bP%!#M+$B!#3G&2@!zw&!'Xy&TQ!sP&S@Dp+02DQ@C!sF$!$Vk'21!{z$p!#Lu&7p+02!t6$;!$Vk~2!#y%$Q!#Lz$@>!#{P%!w3$E!w3,E!uP+5O!#Lw~!#Lw~!#Lw5V!#Lw%!#xO/!#Lw&VO!#Lw3f!#Lw,f!#Lw3V!#Lw&v!#Lw&!s~&?y!sv,!$Vk3?AO1Q?u!#Lw$VQ?v!$Vk1?NQ?NO3S@F!s:-M!tz$M!$Vk$@GO3S@H!$Vk$@I!$Vk'@FQ@IQ?T!s2$H!$Vk+@GQ?MQ97Q?M!$Vk6?MQ!$V@1?NQ?MO!$Vk-@JeQ@J!$Vk5?~Q?}!sQ&S@!yx$8!$Vk$?~!#N$$@LQ?UQ?}Q?4!$Vk4!sX&!$Vk'@LO1Q?UO!$Vk-29!$Vk-?W!$'C+O1S@MQ@5!$Vk/29!$Vk$!s@$O!$Vk1\!{D$7!#J-$@N!s4$!#Ox%@O!#F|+j!#F|$PQ@7Q?4!$Vk7@OO1Q@P!x5%\Q@N!$Vk3?X!tx/!t',!,}}$!$Vh@@8!sb9!,~N$!$Ve-2>!$FyA!$F#+I!$RC020O2S@Q!s;24O2S@R!s\-_!$OB$@S!sL/8O2S@T!t03!$Gd'l!$Q>9]O!$Fz,nQ>G!$Q>&@U!t+/:O2S@V!u<9!t2+n!$Ve&@W!s`,2O2S@X!t0-B!sJ&Y!t-/6O2S@Z!v>4`!sR&[!u,3[!u,2!$W6%@\!$VePo!$Ve223O2S@!'V[,>8!v/&!sI,7O2S@^!sz<k!w0:\!u%26!t#&O4S@_!sS/Q1KQ=B!{w&`O2S@a!$VeCm!tC:^!tC2>!xM+b!uG,5O2S@c!wC4:!vr&d!sP,1O2S@e!sJ-<!sJ&f!$Ve'@gp+02<Q>Wp+02;!&,$[!,\8@@Q!-<<%@hO!$V?+@i!s3,!s$9S@j!$Vb%@jO2O3S@k!$Vb;!st$!&,D0WO1S@l!sI-h!$Vb63Q!,qZ$S@mO1S@n!$Vg%@n!t@%oO4S@p!$Vg%!vM'!$Vg2@Q!$V_/@q!vl'!$V_-@!,<r$qO1S@rO2S@s!$V_'lO1O3S@t!$V_,@u!$V_/@kO2S@vO!$V_0>WO2Q@v!$V_2@k!$V_@!uF$O4O2S@wO!$V_,!s^$@w!$V_<@a!$V_+@oO3O3S@x!$V_+:{O2Q@t!$V_V@fQ@e!{{%@cQ@d!}y/9O2S@yQ@b!s;/;O2S@zQ@_!#3FC!#7I&@RQ@SO4Q@TQ!#6,+!}{-!-H#$S@!&7>/!tk%W!}`3_!sJ$@YO4Q!#5_'@[Q@XQ!#5'&O4p+02=!$Z8&W!$V_&2<!$V_:@uO2S@|!$V_'@`!$G^,q!$G^&q!$HNGx!$G5'@}!$HPCqQ!sK$3O2S@~!$H0/m!$H@022!s623!s62:!$H`4SA0!s,%1!t7$~Q@x!{X$!$R}'!u]0rQ@}O2QA0O3SA2Q!s[%!$V|5A1O2SA3!$V|6@~!wb$!$V|$@x!#7F&nQ1qO1SA4O2SA5Q@s!$VO%@x!xq,@`!~U$SA6O2SA7!s?&A5!$V|'!sS/1I!{x%O2!#32$2QA7Q51Q@aQ3h!|+$Q52!sy'!$V|1A6!te'KQ1t!sf&SA8!#EG%A8QA6Q57!#9O$Q@n!$V|-=BQA4Q1tQ2!%jZ&A4!$V|-@|!$V|/@`Q!vg4!$V|'A2!s=%!$V|'A!#Z;$!w++Q5;!sK-!$V|0@`QA1!$V|,@{!zn]y!yE,9!znF!sK$!$W/2n!z[B4!s62;!$PM6O3SA:!$WA0@!+$L+@!+Pr$>QA!-Wl$!$WA<;!$HM%A;Q@rO2O1SA<!tv,!$WA0A;!vW]z!u,,=!vWG=!vW%SA>!vZ0o!vJB5!s62<!vZ;?!t4$>!$W^+nO!$W^9A>O2SA@O!$T02!si$O2QA@!$T0/A>!$W^6A!$LD,!&CK$!$Wj1;!+Pg%AA!w&]{!uU,B!w&GB!w&'C!vR00!vrB6!s62=!w&;D!t4$C!x%,!$X/6ACO2SAE!v}5D!v}&E!v}1C!$X/=AA!{'&!w3,!$`%$3QAAQ5O!s{%!s@-!$X;+=D!wF&FQ3GQ@r!$UC420!|Y%!$XG5AF!tF%!$XG&=!+/,%AG!ss<!#Ba%O1SAH!$XG3AG!sv$QAHO!$XG2=!']@&!t?&1KQ=U!s3$SAIQ57!%Xr$Q@r!$XG0AI!sc&A4!$XGAAO2SAJ!#QL$!s}%K!u564!u5,LQAJ!$XG+!#:V$MQ?!-X2$EO!$XG1AN!$XG0A!ug%J!s_&O!$XG1AKQALO2SAP!sM&!$ZW$SAQ!$XG,!s3$!$XG+A!%wK&KQA!%J\$SAR!se&1KQA!#hn$O2SAS!$XG/AKQAO!$XG,ASQARQ57!tl%Q!$XG5AJ!s[$PQAN!$XG'!u$$!s@$N!$XG<BO2SAT!y;&!x,'V!v},5O1O1SAWQATQANp!#sh$!}%&!#Cc+b!$%S1AX!$XG?e!$XG7!}5$Y!tY&Z!tY&!&kF+A[!$%k/eO!$%k5AV!y8,A!%YX$A\O2SA]!$XG1AUQ@nO2QA\!{>&SA!%W5AA]!sa,!sC-@nO1SA_O2SA`!s>/A\O1SAaO!$#jcAVQA`!skdUQAU!#A2&U!|^$QA_!$XGRqQ@n!sk&@nO2O<SAbOBQA\QAa!t''!%WR$!s1$\QAa!$XG7A^!$'w+!xO+!#4m$Z!#D}%cO2SAd!$'zIA[!sb&!wN%!%XGcAZQA!+h,&AZ!vL+AbOBSAf!$XG%Ad!$+0;DO2SAg!{/&!yr$i!z^'h!$+0$Aj!z3&kO2Q1fQ!sG0!$+0,AlQ6GQAiQAk!sJ06HO2SAm!$+0'AiQAi!$+0%AiO!$+0&!s=$!$+0EAjQAm!vTdh!u4$!vT%!uS$n!$XG?Al!$+34!-ug$SAoO2SApO!$+3,Ap!$+33FO2SAq!$+3-AqO!$+39!vN$r!$+3T!,Wt$!sw%!#OE$!$+33!+[M&!s|1Pp!%o@$!sd/20!sd4!$>#%!sd3!$+E2!$M5%!$%b-2!,P#'!$%b%!#{4%O2Q@@!$%b2!sB&!$T}4!#qS%SA!,W3%A!,W30!$%o$!#qx&!$%o-!$N9$JQ?i!$%b5!$N^%!$%b1!#|R%!$%b3!s>'!$%b028!th&!tP$8!$%e3!sF+ueQAu!vE&7!vE58!vE3!s^'vO2QAt!vH48!vH;!+Tq%A!'2r%A!'2r6!sK&!$,942:!sd&x!vU%Ax!vU7:!vU8;!vU:;!vU8!/0g$!s0$!vR5!sC%SAyeQAy!$XG/[O2SA!'3#2!sD+\O2SA{Q!$XG-A{!$&V&1T!s3,!$,c-!s;&!$,c/?!%Z'%?!}B1Q6t!$Hc&!$,c/@D!vM%@D!$,X3!#{^&!$XG7_O2SA!'3F7A!'3F2!#3+-`O2SA}!sG%A}!$,z1!s?&SA~eQA~!$,z;aO2SB!+Xb%B1!ud%B!'6&&!$,z5!+gQ%B2O2SB3!sT$!~r'!$,}5!'d5%B4!t#&!#Dp'B5!$XG~!$XG~!$XGY!#h<%B!,Ak'B!$VMD!$XG~!$XG~!$XG~!$XG@B!,J7NB6!$XG;B8!$XG~!$XGK!#am%B9!$XGJ@nO2SB!$=n%1KQB!#7I$!$XG~!$XGM!tk$!+v]%B<!#8}%!'[H&T!s3,p+02RQ1TQ!sS+=p+02TQB;!sK$!$XG'2!s>$>p+02@p+02Ap+02Dp+02Gp+02Jp+02K!$XG~2!'Jv%!#N%$B!%5e%B>!wO&?!wO,!$Zq+CO!$2N~!$2N~!$2N5d!#Ry$A!&2n+AV!$2N'dO!$2N225!$2N+!s2$!$2N0d!#eS&!%b;&!s~'A]!sv,!$XG3AVO1QA!%b;%dQAX!$XG,A[!#H{+!/PB$B@QAY!#Ur%g!#Ur5d!#Ur1BA!$XG?h!#Ur'Ah!#UZ$B!$<A+BB!#UZ/hO!#UZ6[!#UZ+B@O2O1SBCO2SBD!#UZ-AcQBCO!#UR%BE!#M6@BD!sY$e!s@/BCO1SBF!#U7e[QAeQAfQBCQBF!#MW%!t#$!#@/$!s=$!$XG7BE!#SN+!vC+V!vY'!#5A%G!#SKIBB!s_&A_!uJfh!s%$n!#S@,!$XG%BG!#S=;EO2SBH!~P&IO2SB!,M'%QBI!#S=$BK!wv&LO2Q1fQ!sG0!#S=,BMQ6GQBJQBL!sJ06HO2SBN!#S='B!s%$!#S=$BJO!#S=&!s=$!#S=EBKQBN!vIcBI!u4$!xd%I!$XGABM!#S:59!}=%OO2SBP!#S:-BP!#S:3!vd$!-0?/BQO!#S:9!wI$R!#Hv/!#Gn&!#S:?!&C,&!#RT%1n!#RT4!#Rw$!#S:71!sd12!u8$dQ?h!sR1!#S$3!#R@&!#Oa,5Q!#Oa15!#H#&A!+-63!#RB'rQ?!-+l%!#O9%!#R&&!#O9,!$OL$JQ@A!#O+6!#R,2Av!#Nz48!sJ3!s`$9!#Np4!#Q+%BSeQBS!ua&8!ua59!ua39!ua+w!ua4!#Q[&!#RA,!#QN$cQAx!w`0!uy&:!uy5!x6%!,X2%BT!v-%BT!v-7!#Q^2!to%!/[G&!v83<!sT2!t7%!/[J$!s0$!vB5!sC%SBUeQBUQ6l!#Q0+!#R#&?!,@5'UQ?qO2Q?!'cq0!#Q3+!#zd-D!v2%@D!#Qb3!#Q3'!$XG0!#Pk%SB!#<T%BV!#Qm3!#Q636p!#Ph&!#Q`2}!sP2B1QB0!#QK1!#Px'WeQBW!#QK;bO2SB!%7^$SB!%4R%BY!#QK<!+7J%B!']U%B!']U&!#QH5!'cs%B!-9t%B!&4a$!$XG~!$XG~!$XG%!#PZE!$XG~!$XG6B!#MT~!#MT:xQB9!$XGD!#Hj$\O!#C+'!%>,$!$XG~!$XGAoO2SB!&:{$!#3u%S!#3G'Q!zw&!'\6&TQ!sP&SB^p+02UQB]!sF$!$XG+B!{z$p!#Lu&Hp+02Kp+02L!$XG~2!'nP%!#Lz%!+T3%B_!w6&`!w6,!'`U'2FO!#Lz~!#Lz~!#Lz5g!#Lz%!#xR/!#Lz&gO!#Lz36!#Lz,6!#Lz3g!#Lz%BA!#Lz&!s~&BD!sv,!$XJ3A[O1QB@!#Lz$gQBA!$XJ1AhQAhO3SBa!s:-g!tz$!,QV$SBbO3SBc!$XJ$Bd!$XJ'BaQBdQAn!s2$c!$XJ+BbQAgQ97QAg!$XJ6AgQ!$Ww1AhQAgO!$XJ-BeeQBe!$XJ5BIQBH!sQ&SBfp+02I!$XJ$BI!#N'%gQAoQBHQAN!$XJ4!sX&!$XJ'BgO1QAoO!$XJ/J!$XJ-Aq!$'F+O1SBhQBO!$XJ0J!$XJ$!s@$O!$XJ1m!th$!/AH%Bi!s4$i!tv&j!#G#+:!#G#$kQBQQAN!$XJ7BjO1QBk!x5%mQBi!$XJ3Ar!tx/!t',!/Wg$!$XJ@BR!sb9<!$5v%!$XJ,O!$HdA!$Gj+e!$T$1AO2SBl!s;2EO2SBm!s\-y!$Q#$B!sL0IO2SB!']=1!$R{+2=!$R{9!$BB$!t&,c!$R{&Bp!t+/KO2SBq!u<9!sK+?!$XJ&Br!s;,CO2SBs!t0-^!sJ&t!t-/GO2SBu!v>4z!sR&v!u,3l!u,2!'b%$SBw!$XJO2@!$XJ3DO2SBx!t$-!'_H$!sI/HO2SBy!sz<<!w0:m!u%2R!t#&O4SBz!sS/Q1KQ?`!{w&{O2SB|!$XJB2>!tC:o!tC2Z!xM+!']z+2FO2SB~!wC4V!vr%C0!sP,BO2SC1!sJ-X!sJ&2!$XJ'C3p+02MQ!$T\$L!,3=x!s8%2SO1SC!/G@$C5O1SC!/l=%O1SC!/vN9!s$,SC8!$XU%C8O2O3SC9!$XU;!st$!$XU/1pO1SC:!sI-5O!$XU-2V!$X@%2V!t'%;O4SC<!$X@%!vC'!$X@2!uP'9lO1SC=O1SC>!u$+2SC?!vr'!$XP-B{Q3FQ2!t_$@O2SCA!$XP&2<O1O3SCB!$XP,CC!$XP/C9O2SCDO!$XP0@qO2QCD!$XP2C9!$XP@!uV$O4O2SC!$AY%!$XP$!s^$CE!$XP<B|!$XP+C;O3SCFO3SCG!$XS+;\O2QCB!$XSVC2QC1!|+%B~QC0!~&/JO2SCHQB!'_C-2LO2SCIQBz!#3OC!#7R&BmQB!s-$oQ!#66+!~+-!'I>$SC!&=p/!s+$!#6%&!}i+20!sJ$BtO4Q!#5h'BvQBsQ!#54&!$XS$N!$\+&q!$XS'M!$XS:CCO2SCK!$XS'B!$Pc-p!$H<&p!$I7Op!+3Y$!$Gg'CL!$I<CpQ!sK$3O2SCM!$Hd4!s6->!s62C!s62D!s62K!$IL6SCN!s,%O!tI$MQCG!{{$!$Tt'!u}0qQCLO2QCNO3SCPQ!s[%!$Xs5COO2SCQ!$Xs6C!&?x$!$Xs$CG!#7o&nQ13Q<JO1SCRO1SCSO2SCTQCA!$XN%CG!yA,B{Q2VO2SCUO2SCV!s?&CT!$X{'!sS/1I!|K%O2!#3m$2QCVQ51QB|Q3h!|W$Q52!sy'!$X{1CU!tm'!'_U$!sf$SCW!#Ex%CWQCUQ57!#:$$Q2V!$X{-?`QCS!s=$p!#c\%CS!$X{-CK!$X{/B{Q!vo4!$X{'CP!s=%!$X{'CQQ1!$X{+COQ5;!sK-!$X{0B{QCO!$X{,CJ!{>iK!y[/X!{>GX!{>%!{'@?!{'BE!s62L!$Qa8O3SCY!$YC0CJ!#MU'C!,'%$>QCY!#9+$!$YC;=!#FP$SCZQC!#pR$C[!u0,!$YC0CZ!vwiL!u;/\!vwG\!vw%SC]!vj@@!vjBF!s62M!vz=^!tF$]!$Yc'2>O!$Yc9C]O2SC_O!$Ud2!si$O2QC_!$Ud/C]O!$Yc5C!#vl,!#>'$!$Yc1=t!wn&`!wJiM!uc/a!wJGa!wJ'b!w:@A!w:BG!s62N!wJ=c!tF$b!x[,!$Z'6CbO2SCd!wE5c!wE&d!wE1bO!$Z'<C`!{k&!wS,?!wS%QC`Q5O!s{%!s@-!$Z'+?b!wf&eQ3GQC@!$W#5!+6C%!$Z'5Ce!tF%!$Z'&?!0-e$SCf!ss<!#X&%O1SCg!$Z'3Cf!sv$QCgO!$Z'2?!~W%t!t?'1KQ?s!s3$SChQ57!%\2$QC@!$Z'0Ch!sc&CS!$Z'ARO2SC!&\;%!s}%j!u56D!u5,kQCi!$Z'+CSO2QAMQ!$Z$7Cl!$Z$0Cj!ud$i!s\$SCm!$Z$1CjQCkO2SCn!sM&!$\8$SCo!$Z$,!s3$!$Z$+C!%sD&KQC!$IJ$SCp!se&1KQC!&|n&SCq!$Z$/CjQCm!$Z$,CqQCpQ57!tl%Q!$Z$5Ci!s[$nQCl!$Z$'!u$$!s@$l!$Z$<!ub$!#Wk$SC!x&'t!vz,!,d#$CuQCrQClp!#uI$!}$&!#E8+3!$'41Cv!$Z$>26!$Z$7TO2SCw!tY&x!tY&!,Hc+Cy!$'L-26O!$'L5Ct!y5,C!%\m$CzO2SC{!$Z$1CsQ2VO2QCz!{;&SC!%ZJAC{!sa,!sC-2VO1SC}O2SC~!s>/CzO1SD0O!$%KcCtQC~!skdsQC!'{D&Cs!|[$QC}!$Z$RpQ2!/6e&2VO2O<SD1OBQCzQD!']?&!uh$!|^&zQD0!$Z$7C|!$,X+!xO+!#4j$x!#F&$D2O2SD3!$,[ICy!sb&!wN$D!%[\cCxQC!'eW&Cx!vL+D1OBSD5!$Z$%D3!$,i;UO2SD!'{P%D7O2SD8!z8&D7!$,i$D9!z3%D:O2Q1fQ!sG0!$,i,D;Q6GQD8QD:!sJ06HO2SD<!$,i'D8QD8!$,i%D8O!$,i&!s=$!$,iED9QD<!vTcD!s%$!xu&!ul$=!$Z$?D;!$,l5HO1O1SD>O2SD?O!$,l,D?!$,l3WO2SD@!$,l-D@O!$,l9YO2SDA!$,lS2!+t^$!sw%p!#^T%!$,l1!'2@0!s|'!sd$A!sd2A!sd5C!sd8!$,~3!,5942!wb$!$'C-!-}X&QB!&0#32!,56:!#s4%SD!/#9%DB!t^0!$'P%!,565!$Or$JQB4!$'C6!,5%72!,5%92!,5%72!,4d%DC!s3$!$'F4!sF'DeQDD!vE&H!vE5I!vE3!s^'EO2QDC!vH4I!vH;!+c`%D!0]y$QDF!vH7J!vH5!sd%!$qJ$SDG!vU%DG!vU7K!vU8L!vU:L!vU8!'j]$!s0$!vR5!sC%SDHeQDH!$Z$/lO2SDI!$/#1!sD+mO2SDJQ!$Z$-DJ!$+7&1T!s3,!$/D-!s;&!$/D/B=!v\%B=!}B0Q6t!$JD&!$/D/B!&6p%B!&6p3!#|m&!$Z$730O2SDK!$/F6!s<'!$Z$631O2SDL!sG%DL!$/[1!s?&SDMeQDM!$/[:32O2SD!-b7%DO!yB&O!vJ'!$/[4!+f2%D!,;i%D!'o#&!$/[5!'ij%DQ!sQ&!'Y2$!$/[p!$Yz~!$Yzi!#iv%DR!$Yz&DS!$/8C!$Yz~!$Yz~!$Yz~!$Yz@!v}+!$YzFDR!$Yz;DT!$Yz~!$YzK!#bl%DU!$YzJ!#E^$!$Ro+D!'JD$!$Yz~!$YzL3?O2SD!&MU%!#8t$!'`w&T!s3,SDXp+02cQ1TQ!sS&p+02eQDW!sK$!$Yw+Np+02Op+02Qp+02Rp+02Up+02!sg$[p+02\!$Yw~2!'O{%!#Mx$D!&l]%DY!wL&!+hI+D!'w5'2TO!$3{~!$3{~!$3{425!#Rp$C!&5z+Ct!$3{&!%h%%!$3{/E!$3{,E!$3{225!#f/&!%eG&!s~'C{!sv,!$Yw3CtO1QC!%eG$25QCv!$Yw,Cy!#Hr+F!#Hr$[QCw!#Ui%8!#Ui55!#Ui1D\!$Yw>29!#Ui'D7!#UQ$D]!xd,]!#UQ/!$=x%!#UQ1y!#UQ+D[O2O1SD^O2SD_!#UQ-D2QD^O!#UI%D`!#M,A_!sY$4!s@/D^O1SD!%00eCyQD4QD5QD^QD!%-G&D!%-G+!s=$!$Yw7D`!#SE+!vC+V!vY&!#5>&b!#SBID]!w:'}!uJe!#Oi$D=!#S7,!$Yw%Db!#S4;!~@$!#c&%DdO2SD!y,&QDd!#S4%f!wv&gO!#S4$!sG/!#S4-hQ6GQDeQDg!sJ0!#S4$i!#S4+eQDe!#S4&eO!#S4'eQDe!#S4FfQDi!vIdd!u4$!xd%d!$YwADh!#S15!,q<$DjO2SDk!#S1/k!#S13XO2SDl!#G6%!yO%lO!#S19ZO2SDm!#Hm/!#Ge&!#S1?!&F9&!#RK&?O!#RK3!-bj%Dn!#S47B!sg2B!sg%B3!sR1!#Rz3!,6A42!,6A22!,6A'DB!#OX3!,6A+B5!s?'tp!#Q|,!#RU-!$CD&[!#N~6!#R#2DE!#Nt4!,5j2DFp+02!,5`4!#P~'oeQDo!ua&I!ua5J!ua3J!ua+F!ua4!#QU&!#R;,!#QH$cQD!ud%!#R-1K!uy5!x9%!#Q3$SD!,<+%D!,<+6!#QX3!to%!#Q;$!v85M!sT2!t7%!'iQ$!s0$!vB5!,|/%DqeQDqQ6l!#Q&+!#Qy&B;!v>'UQB<O2QB=!#Q\0!#Q,'!#Q\-!&6O%B^!#Q\4]!#Q\41T!#Pe&SD!&9S%D!&9S3!#Q046p!#Pb&!#QZ2L!sP2DOQD!ut2Q!#Pr'seQDs!#QE;3O2SD!'Z-%D!&5j%Du!#QE<!+<|%D!,if%D!,if&!#QE5!'h{%D!%3a%D!%3a&!$Yz~!$Yz~!sH$!#PZE!$Yz~!$Yz6!#MX2!$Yz~!$Yz,DU!$YzD!#=S$!%8l%1KQD!-x,%!$Yz~!$Yz?3@O2SDy!#M/-!&p3%Dzp+02b!zz&!s;'{!}s$y!#M2'fQDy!sF$!$Y}+S!{}$p!#L{&Yp+02\p+02]!$Y}~2!'s[%!#M$%!$'7%D|!w9&}!w9,}!#5w'WO!#M$~!#M$~!#M$58!#M$%!#xO/!#M$&8O!#M$3F!#M$,F!#M$38!#M$%D\!#M$&!s~&D_!sv,!$Y}3CyO1QD[!#M$$8QD\!$Y}1D7QD7O3SD~!s:-6!w\$6!$Y}$E0O3SE1!$Y}$E2!$Y}'D~QE2QD=Q5cQ!sE$!#~$%E0QD6Q97QD6!$Y}6D6Q!$YR1D!sQ$!$Y}-E3eQE3!$Y}5DdQD!13q'E4p+02Z!$Y}$Dd!#N1$E5QD>QDcQCl!$Y}4!sX&!$Y}'E5O1QD>O!$Y}/[!$Y}-D@!$'@+O1SE6QDj!$Y}0[!$Y}$!s@$O!$Y}02>!si$l!{_%E7Q1KQE!#P%%E8!#G,+!,b|$E9QDlQCl!$Y}7E8O1QE9!x5%>QE7!$Y}3DA!tx/!t',!1@>$!$Y}@Dm!sb9!'Xx$!$Y}/`!$J6A!$I<'!$J<&!$Iw'RO2SE:!s;2!yw$!s\/!-cR%E<!sL/ZO2SE=!t03!sE+N!$Xq&E>!$In2?O2SE!s'$@!$K#,!'ds$SEAO4SEB!t8/\O2SEC!uH9!sK+P!t>+D!s;,TO2SEE!t3-!$\?%E!'V&-2XO2SE!'^w3C!&6m$SEH!u63=O!$LJ,nQB!,9w%EI!$Uo%EJ!$Z4JQ!u'+K!s;,UO2SEL!t--!'`P%EM!u'/YO2SEN!t$<!,:V&SEO!u53>O2SEP!u80!'dL$SEQ!u6%!-i&/Q1KQA!'XK$O2O2SES!uKBO!tI+T!tI3!|s$!uV$V!tL-u!sU&WO4SEX!so,WO2SEY!t63B!'c3%E!-g2+2SO2SE[!sJ-!'dO$SE\O4SE]!$PY+^Q!$VX$]!$ZLF!$ZU7@Q1!1;Y,SE!0|=,!s9'_!$Yd%E_O2O3SE`Q3dQ!0{f'!'bT-!sd$!$Yd0oO1SEa!sI&Ea!$Y_,1!$Y_&1!#ng$EbO4SEc!$Y_%!ur%!z9/ERQ!wr;E!$^0%EdQEVQEWO4QEYQ!vG1!$ZP2@Q!$Z@/Ee!vf5!0s7$!$Yh'E`O2SEfO!$Yh0C?O2QEf!$Yh2E`!$Yh@!u_$O4O2SEgO!$Yh,!s^$Eg!su$!0rK%Q!0rFIE\QE!,FI$!ut$!-dg-2[O2SEhQEX!s;/]O2SEiQERO4SEj!~CB!#6U%SEkQE;QE<O4QE=QEBO4SEl!|o4{!|o-!'t#7nQ4!,E?$!|b3AO2SEnO2SEoQEFO4Q!#4y'EHQEEQEIO4SEp!xI,_Q!x&%^Q2`f2!x&,!#d&%>Q4MQ3eQEU!$]@+EbO3SEqO3SEr!s?$}!t-$!1PX'K!~;$!#@%%sO2SEt!sM8!#Gv$Q!~a%!'15&QEtQ4OQEUQ3h!t8$Q52!sv,!$T{1Es!sA%97!#3V$1O6O6O5Q3SQ1;g02KLSEvg02LSSEwg02M8SExQ3h!&<b0!~D%Q!}e%yO1SEzO1SE{!|o&E!-S5$E|O2SE}O2!w6$SQ1;f!0h`&!1a4%!%vm%SE~O!/gs$4SF0!tZ%Q1w!s]+QEvf0Q!sp$!sP,!sM'!v9+V!sH$O2QF!$:T$;QE~O2!vZ31wO2SF1!sR&SF2Q52!sb+6!t>&F!t7%e!tM+Q1w!tN,eQ!v9%`SF3O6!x]'w!x]-|O3O3SF4!w^$w!v1$|O3!t,,4QE~Q1;e!#?k-a!z4'!|#-ElQ!{4;E!#:t%F5Q!zw-!zfE!#7RK!$jf4!s%-Ez!#7W,F6!#7j3F!$js3SF!$jc&F!$jc$F9!#7}/!#7Z'1LQF!$jc1V!sA-6!sA&E|O4SF:!#7d0!vY@F5!~Y&E~O2SF;!vS4SF<!vV%!#7a2!#7d$=O1SF=!uF,>O2SF?!~h7!#7l/F9O2SF@!#7l1EeO2QF@!#7l2F!$jVA!ug$O4O2SFA!#7l-!s^$FA!#7lWIQEE!#7l%GQEHO4Q!#D['ED!ys'SFBO4SFC!#7s+^O2SFDQElO4SFE!#7sB!#8v$SFF!#8y'!#8l%SFG!#7s2?p!#7s+FH!sw9!#7k1BO2SFIO2SFJ!t7&KQ4KQEMO4Q!#Cl'EOQELQEQO4SFL!|6,`Q!x4%_Q2`f3!#7v5!}e$f0!1'A&!}c%!yB'!xp7!$tl?!}%2!}/8!s;+sO1SF!-#T$F!'}g%SFO!|j3!s$3SFP!|z'P!|z%Qg02NeSFRg02OQSFS!#Ah+8tO1SFT!|q-O!}4=MO1SFU!sz%V!sG$2!sg&W!#@y/13Q!1h1&!t_%XQ3bQFWQFX!sc%YO4SFZ!}t&!vj'3A!1}1$hASF[Q1:QEPQ1wO3SF\!#B,51!$x87J!tB,!1BY2F!zq$!~=5@Q!~5/`O2SFan010!s#$20000SFb!~FEQO2SF!1+B2F?O2QF!1+B3FQ!~FBZ!~F+d!~F0QO1QF!1+B$2PCSFeQ!~H5!}D/FGQ!|Q2FKQF;!|$+FLO4SFfO4SFgO4SFh!{x$f0!{w>A!wn%Q!wi+EwO3!$si%F?Q4NQFW!s2$YO3!s?0nO3!vu-101QFbg02QLSFiQF\QF>QF^QF`Q3l!yA$!-`2&!w~%j!s4'`O2O9O4Q3!0}o$0dHSFkp!#W@$VO2SFlQ3A!1R:$p+02b!yx$!uN%!u0%f0QF_Q!xR5m!uk8!#?U&56Q3AQFlQ4=!#ei&f!x?&Fk!0gA$!x@$!0Mg'f2f1O3O1SFn!#m8%!s@+1f0O3O1!se,!1ZT$4!%KU'SFoQFn!sF,3f2!sF0g00fU!tC%f0n20!u@'1!uA$00!#zs$!0jr&Fp!u$&FopB1!s>$1!s>$q!xW%!0HC$!1S~4!1St,!#j,D!0<EW6!/TN0FrO6SFs!#jjBSFt!t}$cQ1Vf0O2SFu!vw'Q1VO3SFv!0+,+Fw!#i7-SFx!uj%@p!%Ue$!s~$;O!/yk$bO4!}Z'=QFlO3g02RYSFy!s9&!yn/c!#<IEQQEL!#<I%NQEOO4SFzQEi!sE'KQFJ!}@$SF{O4SF|!#<L+_O2SF}QFG!%#@C!#=S%SF~!#=V-FB!%#C4@C!#<F+G0!st9!#<F1CO2SG1O2SG!#W:%G3QF!#NL+!u>&>QE;QEAO4O4SG!s'$5!#<I$aQ!|c%`Q2`f4!|c6!#<?'b!}Y+Fa!}=5!#F3B!#FE73Q8!1ju4G!#F&4G7!#;s%G7O2O3SG8!#Eo/!,h~-G6!#;a/!#;|'FT!#Ej$bO4SG9!#Ej/!#6s%CQFD!y21kQE@!#R5/O4SG:Q2`QFgO4SG!xu$`!#Eb6!#;5,3JO1SG<O1SG=O1SG>O1SG?!uS+2SG@!#5'6!#:W/G8O2SGA!#:W2aO2QGA!#:W2G8!#:W@!ut$O4O2SGB!#:W-!s^$GB!#EwDF|QF}!s81FQ4K!#Db/!{z%!y{,!u[%!y{4!#T>1?QEqO3SGCQE?!#Sa%GC!#T0/?!#97$GDO2SGE!sM8!#T0&?O2SGF!#T0&GEQ4OQE?!#T01?!#T06GD!sA%!#T0$?!#T0+!{q,!xj'!x'7!#N~E!s88YO1SGGO1SGHO1SGIO1SG!#Ab+GK!{}5L!{}'L!{}%M!{}0!/F_-!sd$!#_m0!t=$N!sI&GN!sh%O!|0&P!|00!{[%!#4<4FFQEo!xf0QFHQFf!#I-+!#CO4!{b1Q!{bEMO2SGR!{b2G@O2QGR!{b4M!{bBP!{b+S!{b0MO1QGS!{bZEV!#MF0GTO4SGU!vR:~!|:$HO4SGV!#8V'G0QG!#L]'aQ!v6%!|=Cn!|=&WQEn!{n'W!|=0!/^f%GXO2SGY!sM8!|='nO2SG!+rd&QGY!|=$n!|=2A!|=8X!sA%!|=%A!#]G3S5SG[!~;$!#]=1MO1SG\!#]$%G\!z@%]O2SG^O2SG_Q!#]'2g02T<SG!$|u$!sX$SGaO2SGb!#\a/E!~8&!1l|$!#<M&G`f0!t4%2SGcQ!sZ+!0zb$!sL,!sc%!sO'dO2QGFg02TZSGe!sB$g02UlSGf!t4,!#BsS!$U\Dg00Y:SGgQ1!0X%'!x3$hQ12Q1Z!%$C%3;O7SGi!$/9Lg00FbSGj!tdU!$[W%!&6='Gk!#DgC85Q!u7%GhQ1:O3SGl!sd+mO7SGn!$0cDSGo!us$JQ5l!0zA$Gp!#E,%1O2SGq!$5r'!1p3$cf!$K%%Gr!$/n3!su$s!#E3+!'`;$1!#E0%;O2!#b>,!x|'QGF!xz&QGd!#bN+!sE-g02W2SGt!s7$!zw$u!sU4G_!s5&4Mg02WXSGvQE?!#bm+G]O3SGwO3SGxg02XDSGy!#:K%G]!#bu,GxQGd!#bu2!'$8&!#3x=FJ!#EM0!#3u%SGz!#3x>!#CZE!#Xp-@!s%-!s5$!%NM$O1SG{!#:Z4|!s95}!#:m&}!~i%~Q3dQGv!#:R%!#:J'1LQ!sd$!#Cl51LQ!t:$2O3QG]O4SH0!#Cq5!v5&!#I^0!#G}$GbO2QEMO4O4QF}QGT!#@W%zO4SH1!vI%!#Cv5@QG>O1SH!-0l'SH3O2SH4!#7m6!#:}0~O2SH5!#:}2QO2QH5!#:}3~!#:}@!ud$O4O2SH6!#:}/~O1QH6!#bZWAQE;!#M7%=QE>O4SH7!#GP+EkQ4KQE<O!%Xd/`O2SH8!zC3Eo!zC0SH9!#MPD!#NZ$SH:QG2QEOO4QEiQF{!#MP4A|!#MP'!sq9!#MM1DO2SH;O2SH!'1%%H=QF;!#=^'!uT&TQEYQEW!#hK%H>!|<%bQ!xG%aQ2`f5!#=68GvQEUQGwO3QGb!#bx0cQ!y`'!y67!#bxN!}C>3QGJO1SH!#BL+1SH@!}&3!s$3SHA!}:&HA!}:$HBQFRg02YMSHC!}?6!sy$!#bh8!tI$!sA&!#bZ1GH!t?,D!#bU%HD!t?%EO4SHF!}l&!vG'!#bU%2Z?SHG!#]m%GbQ1wO3O1SH!2M<4!v+-!#bC3HIO2SHJ!sZ6!}v/KO2SHL!#\o1HM!~/DHBO2SHN!~/2H4O2QHN!~/3HB!~/BF!~/+O!~//!s^$HOO3dQ!#b>7!s+/!}e2!|F/!#@{$A!#;#%O2!~#'H8Q!}S'!{Z+!#;}$!{Y:!#bO&!wc/E!wc$!#b;%H4!#bT+HE!#bT,H4!#bT6HMQFiQHHQH3QHIQHK!#bO%H!-r%&!x2%P!s4'K!#bO+1E!#^i%!#[M'd!v6Sf0O2SHQO2SHR!v1?!uk3HQ!zP+SQHJQ!yU3!v_8!#E[,3A!so&1w!#js$HTO2SHU!yF&3BQHTO3SHVQ!#^,$3B!#^,/e!#7tEWQEY!#7t%hQETO4SHW!#L@+F!+p:%!#|q$HXQEZ!#8#0aO2SH!$3v0H:QFJ!#7A/SHZ!#8#D!#9J$SH[QH<QE>O4!wS0G!zI%SH\!#885}!#88PEO2SH]O2SH!%n+%H_QF;!#vE5GQEF!#88&`O4SHa!#7T$!xT'f0O1!xE;bQ2`f6!#^}>d!t{6!zA2HX!z+:SHb!t3%HL!yZ5!#9#H!s%=FNO1SHc!#5L$dO1!s$ASHe!#8p&e!#7W$fQFRQ!#t]+!#Vs,!st$2O3Q!#t7$FWQFU!#8<%!#tP%HgO4SHh!#8<&b!|e/!#3O%1!{q&iQF!#~57!#9G$=O1SHjO1SH!2P1'SHlO2SHm!#7i2n!}=7!#7i0fO2SHo!#7i2LO2QHo!#7i3f!#7iAh!#7i'p!#7i/fO1QHp!#7i5!z6&f!yo9!#r@6G1!#r@-HL!#6j,g!#6j-L!#6j7nQFiQHiQHKQF^QHl!#6j&gQ!#r0'Hl!#r0-Q!#r'$C!#V[$Hq!#444!|I0!#r'$!wO5r!|G@!#r'$HqQ4=QFpQ!#oo&DQ1VQFtQ!#m;&Ep!'ST$!#m;<HqO3Q!#m67f!#6/EFQE!'Tq$QECQEDO4SHsQ!#FZ'F~!}k$H!#5|0bO2SH!2990H[QG2!#5>'H\O4SHu!#5|D!#7R$SHvQH^QET!#K[$!tI&FQH<QEZO4SHw!#5|1B>!#5tKFO2SHxO2SH!$Io%HzQF;!#7v'!u|&KQEN!#M,%O4SH{O4SH|p+02dQ!x5%cQ2`f7!#5V>e!y'+Hm!xg5!#4s<!~A'!#Fh2@!,$0$H}O1SH~!#4O,I0!#4b3I!2-%$CQI1O2O3SI2g02Z]SI3Q4UQ3B!#4j%!'Q@-!sl$!sR$4Q!#m|1<5O!#ma%5SI5!#Pn;!#<G-EdQ!#<<+HYQ!#;h&H`!#?1$c!#Ec6!2^'+2SI6!|;7SI!#4g0I2O2SI8!#4g2mO2QI8!#4g2I2!#4g@!uQ$O4O2SI9!#4g-!s^$I9!$$o$[ISI:!%wl-6!$#4&I!#b{$I;Q22Q1lg02\Y!#`Q$]B!s-&`f0O1O4i2j2bs!yF$jSI<QEUQ!#5e$!%x$0g02^`SI=!wg$;QI4f0QH|O5!zE%!#58%m!%uV'c!%uV$7!%uV3I7O2SI>g02_PSI?Q1Gf!v{$!-<|,EUO1SI@!%%z+Q1{QEUQI;f<Q!%bY3I!%_%$4zQI;!so&K!s-%3F!1C9%!#eM%I!#@U+!sO&VO2SIAO2SIBQFI!sM5!#et%FIO2!#eq&IBQ51QFI!#eq1B!#eq6IA!sA%!#eq$B!#eq$g02``SI!'qd$Q1{Q6>O3O5O:Q59QI>O1O;!#f:'agSIDQEwQEUO!$Ck4g02bnSIEg02cKSIF!%MC+!zs%G!$Cz'IH!$Cz5IDf0QEnO2Q!sP,!$Cz/IEQIFQF1QEu!sy'IQ!sq&!#I]&1!sV3f0QGZ!sU%!s~,=!#g?+@!s\8!$$6%!s\4@!sN5!sk$!t^'JO2QEuQ!#gA$@Q!#g<$!t1%!#g<S!#em9!#e@R2Q!-cw%IK!#eE&IL!2e&,Gn!#eKBQ!$/a%J!v4&!2rR%jO2SIMO2!sB,!uy$NQ1cf!+8q%IOO2SIP!#eI-!#=>$A!&3H%!#eA/F1QGeQ1VQGf!x<$!2[[2!0_j$!vU+!#i,\!$->'!sSD85Q!#ht'O!2[v;!$w7,VO2Q6fO2f0!#gl5IIQIJO3eQIDQ1!|S%g02ch!s3'O6QEwQ!$K&%g02e2SIQ!|}&3SIRg02e^!}5'!s|,RQIJ!#g+2f!#9y6!#@9-5!#@9,HtQ!#?e&H{!#9y$dQ!#9Z$!#=`0!#g%<@!s/4!#K834X!#<l$S!#=#4T!s95U!#=:&!#J9$IVg02fgSIWQIQ!#\h5!si$!#\h8!t?$!sA,!#=m'@lO2O3O4SIX!#=L<!vQ1!#Ad$IGO2!vY@!#K^5@QHjO1SIYO!#=\,Z!w$5!#KB1IVO2SI[!#=Y1I6O2QI[!#=Y3V!#=YAX!#=Y'\!#=Y/VO1QI\!#g6WMQEN!#G7%iQEKO4SI]Q!#Uj'!$Hc%O!#G70cO2SI!'r@0HvQH<!#W$$I_QF}QHwO4SI`!#G:D!0R3%IaQHyQED!#S4$!tL&~QH^!#H]/!#G7&_!#G7KGO2O2SIb!t4&cQF;!#WF4E=!#TX%O4SId!xt%eQ!xM%dQ2`f8!#g<8!~;&nO3QIG!#g<$!#<W%gSSIeQH;!#{k3!2M>%!s4,!|+%f!uG$!#=#2!#:B$p!%6Y$!sU'SIgO1SIhO2SIi!#=$+j!#<Y5!#?T$H;O2Q!#u#$!sk-k!#;9&lQI!#O~&!sE+!tU$!s6+QIkO3SImdQImQFy!s@/!#<j8!tE%xO2!#<r'!uE2F!tX/nO1SIoO2SIp!#=u4E!#>S:!v],1O2Q!sa/@Q1;QIiO!2Lp%QH]O2!#=h%E!#=h%E!#=ho86QILO7SIq!#='TFuQIMO2SIrQ!#<V6F!#<V6Ikf0O!sy%b!#9:&l!w%3D!v@1SIsO3eQ!zS%!s@+g02h[!s80!$^]$IQQH;!#zn+IfO3SItO3SIug02ifQH;Q3h!s>$!#:e+uQIs!#:e2g!}[6!#3g1!~7/!#Br-BO2SIvO1SIwO2SIxO!#s8$O4SIyQI^Q!#3c&!}gAQ3!$?oF!#;G0GI!#:k2z!#:~4{!#:~&!$di$I|Q3d!#:y+!#za-!sd$!$6k/3!}x$}!sI,GH!sI&IfO4SI~!#:n5!uk%!s2&_!#fc5!{X$!#QJ$!v73!#:n2@Q!#:f/J0!#5?6!#:f0|O2SJ1!#:f2ZO2QJ1!#:f3|!#:fA~!#:f&J2!#:f/|O1QJ2!#:fW<QE=!#:f$FDQEkO4SJ3Q!#ZT'G3!y}<CO2O1SJ!t\$5O!#Zs$O4SJ6!#;6+dO2SJ7!wT1aQH^!#\/$J8QH8QGV!w='!tw<n!#<Y&SJ9QIbQEK!#V<$!sE%H:QHy!#<Y/!w}'!%Na,cO2!#jLPHO2SJ:O2SJ!#kh%J<QF;!#\j4Eh!yQ+SJ=!yN%fQ!y/%eQ2`f9!#;H;H]QItO3QIi!#;H/k0QIiQIxO2SJ>Q!#:x3G`QIoQ!w=%?O2SJ@!$7Z0QIh!#8H2G`!2}C&QJ5!uz&!s]+!#9%%QIw!s]5QIof0!sU4!$84/QIhQIwO2O2SJA!#90'!u4%BQGeQIwg02l6SJCQIv!#6#%!sK&iO2SJD!sK$hQJCQIg!sF'!tT1JDQJ!//T$JAO3SJEeQJE!$2q&J>!s<$e!$#S%!vY%3SJFg02m<!vi'!s{+JFQJA!#6k2h!x{0J6Q!zs+!zb%!x\&~!#37&p!#G,'SJ!$Qm%!xjA!#J]W!#6Z1G!#6A'JH!#6T3JI!s95J!#6g%JJO2O3SJKQIW!$2e8!sd$!$2e8J!#6_&GOO4SJL!#JO;!#3<7J@!~w+QJ7Q!vK/SJM!vN%!#6b2!#JX,G<O1SJNO1SJOO1SJ!2ki'SJQO2SJR!|t7!#6}/JKO2SJS!#6}1J0O2QJS!#6}2JK!#6}@!ut$!#6}$T!#6}-!s^$JT!#6}WZQEh!#6}%}QFFO4SJU!#:N+H=Q4KQET!#Je0eO2SJ!+A'0J9QHy!#5o4!#7b3p!%Uk$!#Dr'JWO1SJ!,Lp$!#>c%JY!#75D!#9$$SJZQJ;QEk!#Ou$!tD&[QIb!xb'!#75:d!#75RIO2SJ[O2SJ\!tI&]QF;!#Le4EC!}O&O4SJ^!}I%gQ!y?%fQ2`f:!#758GvQIpQJ5O3QJ@!$3m0hQ!zh'!z-7Q3!$3mI!~>/!s879hO1SJ_!}w/!3/F3!s$3SJa!~B'!3/Q$JbQFRQ!$3h7J!3/G1!#U~,!tD$!$3h5!#me&SJcQ!#zM$Jc!t5%dO4SJe!~j&!v='!$+41J@!$+4&Jf!#zR6@Q!~-/gO2SJh!#uq1Ji!~?EbO2SJj!~?3RO2QJj!~?4b!~?Be!~?+k!~?0bO1QJkO!$3,F!}u2!{h/G`QJX!#Az/D!#K&%J!&q2$!~G&JVQ!};'!{&+!#LD$!{%:A!wB6!$3=/JR!#{Q+Jd!#{Q,JR!#{Q6JiQFiQJfQJQQF^QJg!#{Q%Jd!#{Q+Jg!#{Q%!%Im$J?Q1V!#zK%In!$mP5IF!$mP-1Jf1f2O2SJm!$mH%1J!23~$!sU,!$m@3JnQJm!sF,!$m@42nD!$m@J!tm&Jn!$m=-!w'%!#5v'p-0!#RMqg00Gi!sB7f3O6O7SJo!#Rg'!#ia@!3N\'!#Vt$!&$D/!#SFAi2k4__p!3M;$k!uZ'fQFuf!zI$pQ1J!t%'!28W$1!%W{0kf0Q1cp!%gT$j!%R,$Hp!$Oh/!$#e5In!$#e1!#Xx$G`QIEf0O1!{~0E!#XL&V!#F['6>QJW!#Tm+!t%%1EQ1VQJ?!t%%1!$:Q3j!#<pEHQEC!#<p$H8QF~O4SJq!#D/+H_QHRQED!#<p0fO2SJ!3;x0JZQIb!#;R4!#<p7HQ!#Va/!#MS,s!#<jD!#>m$SJtQJ\QFFO4!#3v,vQJ;!#>m/!#<j5e!#<jRJO2SJuO2SJ!-/[%JwQF;!#?S4Ei!#?%%O4SJx!#4f$h!#4H&SQF_Q!#8/2p+02gQ2`f;!$%h3=QHUQ!$=8:k!xEFOQEi!xE&YQH:O4SJyQ!#Al'HzQHX!u9$!xE/gO2SJz!sn0JtQJ;!w,5!xE8I!xE5!wQ$SJ{!xEE!zB%SJ|QJv!zE$!zB,IaQJ\!zB0!xE6f!xESKO2SJ}O2SJ!-8c%F!#CQ5FD!zY&O4SK0O4SK1p+02iQ!$=c/!xI:hQ2`f<!xI4!#zz&G[QJ[!$[1$K!#fA5!$G{$J!$b}$K3O2SK4!#RI0!w:&!#Ql&GcQ!sH+!$bk6I!$bk&K5!#Q_'J[O2SK6!#cl%I!#cl%IQGoQ!$]x&Jp!'ev&?O!$]x?K6!$]x&K5!$]x5K6Q!$]h%!sE/K!s5'!#E[$J[QGwO3SK7QGyQJ[!$]P3K7QK5!#Qv2kQ!w]'Jh!w?5!#`XE!#Q36C!$y64K!3{>4K9!#EX%K9O2O3SK:!$\[;!sd$!#EX,!$@p,C!$yd&G]O4SK;!#Pt<!}z1!{9%K4O2!~&'JzQ!||'!zn%<!v7%!#Pt5@QJOO1SK!%5$+K>O2SK?!zz7!#EK/K:O2SK!%@72JhO2QK!%@73K:!#EK@!ud$O4O2SK!%@7/!s^$K!%@7X>QFD!#5S%tQH[O4SKBQ!#:O'IcQ4K!~J$!#5S-hO2SK!%^:0J|QJ\!#4;4!#5S7J!#5S4D!#3=$D!#5SD!#7P$SKEQJ~!#7S$KF!xW,J9QJv!#7S/!#5V5g!#5V,SK!v@8!#5Y3LO2SKHO2SKI!#5Y'!#893F}!#7m&KJO4SKK!#:x$jQ!y?%iQ2`f=!#Pd;Ju!$]S$K4!#Pd0kQ!zX'!z-7!#PdK!~%7!$KJ%K!4$02!s$4SKM!}s'M!}s%N!#PM;K!-?\&!$KJ'!#O0-1!3r,'SKO!#P:%K!-@{$KPO4SKQ!~0&!uk'!#Kv1K4!#P:&KRQ!$\A7!}\/SO2SKT!#P:1KU!}mENO2SKV!}m2K?O2QKV!}m4N!}mBQ!}m+W!}m0NO1QKW!#P:G!}K2!#P:0p+02K!$\A,!}e%KCQ!|_'!zH+!#:F$!zG:A!w26!#P&/K!%?o,KP!#P&,K!%?o7KUQFiQKRQK>QHIQKS!#P&%KPQ!$\6'KS!$\6>l!v'HHR!ui?!#E,+HJQ!xz3!v+8!#E,Em!#6XETQF}!#32$I^QHv!#9h$!sB%J<QHXQFF!#6U0iO2SKX!u`1EQJvQH:!#UA$!sc&9!#6U8K!#6U4K!#Bn&Y!#6UA!#8R%SKZQKI!#8U%[!w',JZQJ~!#8U/!#6U5hO2SK!+\H%K]O2SK^O2SK_!t@9!#6^1MO2SK`O2SKa!#6^+!#9D2H8!#8x'b!s,%c!#5w$!$[v2!xU7jQ2`f>!#E96!#6g&!'?p6!z%3X!z%2SKd!z+'SKe!t6%KT!ym5!#7M<!s%/!#B5,!46h0SKfO!#793g!#79&g!#6=$hQ!$Mt1!'F_-!sg$!sM$i!#B43dO!$Mt'Kj!#B//!uT%!v/0!#<\-<!#<\,KGQKJ!w\%k!u~%!#B#5!#B&$NO1SKlO1SK!4+f'SKnO2SKo!}G7SKp!#7C0!z$$q!#7C2TO2QKq!#7C3h!#7CAj!#7C'r!#7C/hO1QKrO3dQ!$N,0!+tl&J}!$N,$KsQ22QI<QJ:Q!$M[6Q!$MV'Kif0QKc!$MV$k!#69&T!$MV'j!$MV$>!$MV3KpO2SKtQ!$MQ$=!~K&!$MQ&J:O1SKu!$MQ0J:QKsf!3+c$!$MQ/K!#Jw$4zQKs!so&K!s-%!$MQ2Ks!~C+!sO&VO2SKvO2SKwQJ}!sM5!#M@&}O2SK!+F}&QKwQ51QJ}!$MT1K!$MT6Kv!sA%!$MT$K!$MT$Q!$MO$K!$MO2Kt!$MO$!}v,!z8'!y^7!#A_H!};-9g!}%3!}51y!}5'y!|f%z!#AH/!%vP'>Q!#jj7!%v,$K{!#AY&d!#AB%!}C%SK|O4SK}!#AB&!uN&!#=62H!$f$$K~O1SL0!#L$8!|w$L!u-,L2O2SL3!#Ao6!}D,L4O2SL5!#Ao1L6!}U7!}R1zO2SL7!}R3oO2QL7!}R4z!}RB}!}R'L8!}R0zO1QL8!#Ao;!#;54!#:k/]!#:k,K_Q!#9B%L9!}M$f!#8{8!#AX:H!#AX1o!#AX,|!#AX-o!#AX6L6QFiQL0QKnQL2QL4!#AX&|!#AU%L2O2!s1'4!$g75L!}K%L:!#@+4!uF&!#;b0L3Q!xD5;p!#;e>!#ko$L:!$g<1MQ1V!#il[!#i3,!%W?D!#hL/JpQ!%Vz0!#h61N!#h6'Np+026!#h6>L:!$hu:n!#CeEDQH!,;_$QJ7QIa!#>Q$!yx+HXQF~!#Ce0jO2SL<!zU1ZQJ~QH[O4!#BJ/!#Ce7L!#Ce4!{%$!#S9C!#E\&Ka!#E\2wQKI!#E\/!#C\5i!#S3%SL=!#afKNO2SL!'cZ'F;!#F?4HY!#Es'O4SL?p+02lQ!zH%kQ2`f?!#C/>m!{C+L3!zz5!#87?3!s%4!#S,3CRO1SL!2T2$LAO1!s$ASLB!#8V%LBO2O3SLC!'bf;!st$!#8[+!$?D'I}!#B_&4SLD!#8B%!uY'!#7N4!#7s+O2SLE!ux'!&>]$!&<Y$K]!#=e+SLFO1Q4`QJ}O1O3SLG!#B9,LH!#7e/LCO2SLI!#7e1L3O2QLI!#7e2LC!#7e@!uA$!#7e$J!#7e-!s^$LJ!su$!'b-/>!#6'&^!#B9$LK!'ax+KxO2QLG!'ax8!yW'!se%L3!#B1'!-hG;LHO2SLL!'_9%>QK]!'M\>1{!'Nn\h!'M1/L!'N}$2SLN!t?-o!'Nl&2Q!sG$!'W/0Z!'N71[!s62\!s62!-iC12!-b'12!-iC3!tj'O!s,%PQ1{QLNQLKQJ}!'[M%!v@2pQLMO2QLOO3SLQQ!sY%22fJ!'_T1LPO2SLR!'_T6L!-mf$!'_T$L!zq$LF!#E&%LK!#48+K!/j]$SLSO2SLTQK^!sK6!#EO$K^O!$kz'LTQ51QK^!#EL,!sq'!#EJ1LS!t5$!1Vi$t!t;&UO2SLV!$$@%LVQLSQ57!sK$!sH$!'_4,!s:&tQ1!,zq&1t!'_4-LL!'_4,!ve$!vO4!|`%5:QLQ!s=%O!'_4&LRQ1!'_4+LPQ5;!sK-!'_4-!t$%P!'_4'?QL=!{9{i!yM1W!{9%!{6:W!{64!z~C]!z~B!-f|12!-j'7!tk'X!'_Q0L=O!&S%&L=!&RF%L!+SA&!'_Q/!&L`,!#;S'j!#;S'Y!#6^+O1SLZQ1`QK`O1SL[fM!'_a+@QLY!wL{j!u_1!'_P&L]!wO:\!wO4!w?C^!w?B!-gr12!4lV=SL^Q1{QL]Q5FQL[!'_w8L]O2SL!'_w4!sb$O2QL!'_w0L!'_w5@QLZQ5I!t1$!'_p,A!x50k!x5+`!wc{k!us1!'_i&Lb!wc:a!wc4!wSC_!wSB!-lG12l!wc?c!wc$bQ1`QL>O1SLd!'`@6LbO2SLe!wf5c!wf&e!wf1!'`@6!&Uc&L`!|P/!wy$dO1O3QL`Q5O!sy%QLd!'`7,D!1nI$SLfQ3G!sc'!']81!#EZ+OO2!~4%!'`D5Lf!tJ-!'`I&D!,9>$SLg!t,GP!t,,SLh!'`V3Lg!#YE,LhO!'`[2!&px$1t!tV0!sa%B!0G%%Li!#CI-jQ57!sA%!s<+!'`u/LjQLi!'`m6DK!su&k!su/l!uO<S!uI%m!uR'nQDKQ5_Q9!#DQ$EQ1nQ4XO1SLoO2SLpQ!'`~7Lq!'`~0LlQLk!'`s1LlQLnO2SLr!tv&Lo!#Gg$s!'`s,!s3$!'`s+L!2iT&KQL!-TQ%Lt!u]'!#=U$!'`s$Lu!'`s/!tN$!'`s,LuQLtQ57!v=%Q!'`s5D!to%rQLq!'`s'!u$$!s@$q!'1e'!3'?%QDL!w-&v!w-/w!v}3TO2SLx!#JW$yQDLQLq!w<$!}a+!sQ,!-mA2Lzf0fMQ!'23:!-mA+D!#:;,SL!,N#+L{!'28/!-m-7Lw!y0,Ly!xq%|O2SL}!'`c1L!3\:$QL|!{C&SL~!'+9@L}!sa-!sC-VO1SM0O2SM1!s>/L|O1SM2O!'07cLwQM1!skdvQLv!#Z$&vO2!#3#'M0!'`hQ1{Q1VQ6>O<SM3OBQL|QM!#[&&!ue$!|@&|QM2!'``7L~!'4A+L!3r#/DY!#F<$M4O2SM5!'4DIL{!sb&!wK%6!'0|cY!z@$!uG$DY!vI1M3OBSM7!'`e%M5!'4W/D|O2SM!'_`'|!'4?$M!'`M%M!'`M%!sG0!'4?,M;Q6GQM8QM:!sJ06HO2SM!'`M+M8QM!'`M&M!'`M+!s=$!'4?EM9QM!'`Md|!u4$!vA%!ul$!'`M@M!'`M2!#3++W!#:#$SM>O2SM!'`U/M!'`U335O2SM!'`U/M!'`U:37O2SM!'`UU!-lx12!-lx42!-lx<2!-lx12!-lx/DX!sZ3!'4O3!-ln42!-ln22!-ln'!t\%!s5'O!'1v0!-lx5D!|}$cQD!1t70!'1v%!-lk5!t/%!0:W%M!+qw%M!#lm%!'1v0!-lx72!-lx92!-lx72!-kx%MC!s3$O!'1y3!sF'DeQM!'`U&!-lx42!-lx2!s^+EO2QM!'`U4!-lx:2!-Br%M!'`U%M!'`U7!-lx:2!-lx%M!'`U%M!'`U7!-lx72!-lx92!-lx72!-lx'2!-lx4!sC&SMHeQM!'`U/3JO2SM!'`U:3KO2SM!'9#'UQ6pQM!'`U-M!'`U6M!'`U5!}J/LO2SM!'5U%ML!vt&L!}Z0Q6tQ!sI&Q!3kK93MO2SMM!sm&N!v}&N!v}3Q!sI&!'a,8NO2SM!'_R$!w-1Q!s<'!'a,7OO2SM!1S@%MP!w51Q!s?&SMQeQMQ!'6f;PO2SM!07t%MS!u|&!3~'&!'6f43!-mP%MTO2SMU!sT$!'Rb$!'6i63!-mP%MV!t#&!3kj&SMW!'a3~!'a3~!'a3S7qO3SMX!%Ec&MY!&--C!'a'~!'a'~!'a'~!'a'@!v}+!'a'FMX!'a';MZ!'a'~!'a'K!#3C$SM[!'a'J!#F%$!+mj+M!+mj%!'a'~!'a'L]O2SM!+mL%M^!#9M$3!-mH-3!,9U'3AQ1TQ!sS+_p+03CQM]!sK$!'a-+lp+02mp+02op+030p+033p+036p+039p+03!-mH~03!-mH/M!+D,%M`!wO&!/OR+Ma!uP+2O!';+~!';+~!';+5!-mH%L!-jD+Lw!';+'!-mH1QL!/J{$8S!s0%!';$0!-mD&L!4Q|%!sz+L}!sr,!#^4-GQ2eQLwO1QLy!#tH$SQLz!#VC'HQL{!#IO2!yb$b!#IR$cQDN!#V$%!-mO&Lm!#Uq,Mdf1!#Uq=!-m@+D|!#Uq,Me!xa,e!#Uq/!-mE7L!3O2,McO2O1SMfO2SMg!#Uq-M4QMfO!#Ui%Mh!#McAg!sY$6!s@/MfO1SMi!#UNe{QM6QM7QMfQM!2G&&!t#$!#?|$!s=$!'a'7Mh!#Sh+!vC+!#Sh$|!#5>'j!#SeIMe!s_&M!+9We!#PG$M=!#SZ2!'a0%Mj!'a0:34O2SM!0{2%MlO2SMm!wx'l!#So%n!w{&oO!#So$!sG/!#So-pQ6GQMmQMo!sJ0!#So$q!#So+mQMm!#So&mO!#So'mQMm!#SoFnQMq!vNcMl!u4$!xi%lO!'a0@Mp!#Sl;X!#Sl&rO2SMs!#Sl/s!#Sl36O2SM!-d#%!y\&tO!#Sl98O2SM!-df0!#Gp&!#Sl?!-mR12!-mR42!-mR<2!-mR12`!sd5b!sd8!#Sv3!-md42!-md,DzO2QD{!#P@3!-mZ+!zk+!#R|$cQM!+5+7!-mr5!tu%!0<q%M!02s%Mv!#P36!#S42M!'ab5!-n#2MFp+02!-n#4!#R3'weQMw!u|&!-n#42!-n#22!-n#'M!'ab4!-n#5!#RU$cQM!'ab7!-n#:!#R@%SM!'U~%M!,gl7!-n#72!-n#92!-n#72!-n#'2!-n#4!sC&SMyeQMyQ6l!#R7+!#S-&MKQ!#Ry/K!#N}&ML!#Rq1!#R&&!#Rq,!#Qj$cQMN!|G0Q6t!#Qj+!#RY0!#QJ%SMz!v6&z!#RL4!#Qm26p!#QG&!#R?2P!sP2MSQMR!#R&2!#QW&{eQM{!#R&;QO2SM!,>S%M!4EW%M}!#R&<!-n/%M~O2SN0!sT$!2QW&!#R&5!-n2%N1!t#%N!2F6&SN!'ap~!'ap~!'ap$!#QGE!'ap~!'ap6!#NE2!'ap~!'ap,M[!'apD1VO2SN3!#8?%KQN!3zx%!'ap~!'ap@^O2SN!3[|$SN5!#Mt%!-n8'3!-n8%!s8&SN6Q1TQ!sV+7p+03DQN4!sI$!'as'31!|-$p!#Mh&!sM$!t<$!-n;~03!-n;/M!/lu%N8!w<&!2Eo+N9!uV+!-n>~!-n>~!-n>62!-n>%!#y_0!#Mm&VO!#Mm0Mb!#Mm&!s0$!#Mm0!-n:&M!/n%%!sz+Mg!sr,!#Mm-HQ2eQL{O1QMc!#Mm$VQMd!'ao2|QD|O3SN:!s:-!#~s$!$=D%N;O3SN<!'ao$N=!'ao'N:QN=QM=!s2$<!'ao+N;QDtQ97QDt!'ao7tQ!'aD2|QDtO!'ao-N>eQN>!'ao5MlQMk!sQ&SN?p+038f!#HU'!#Nz'N@QM>QMkQLq!'at&M!'at'!s]&Q4]fJQ2eQN@O1QM!'at039fK!$:@+M!'at%!$,e+1SNAQMrfM!'ay,39Q4]fKQ!s@$O!'ay+Lp!#rU$KQM!'jZ%NB!{X$!&/v,SNC!#G{2Y!#G{%NDQMtQLqf5fM!'b--L!u2$CO1QND!xL%\QNB!'b-$M!u2-A!u24!t83ZO2SNE!yk$!'b>5N!sr-u!srD[O2SN!3IM,SQ1!'Jk$!$RY239O2SN!0wl%NHO2SNI!%s20!1j8&1!$`B$NJO2SNKO2SNLQ!%3k%<Q1?O1SNMQ3AQNMg02ndSNNQ1Gf2f0Q1}O4SN!']d$?Q4]!s;$4hQ1}!tU$Cg02odSNPQEw!uD$2SNQO3O2Q2_!t#&R!$\A/0!sp-!$@N43:O2SN!2yc%N!$,G$O1g030L!6+F$NUO3SN!|a$WO!%6A0!&2d'!uA'Q!u<&!vZ,NTO2SNXQ!uy%Y!uS$!t^/NY!uQ/QNP!#WW$O!0%Z$!u@4!tQ5!wh'NH!t2$O2!ta4!vh=QNP!uZ$!vc%Z!tAD57Q!xj$Q1dO!#rz'KQNGQLo!#8|$N!4YJ%!%D?'KQNS!sD&E!vH63QHQ!v22!s9$!t[;!sL-!x85;O2SN[!x8&\!x8$SN]O1SN^Q!x4%_O2SN`O!%eQ-lQNUQ1l!tj8!v{,[!u:$SNaO2SNb!za&c!t]/Nbf0!v_:`O3i2l1!5+X$!-bn&2QNT!$575]O2SNdO1SNe!$AL8!$B\Z2:!$@n1NfO2!$AC4!s6-!-ej2!-^513!-^513!-Zi13!-^5:Ng!s,%h!sT&!u`/1}!u&&1}!$EG+N!3pC$!$Mc-n!sD'}!sD%2QN!0@B&NiQ22Q1}f>!$PU/N!5J:$}!$PU'!$T@,N!#_#&!s6+Q5;!sX-O3eO:SNj!$Pe%!x%$NiO4SNk!$hH%!%%A$!yZ-f!zj-4!#6F5<O2SNl!$=u$2!z\&m!{X@4!{X,N!'u'%Nn!#4]%SNo!sj&pO2SNq!}h'g031KSNr!{G$!zg'^O2!zq'!tI$!s%$rQ1;!sL%!#G2$SNs!sK$O1!s,'N^QNb!vT$;QNs!#O}%!sB%!$CL%;QNbQN^g031hSNtQN]QNa!$@6%!s2%Na!$Cu+N!$Bl$!+K+$SNuO2QN]Q57!s?$!s<$3O4SNv!#@-&!sd$!#^4$!}=%wO4O6O3O4O8!s>$lQNUO2O8!#;M$QN_!u\'!v9$!#4A%?QNpQ1?!wq&!v{$f0O2!w,,5!#3_5=O!$M2%Nx!w7+y!s|%2O3i2m1o!w6$mQ3@QNMQNqO2QNm!&$|,Ncg0332!#3]$N\!~W6^O2SNz!|Q,!{r:!~fe;O!~f2!3L5&N|!|o:{!$NF3!~yB2o!~yB!-bp13<!$NF<O3SN}Q22QN|!t[$bf0!$NC4N|O2SN~O!$NC2!s`$O2QN~!$NC+1}!sM%!s1$Q5FQN|O1O3e!{%'!{M$Nt!z/$]!z|'a!s5&Nw!zM'!{6%v!zB+<O6i2n2F!#L-$nQNZg034C!#<N$6!{W$!$&~$!&/&-!~u0QNIO2!#=[%SO0Q52!#=k'6!#:=51QO0!#<%1!s9$!#<%C!,M;&NH!{3&!{0&S!u}%!t87NL!t84NL!t8<!sn%!&D@'f!uR%!&0e+NJO3!/q6$O3Q51QNIQ3h!s<$!u_'g035!u['3!xe$QO5SO4Q!tq/!s5$QNM!%NJ-3?!$rT<!$qU0H!&mW%2!$t9%31O2SO!0eb135O2SO!0eb,K!,U4%O!0eb-39O2SO!0eb8QNE!$rR&H!/4],J!'w>%O9!$uf/3;O2SO!0eNA2!/3e0!#3I+!%Se$O!sY-J!,[t%O!+'W-37O2SO!+'W<!/3p&SO!+'W/!$vt+]!$vt3!sk+I!&n[%O?!$w,G!ta+0!tB+@!vV'zO2SO!0ep,K!%ZA%O!++a-38O2SOC!wA:F!s|+!++Y%QNdO2SO!++W,J7!sH&!$x@-NX!$w{I_O2SOGO2SOH!$w~'!t%,!3j{$SOI!u#/6O2SOJ!s~3L!''E%O!++M+3!x;$!++M,H!3i$%OM!$xs'ONp+03=QLEp+03<Q!'fZA!0dY+SO!0dC&O!%JF$OPQ4Tg036\!$wJ3!'d7$OQQK{QNJO4SOR!$w5%!tM'!#4v%!&#&43Q2LO1SOSO1SOTO1SOUO!$wM+OV!u+'QNV!$v~,OWQ!$v~-OPO2SOXO!$v~1EO2QOX!$v~2O!0c9A!u2$O4O2SOYO!$v~,!s^$OY!$v~42!#4o&X!%3z$1}QNQQNVQ1!,YmTOMQO!'Y]%OJQOK!y-/:O2SO!/1X&ODQHXQOI!~{1<O2SO!3o/0O@QOEQ!{y$!{l:!#IP$!#374!~,,^!~,4!{s%!}tD!#6+&OHQO7O4Q!#5Y4O;!sH&AQ!#5@-!#Rz&!/@J/!u26!|w,`O2SO\!%%t,O<O4Q!#4s'!#4X&p!+Q#%O]Q!#40&O4p+03!$|4&LE!${M&3=!${M:OWO2SO^f0Q59QO^O1O;QNjQNk!$sL%3QN\QN}!$pR0N!$7Z+N\!#a%%N!5X9%!$pR04QNoQ1xfA!$ox+4QNn!#DA+OG!#D4~!#D4%<!#BB1O_!#D4%O`!#D48!sG$2!#C|O0!#C|A!/#n13=!#D4?OaQ22QO`Q5FQ1x!$p;8O!y>$b!#D63!sb$O2QOb!$kS/O!&&s$!$p;/!we$5I!t1$SO!0iv$!$p>$5QN!0[=+QO\!wl~!wl'=!uz3d!wl'e!wl:d!wl4!w\C1!w\B7!s62>!wlAf!wl$eQ1x!$p<6OeO2SOg!wg5f!wg&g!wg1!0$/$!$p<05QNyQOcO3QNxQ5O!sb%Q1x!$o},!#Nx'>!#Nx&OhQ3GQ5x!$7U+OcO2SOiO1SOj!$ot3O!-Mf$!$oo+!4$9%Ok!sm&Oj!$oF3Ok!#mK$OjO!$oA2DyQNuO!+SS'!0~'$!#RW$OlQ57!s9%!#RR%!$o#+Ol!sU&!$lt$!,Pv<3BO2SOm!s}/nQOjQOmQ5_QL!2Jw$E!+4;&3QH}!#>E&o!#df%EO!$nl1Op!$nl0On!uZ$m!#^G$Oq!$nw1!t>$O2SOr!sM&O!$nw$O!$nw-O!$nw0OnQ3l!v4%Oq!s1$SOt!se&1KQLo!s:$O2SO!$nw,!sa$f0!sA$pB012>!tJ$q!$o/,OuQOtQ57!t|%Q3l!$o/3Om!s[$rQOp!$o/'!vP+Op!$?j';!w-3CO2SOv!xz&!$A_$SOxQOcQOvQOpp!$1L$!#3&&!#:]'c!$nu1Oyf0fA!$@&%1}!$@&2f!$@&'!tJ/DO2SO!0yS%O!#t<$SO|!#9m'O|!$@=/fO!$@=5Ox!wl&!$nx2O!4X8%!zz+SO!$nxAO}!sa-!sC-dO1SP0O2SP!$nx/OjO1SP2!$>+dOxQP!$nxcOwQOw!#\;%Ow!|B$QP!$nsR22Q1d!sk&1dO2O<SP3OBQOjQP!$n{&!uh$!|O&jQP2O3eSP4!$n~4O!$n~,!xB+!#48$!$e,$SP5O2SP6!$B?IO|!sb&!wQ%7!vOd{QO!%71&O{!vO+P3OBSP8!$ny%P6!$BH;EO2SP!2ID%P:O2SP;!z;&P:!$BH$P!$nL$SP=O2Q1fQ!sG0!$BH,P>Q6GQP;QP=!sJ06HO2SP?!$BH'P;QP;!$BH%P!6?&$!s1%QP;!$BHEP<QP!5eJcP:!u4$!xx%!ul$@!$o9?P>Q6MQOiO1SPA!x|'jO2SPB!$B&/!vN$C!$B&-PC!$B&:IO2SPD!$B&T!-W512!-W543!-W5<3!-W5131!sd%MU!sR1!$Ap23!-W543!-W523!-W5'!tT%!s5'!$>|03!-W?+M!5b>%!$>d$3!-W?5!$8Y$JQN1!$>W53!-W?2!tT%!-VL%!$>W23!-WI2!ts%!-W6%P!uH$!-WV4!sF+FeQPF!v&&!-WV43!-WV2!s^+GO2QPE!u{4!-WY5!t^%!/&6%P!2,f%PH!x90!vH&!-Wf:3!-Wf%PI!vU%PI!vU7!-Wf73!-Wf93!-Wf73!-Wf'3!-Wf4!sC&SPJeQPJ!$nC/\O2SPK!$B;2]!v['UQM^O2QM_!$B31]!$B34N!5Z>%N!5Z>4!$6y%!$mf;_O2SP!,N1%P!539%PM!$B@3PL!$B@4!sj+`O2SPN!$BM6!s<'!$mf7aO2SP!$C@%PO!$Bb1!s?&SPPeQPP!$Bb;bO2SP!-cy$SPR!y=&R!$Bb<!-XJ%PSO2SPT!sT$!1j|'!$Bb4!-XM%PU!t#&!,PS$O2SPV!$mf~!$mf~!$mfTuO3SPW!$mf&PX!$B7C!$mf~!$mf~!$mf~!$mf@!v}+!$mfFPW!&NX%3lO2!$mn8PY!$mn~!$mnL!|;&Z!$mnK!||$!-Uh+P[!u[$!$mn~!$mnMoO2SP!3;>%P]!#8x%!2Kh%!#36$Q!#8W'SQ1TQ!sS+^p+03UQP\!sK$!$mn'3>p+03?p+03Ap+03Bp+03Ep+03Hp+03Kp+03L!$mn~3!3y'&K!w4$!-T:%P!$\l$SP!-\s+P`!#R$$!#OF$!$G#~!$G#~!$G#4!/Vj%O!,0i+OxQ3FQ1}O1SPa!#QZ$eO!$G/,N!x?$bg037H!$<$$Pc!$G21e!#e/%O!6Au%!t,+O}!su,!,%{3OxO1QO!$G2%eQOy!#U5'<QO|QOcQOz!#Tj%h!#Tj5e!#Tj1Pdf1!#Tj=i!#Tj'P:!#TR$P!$mi+P!$mi0iO!#TR6|!#Ij%f!#TR-P5!#TJ,Pg!#L'Af!sY$7Q!#Swg|!sp$8!#R6%!#Qt24O4QPg!#Qt+P!$m2/P:!#4Z'h!#QqIPe!s_&P!$m2e!#N@$P@!#Qf,!$m,%Ph!#Qc;FO2SP!6ZC%P!wQ$k!wL'j!#Qc%!43x$SPmO!#Qc$!sG/!#Qc-nQ6GQPkQPm!sJ0!#Qc$o!#Qc+kQPk!#Qc&!&i2$!s1%QPk!#QcFlQPo!vIdj!u4$!#Qc$j!$m,APnQPAQ!#QM1!uK$!446/P!4462!%8%%!#Q@O!/U@$!sj%p!$%5%!#Q@1!$`Q&!s|1Pp!$}w,!#Q@&!{x$dQN!#:^/!#Q@5!#PN&!#N<,!57#'!#N<&6!#F_&MV!#N93!#Pu&rQN!#Ml0!#P]&!#Ml3!/S$%Pq!t}%Pq!#Ml6!#Pm2PG!#Mb49!sJ3Hp+03:!#MX4!#Ol&reQPr!un&9!un5:!un3!~3'QPH!un4!#PC&!#Q%,!#P6$cQPI!wm0!v-&;!v-;!/S<%P!2#-%Ps!v-7!#PF2!to%!#P%$!v85=!sT2!t7%!3w:'3>!vB5!sC%SPteQPtQ6l!#P5+!#Pg&N!6+Z,N5O2QN!5=#1!#P8'!#Pg,!#Ox$cQPM!#Pg3!#Ox'!#Pg0!#OX%SP!1,l%P!1,l4!#O{36p!#OU&!#PM2!$lF2PRQPQ!#P82!#Oe&veQPv!#P8;cO2SPw!sQ&x!uM&x!#P8<!-'8%Py!sQ&y!yd'!#P54!-$y%Pz!sQ&!3l0$!,N`~!,N`~!,N`%!#OOE!$kn~!$kn6!#LE2!$kn~!$kn,PZ!$knE!xo$!$dv+P{!#L$$!$kn~!$kn?40O2SP!/3V%!#3u$T!#3G'R!zw&!,rm&TQ!sP&SP}p+03VQP|!sF$!$kh+C!{z$p!#Kb&Ip+03Lp+03M!$kh~3!,aR%!#Kg%!-EL$!w3&!5:t+P~!#Kd'GO!#Kd~!#Kd~!#Kd5!/L\%!#v<0!#K\&h!u`$QPbQ!#KG3h!#KG%P!$kS&!sh'Pf!s`,!#KG-<Q2eQO|!#KG,hQP!$kS2P:QP:O3SQ0!s:-9!wF$9!$kS$Q1O3SQ2!$kS$Q3!$kS'Q0QQ3QP@!s2$2!$kS+Q1QP9Q97QP9!$kS6P9Q!$k$1P:QP9O!$kS-Q4eQQ4!$kS5PjQPi!sQ&SQ5p+03Jf>!#FW%5xO2SQ6QOcQPiQOp!$kN&A!$kN'!sX&Q!&5o&Q6!v;&!$kN-K!,Lf$!z[&C!$$f+O1SQ7QOcfA!$kI-KQ4]f?Q!s@$O!$kI+@p!#o-$KQP!31|%Q8Q1KQQ!,TI$SQ9!tv$pQOpf5fA!$k,-@!ti$9!w~-nQQ8!$k,$!,MQ,PD!ti/!$,k$!$ji3B!$ji,I!sV4!$KC-P!$;t<!$;^1L!$<~,p!$+-%Q!,Mu13FO2SQ!s\/!-zI$SQ!$ID/JO2SQ=!$<-A!4|H$3!$KM2O!,,[%Q>!$?P0LO2SQ?!$=0=p!,^$$!$?<3p!-<Z$O2SQ!,Nq,O!$I1%QA!t3/HO2SQ!2/~3O!,0O%QC!$@<8n!$KC<!t$+4!$In&QD!$KMPA!s_+E!uL3oO2SQ!wX$G!t{-!&F+$SQ!2#N-3IO2SQI!wXBl!wX+SQJ!sC3nO2SQKO2SQ!$Iv,O!0Zy$SQMO!&E35M!%}A%QNO2SQO!$B6H30O2SQPO2SQQ!$B9'!t?,!'DV%QR!uT/GO2SQS!w}4!,FC%QT!sP,CO2SQU!sJ-!/,i%QV!$L/'QWp+03NQ!$J%$MQ!22\q>R!$L_'QX!s/'YO1SQZ!$KN'!s$2SQ[!$M0%Q[O2O3SQ\!&ER;!sz$!sJ$]!&W23!&av$Q^!$un&g!$un&!s?&_O4SQ`!$M_%!u}'!$M_2@Q!$MG/Qa!vD'!$Zf-QNQ3FQ2kO1SQbO2SQcO1!&Cg%!#9s$dO3SQe!$Mw,Qf!$Mw/Q\O2SQ!,MC&!$Mw&OVO2QQg!$Mw2Q\!$Mw@!uJ$O4O2SQhO!$Mw,!s^$Qh!$Mw4!&U=&QO!$[h+Q_O3O3SQiQ!&F&'1IQ1:QE!'WR$QjQQe!$N@VQVQQ!3mI$QQSQQT!{?/!|~$!3o}&QJQHXQQR!#5n0MO2SQ!t21QEQQLQ!~_$!~R:p!$gh%3!$N@;o!#5&3!~B%!#4gC!#9%&QQQQ<O4Q!#8V4Q!2D'$QQGQQ!'O;7M!&/2%Q!/6K/!u=6!#3;+!zI$n!$NK,QAO4Q!#7q'Q!,Ar+3DO2SQoQ!#7-&!$NK$O!x`&OV!$NK'N!$NK:QfO2SQpg038NSQq!$aJ$Q!&I^'`QQKO1SQr!s7'x!$G>,;!$Gr&;!$GG+!$HbdK!$Fr3Qs!$tL1!-s84;Q!sK$3O2SQt!sP-:!sG'jQ!sl1!$M#+!$HI2!s6-!-x@13!-|+13E!s62!-|+9SQu!s3/vQ2kQQtQQi!/$='!w7+!w/9nQQsO2Q!sm'SQwQ!sl%!/+Z5QvO2SQx!&L+6Qt!zA$!&L+$Qi!#:t&nQL@O1SQyO2SQzQQc!&Kr%Q!'2u'K!to$gO2SQ{O2SQ|!s?&Qz!&k?'!sS/!#3Q$QOO2!#74$2QQ|Q51QQOQ3hQQ_!&LG$!sy&!&LG1Q{!te'!&5;$!6Ts$Q}!#I/&}QQ{Q57!#<}$Q1g!&LD-MJQQyQ1tQ2k!#e~%Qy!&LD%;Q59QQp!/+R/QNQ!vg4!$zm'Qw!s=%!$zm'QxQ1!$z`+QvQ5;!sK-!/+R0QNQQvO!/+R+Qm!|^-!-zA,!|[~!|[&!/%3,!yR'~!|[G~!sT$2!|X:~!|X4!|HC@!|HB!-}N13M!$Rc>!u>$R0!$[g0Q!3'G+Q!3VS$>QR!0VP%!$[g0!%-Y,M!1wn%R1QQbO2O1SR2Q2<!/,_0R!ti,QQP!x+~!x+4M!ul53!x+F!sK$3O2SR4!x/9!sl1!wwHA!wwBG!s62N!x/E5Q2kQR4Q5FQ2<O1SR6!$\a6R4O2SR!&qS%!$Wx,!se$O2QR7!$Wx/R4!$\a43QR2Q5I!t4&8!$\a,4!xs$O!xs&9!xV-n!xV~!xV4N!v;5:!xVG!%39$2SR;!xV::!xV4!xFCB!xFBH!s62O!xVE<!xV$;Q2<!$]H6R;O2SR=!xN5<!xN&=!xN1;!$]H5!%11&R9!}}&QR8O3QR9Q5O!so%Q2<!$]U,M!49q%R>Q3GQQ!3ht,R8O2SR?O1SR@!$]K3R>!t,%2Q5SQM`!sb&R@!$]@3M`!sO$QR@O!$]@2M!5v%$t!sp'1KQN8!s3$SRAQ57!%O3$QQb!$]@0RA!sc&Qy!$]@ASO2SR!1,]$!s}&CQR@QRB!/-t+Qy!%0_%EQ1nQGIO1SRDO2SREQ!$]A7RF!$]A0RC!v+$B!so$SRG!$]A1!t?$O2SRH!sM&R!+vr$RI!$]A,!s3$!$]A+R!05w+R!0D;%RJ!se&1KQQ!#oj&SRK!&M:/RCQRG!$]1,RKQRJQ57!tl%Q!&M:5RB!s[$HQRF!$]1'!vA+RFO!///:3TO2SR!&MG%RM!vz&NQR8QRLQRFp!#zr$!#3G&!#IC'4!$/E1RO!/-x>37!$]17UO2SR!zs'Q!tJ&!6Mh+RR!$/]-37O!$/]5RN!w\&S!$]11RM!7-/$!zk+SRT!$&,@RS!sa-!sC-gO1SR!ty$V!s>/R@O1SRW!$-'dRNQRV!skdMQRM!#DM%RM!|3$QRU!$]1RkQ1!59y&1gO2O<SRXOB!y\$W!t''!3}T&E!s=%O3eSRY!$]14RT!$2;+!xB+!#3v$Q!#HC$RZO2SR!6HVJRR!sb&!wQ%\!vOdQQRQ!uJ'Q!vO+RXOBSR]!$]1%R!6Hd;3VO2SR^!zz&_O2SR`!zQ'_!$2L$Ra!z6&bO2Q1fQ!sG0!$2L,RcQ6GQR`QRb!sJ06HO2SRd!$2L'R`QR`!$2L%R!5DV$!s1%QR`!$2LERaQR!5CacR_!u4$!vT%!ul$e!$]1?RcQ6MQ!#9p$!vd'!}f%g!$2b/XO2SR!3>N/RhO!$]19!yM$!3>NT3!-ZG13!-ZG43!$GI&!s|1!sd$!-ZD13B!sd5D!sd8!$3%3!-ZV43!-ZV23!-ZV'Py!$093!4iq5!tN%!#9X&jO2Q1cQR!7=h0!$0F%!-Z{5!$SU$JQPU!$096!4iq73!4iq93!4iq73!-Zr%Rk!s3$!$0<4!sF'leQRl!vE&!-[:43J!vE3!s^'mO2QRk!vH4J!vH;!/,l%R!6D6%Rn!vH7!-[J:3!$M-%R!2&@%Ro!vU7!-[J73!-[J93!-[J73!-[J'3!-[J4!sC&SRpeQRp!$]^/mO2SRq!$3u1!sD+nO2SRr!vh'UQ6pQR!0`n&Q1T!s3,!$4:-!s;&!$4:0!-[t%P!-[t4P!3?~5P!-Nz%P}!$4/4!06e5!$&V'1O2SRs!$4<6!s<'!$]c642O2SR!&+g%R!6PE1Q!s?&SRueQRu!$4Q:43O2SRv!sQ&!-[5%Rw!vJ'!$4Q4!-\3%RxO2SRy!sT$!0=8&!$4T5!-\6%R!$4T%R!$4T&SR{!/-X~!/-X~!/-XY!#oC%R|!$]k&R}!$44C!$]k~!$]k~!$]k~!$]k@!v}+!$]kFR|!&LS;R~!$]c~!$]cL!#dr$S0!$]cKgO2SS!$qj%1KQS!$Iu$!$]c~!$]cL4@O2SS2!#3r$S3!#8}%!4<f&T!s3,p+03dQ1TQ!sS+4p+03fQS!sA$b!$]c+Op+03Pp+03Rp+03Sp+03Vp+03Yp+03\p+03]!$]c~3!4&F&!#Mk$!%-}%S5!wO&6!wO,6!uP+UO!$8}~!$8}~!$8}43!/ZM%RN!u`+RN!s9$!sC$O!%}d0!%ow$SS7Q8S!$]^$S8!$9=036!#f~&!-4O$!t$,RS!sx,!/-]3RN!#\#%!si%RO!%3m,RRQR8QRP!#U?%9!#U?56!#U?1S9!/-N>3:!#U?'R_!#U#$S!0kV+S:!#U#/:O!#U#6R!#J?$S;!#U#-RZ!#Tw,S<!#LX@S;!sY$\Q!#TLgR!sp$]!#Rc%!#RI24O4QS<!#RI+!ud+!#RI$_!#4U'=!#RFIS:!s_&RU!u3f_!s%$e!#R;,!$]^%S!7k9;3WO2SS!1w_$SS?O2SS@!x-'?!#R8$SA!wO&BO2Q1fQ!sG0!#R8,SCQ6GQS@QSB!sJ06HO2SSD!#R8'S@QS@!#R8%S!+&?$!s1%QS@!#R8ESAQSD!vIcS?!u4$@Q1EQS?!$]^ASCQRfQ!#Qz1YO2SS!3_%&!x{%E!#Qz:[O2SSF!#G^/!#FV&!#Qz?!94>&!#Q<&@!#Q<-N6!#Qp7C!sZ2C!sZ%PT!sR1!#Q^3!#Pv&!#N?,GQ!#N?1!&G7&QRj!#N<3!#Px&rQPV!s?'tp!#P`,!#Q9-!&D:%Pz!#Mb6!#Pc2Rm!#MX4J!sJ3np+03K!#MN4!#Ob%SGeQSG!ua&J!ua5K!ua3!44Q&QRn!ua4!#P9&!#Pw,!#P+$cQR!$bf$!#Pj1L!uy5!#={$!/Vh%S!5mG%S!5mG6!#P<3!to%!4C+&!v83N!sT2!t7%!6`t'3O!vB5!1L,%SIeQSIQ6l!#Of+!#P]&P\!v>'UQP]O2QP^!#P@0!#Oi'!#P@-!&G{%P}!#P@4|!#P@41T!#OI&SS!0&5%SJ!#PK3!#Ol36p!#OF&!#P>2!2dl2RwQRv!#P%2!#OV%SKeQSK!#P%;4O2SS!%0u%S!$_{%SM!#P%<!3pN%S!&MD%S!3t$&!#O~5!4@k%S!/XS%S!wS%!$]T~!$]T~!$]T%!#O8E!$]T~!$]T6!#L62!$]T~!$]T,S0!$]TEgO2SSPO!#Ao'!/]t$!$]T~!$]TAAO2SS!0t9%!#3u$e!#3G'c!zw&!&[_%1TQ!sP&SSRp+03gQSQ!sF$!$]T+!{z%p!#KS&!s:$]p+03^!$]T~3!3y7%!#KX$S!#uL$!w3&S!w3,!0b\'3XO!#KU~!#KU~!#KU5!/P9%!#v_0!#KU&!yp$eQS7Q!#K=3!4k3$>QS9!#K=&!sh&S;!s`,!%%u3RR!#K=,9QS9!$]T1R_QR_O3SST!s:-^!td$!/i'$SSUO3SSV!$]T$SW!$]T'STQSWQRe!s2$V!$]T+SUQR^Q97QR^!$]T6R^Q!$]%1R_QR^O!$]T-SXeQSX!$]T5S?QS>!sQ&SS!zr$[!/+r$S?!#LU%ZQR8QS>QRF!/+r4!sX&Q!/+r&SZ!v;&!$]T-\!/+r-Rh!$$z+O1SS[QR8!/+r/3\!$^J$!s@$O!/+r03?!th$!1g4%S\!s4$\!tv&]!tv$EQRF!/+c7S]!w~-?QS\!/+c3Ri!ti/!$,j$!/+W>SF!sV4!$]T-a!$K0<!$Jr1U!$L:,p!$+B%S^!s;2WO2SS_!s\-!3cG$SS`!sL/[O2SSa!$K7A!9/T$3!$]T2QS!sx&b!$Nd0]O2SSc!$L9=p!&bB$!$NP3p!%gX$O2SSd!t5-!/'f%Se!t3/YO2SSf!v94!0Qt$SSg!$M~/!$OP&3?!$]TE!&+_&SSh!$]TPR!s_+i!uL3@O2SSjO2SS!5C>,Q!$Z~%S!5C>-3ZO2SSm!wXB=!wX+SS!sC4?O2SSoO2SS!8z^,Q;!sU&q!$Q<6P!$Q<%SrO2SSs!$Q?IAO2SS!s]$u!$QB'!t?,!2=h%Sv!uT/XO2SS!5Ah3Q?!sR&x!sP,TO2SSy!sJ-!-t6%Sz!$]T'S{p+03_Q!$Z6$^!$]TX@Q!$\{=S|!$\{%S|O2O3SS}!$\{%Q]Q!$\J+LQ9gO1SS~!$\R%S~!sS$T0O4ST1!$\R%!t{'!w:&!+4?0OTO1ST2!tH+2ST3!uJ'!$\Z-SrQ3FQ2lO1ST4O2ST5O1QQdO3ST!,eg-T!+4/0S}O2ST!,eg2QaO2QT!,eg3S}!$\O@!uG$O!tK$!,eg/!s^$T9!$\O<Ss!$\O+T!21b$T:Q22QQjQT6!$\<VSzQS!,mF$QSwQSx!z#/\O2ST!sO+nQHXQSv!#4V0^O2ST!+-;0SiQSpQ!}G$S!5MR;3N!$\<>3@!#3j3!}&%!#3OC!#7i&SuQS`O4Q!#7>4Sd!sH&kQ!#6s-!}~,M]!}~%T!+-WK3BO2ST!+-W-SeO4Q!#6Y'!#6H&p!$9]%T?Q!#5n&!$\<$`!$av&a!$\<'_!$\<:T7O2ST@Q!$\7&S!$Wu'`QSoO1STA!$G|~!$G|0\!$Ea3TBO3O2ST!2&m&!9a7/!'pY7!$Gp&TBO3ST!5Ao&TE!s^-9!ty,TD!$H>3N!$GV6!s6-P!s62U!s62V!s62]!$H>8STF!s51GQ2lQTEQT:!$X>'!wS+!wK5!v09:QTDO2Q!t%/STHQ!t&%!$\i5TGO2ST!5CR7T!5CR-T!#:1&RDO2STJQT5!$\4%T:!{Q,SrQS~O2STKO2STL!s?&TJ!$\a'!sS/1I!#40$O2!#7C$2QTLQ51QSsQ3hQT0!$\a$!sy&!$\a1TK!#;h&KQ1t!sf&STM!#H<%TMQTKQ57!#<2$QS~!$\a-!u;$Q1tQ2!'1h&RD!$\a-T@!$\a/SrQ!v_4!$\a'TH!s=%!$\a'T!5CB/TGQ5;!sK-!$\a0SrQT!5CB-T!9rw,Sj!$R'~!$R'2]!zG/!yJ%N!{}-!}&NNO3STO!sk$!$Ri-!}#/O!}#4!|oCQ!|oBW!s62^!$R?BO3STP!$\z0T!+'7+T!+'7&T!,74$!$\z<N!5Q0%TQQT4O2O1STR!$\z3TQ!xE-t!xE~!xE4^!ul5S!xEYSO3ST!5G,&TU!xH:T!xH4!x8CR!x8BX!s62_!xHGVQ2lQTUQ!$]38TUO2ST!5H54!s]$O2QT!5H50T!5H57TRQ!$]'4P!$Px%T!5H%'`QT>!x_~!x_4_!v'5Y!x_YYO3STZ!sk$2ST[!x_:Z!x_4!xOCS!xOBY!s62`!x_G\!x_$[!$]D9T[O2ST]!x_5\!x_&]!x_1[!$]D=TX!~G&!#VX$TXQ5O!so%!$]D0P!04\%T^Q3GQT4Q!$]15T^!sr%!&;V&P!$cZ%T_!sZ,!$]<2T_!sZ$!$]<6PQ!#;S%!s{&1KQP!sT%ST`Q57!%eH$QT4!$]<0T`!sc&!$[8$!$]<=dO2ST!5Ia%!s}%bQR@QTaQ5_QR!%2;$!&;V$rO1STcO2ST!3q`9T!5IM1Tb!uS$a!#?D%!5IM2!t7$O2STg!sM&T!,HC$T!5IM-T!5IM0T!5IM+T!'CB%Ti!se&1!#>@$!$?w$T!5IM0TbQT!5IM-TjQTiQ57!tl%Q!$]45Ta!s[$gQT!5IM+!v9+T!5IM<3eO2ST!'MA%Tl!vr&mQR8QTkQTep!#zE$!#3P&!#J;'E!$-s1Tn!$]4?H!$]47fO2ST!4RL$STp!tJ&q!#;I+q!$/3/HO!$/35Tm!w\&r!$]41TlQS~!$]4/Ts!$%[@Tr!sa,!sC-S~O1ST!tq$u!$/VgTmQTu!skdlQT!#Dh&Tl!{s$QTt!$\|RlQS!3>c&S~O2O<STv!$\|'!$\b6Ts!$1?+!wp+!#3O$p!#HD%wO2STx!$1BITq!sb&!w#%y!v5dpQT!1'-&Tp!v5+TvOBSTz!$\b%Tx!$1P;gO2ST!4%T%T|O2ST}!z#'!+'$%T!9#0$SU0O2Q1fQ!sG0!$1P,U1Q6GQT}QU0!sJ06HO2SU2!$1P'T}QT}!$1P%T!&o$$!s1%QT}!$1PET~QU!zPe|!u4$!vT%|O2SU3!$\b?U1!$1S5iO2SU4!$1S-U4!$1S:kO2SU5!$1ST!1}b&!$0w&PO!$[i3!5FZ&!s|1!sd$S!sd2S!sd5U!sd8!$1o3!4qN43!4qN23!4qN'SN!$/43!4qN5!tN%!0Y?%U6O2Q1cQU6!t^0!$/A%!4q[5!$RA$JQR!$2<7!4qN73!4qN93!4qN73!4q1%U7!s3$!$/74!sF'8eQU8!vE&Z!vE5[!vE3!s^'9O2QU7!vH4[!vH;!'pN$SU!7|-%U:!vH7\!vH5!sd%!'\?$SU!8E5%U;!vU7]!vU8^!vU:^!vU8!&#?$!s0$!vR5!&#\%U<eQU<!$\O-4>O2!$2m1!sA+?O2SU=Q!$\L-U!0c:&Q1T!s3,!$32-!s;&!$32/S!2;;%S4!}?0Q6t!$Lh&!$32/S!#zr&R!$3#3!$%,&!$\L7BO2SU>!$346!s<'!$\L7CO2SU!3Dz$QU?!$3I1!s?&SU@eQU@!$3I;DO2SU!8$K%U!'_X%U!8mq&!$3I5!+1p%U!tJ$D!sT$!0ol&!$3L5!'\k%UE!t#&!0oL&SUF!$\L~!$\L~!$\LY!#o=%UG!$\L&UH!$3+C!$\L~!$\L~!$\L~!$\L@!v}+!$\LFUG!$\L;UI!$\L~!$\LK!#d]%UJ!$\LJS~O2SU!4+O%1KQU!$DB$!$\L~!$\LMQO2SU!$@=%UM!#8z$4!2Ve%1T!s3,p+045Q1TQ!sS+Np+047QUL!sK$!$\L+`p+03ap+03cp+03dp+03gp+03jp+03mp+03n!$\L~3!+B,&K!w4$!'Q/%!wL%O!wL,!$Fe+fO!$7r~!$7r~!$7r5G!#Qh$T!%Cd+T!5H,'!%q&%!$7r7G!#f5&!2x[$!sh,Tr!s`,!$\13Tm!$2r,GQTn!$\1,TqQR8QTo!#T<%J!#T<5G!#T<1UP!$\1?K!#T<'T|!#S|$U!5Qo+UQ!#S|/KO!#S|6q!#S|$UR!#S|-Tw!#St,US!#L#@UR!sY$y!#SYhqQTyQTz!$\1=US!#Qp+U!9@c,!uz$!#4:&T!#QmIUQ!v['tO!#N<iU3!#Qb,!$\1%UT!#Q_;!w%$!:3u%UVO2SUW!x-'V!#Q_$U!8V4$SUYO2Q1fQ!sG0!#Q_-ZQ6GQUWQUY!sJ0!#Q_$[!#Q_'UWQUW!#Q_%U!#i0$!s1%QUW!#Q_EUXQU[!vIcUV!u4$@Q1EQUV!$\1AUZ!#Q\5jO2SU!$S?%!x{&\!#Q\:lO2SU!5=i0!#F;&!#Q\?!&LO&!#Pv&Q!#Pv4!&Y8&!s|1!sd$T!sd2T!sd%Ry!sR1!#QJ3!#Pb&!#N',!8[C$!#N',X!#FL&U6!#N$3!#Pd&rQR{!s?'tp!#PL,!#M[,!$S@$JQSO!#MN6!#PO2U9!#MD4[!sJ3!w8$\!#M:4!#ON&^eQU^!ua&[!ua5\!ua3\!ua+:!ua4!#O}&!#Pc,!#Op$cQU!5u,6!#Op'!#PV3!#O[$SU_!v-%U_!v-7!#P$2!to%!+ZZ&!v83_!sT2!t7%!2-Q'3`!vB5!sC%SU`eQU`Q6l!#OU+!#PL&S2!v>'UQS3O2QS4!#P/0!#OX'!#P/-!&aT%SR!#P/4Q!#P/41T!#O8&SU!+AV%Ua!#P:3!#O[36p!#O5&!#P,2?!sP2UBQU!8Pj2!#OE'beQUb!#Op;EO2SU!4A`%Ud!xY&d!#Op<!+-u%Ue!sQ&e!yd'!#Om4!+XA%U!4B3%U!#Al$!$\;~!$\;~!$\;%!#O#E!$\;~!$\;6!#K}2!$\;~!$\;,UJ!$\;D!#G:$!8_-%1KQU!#VG$!$\;~!$\;ARO2SU!%C4%!#KQ$!$~@'44!#KV%!&L7%1TQ!sP&SUip+048QUh!sF$!$\;+e!{z$p!#KB&kp+03np+03o!$\;~3!8ei&!#KG$c!#KG-j!w3,j!#5q'iO!#KG~!#KG~!#KG5J!#KG%!#uf/!#KG&JO!#KG;!1o:&U!$2V&!sh'UR!s`,!$\;3Tq!#KG,JQUP!$\;1T|QT|O3SUk!s:-{!td${!$\;$UlO3SUm!$\;$Un!$\;'UkQUnQU3!s2$m!$\;+UlQT{Q97QT{!$\;6T{Q!$[h1T|QT{O!$\;-UoeQUo!$\;5UVQUU!sQ&SUpp+03l!$\;$UV!#L_%qQR8QUUQT!5F?5!sX&!$\;'Uq!$\;5m!$\;-U4!$#y+O1SUr!$\;3m!$\;$!s@$O!$\;1P!si$!,l<%Us!s4$s!tv&t!tv$\QT!5F08Ut!w~-PQUs!$\;3U5!ti/!$\;DU]!sV4!$\;,42!$K/<!$Jq1y!$L9,p!$'A%Uu!s;2!yC$!6or,T!$VL%Uw!sL/lO2SUx!$K6A!5@1%!$\;2S!5DV%Uy!$Nc0nO2SUz!$L8=p!&{s$!$NO3p!+k_$O2SU!:P1,S!0^@%U|!t3/jO2SU}!t,3T!'Zs%U~!$OO8P!$\;EV!$ZE&V0!$\;P!:V$'V1!uL3QO2SV2O2SV3!uO-!,s&$SV!v\0kO2SV5!wXBN!wX+SV6!sC3PO2SV7O2SV8!t;-!3sr%V9!$Q;6R!2F|$SV:O2SV;!$Q>IRO2SV<O2SV!-j/&!zd/f!t?&>!uT/iO2SV!&@u1nQS!2C7$SV@!sP,eO2SV!'bk,T!$\_%VB!$\;'VCp+040Q!$Yo$o!&:i[@QQY!$\<8O1O1SVD!$\@%V!%il$VE!$\@81rO1SVF!$\@%VF!sS%GO4SVH!$\@%!u$'!w?&!&9l,!$\8+SVIO2SVJ!uJ'!$\;-V:Q3FQ2mO1SVKO2SVL!$\;&VM!$\;,VN!$\;/VEO2SV!/`V&!$\;&T3O2QVO!$\;2VE!$\;@!uB$O4O2SVPO!$\;,!s^$VP!$\;<V!-x5,VGO3O3SVQQ!$\;$VM!$\;VVBQV!3x~$QV?QV@!z#/mO2SV!3|Z&V6QHXQV!&HA1oO2SV!&B50V1QV8Q!}G$!}::p!'3n$!#4j3!#3j+Q!#3j3!}&%!#3OC!#7i&V=QUwO4Q!#7>4U!8VR$QV3Q!#6s-!}~-!1w=%VT!#53-!u=6!}{,SO2SVU!$\;,U|O4Q!#6Y'!#6H&p!$8d%VVQ!#5n&O4p+04!xM'T!,]E'40!$\;:VNO2SVW!$\;'V:!#eI+V7O1SVX!$G4~!$G40m!$DX3VYO3O2SVZ!$G72!$G@J!%}`'jQ!sr$3SV[!t&$2SV\!si-8!sW,!sG$!$GK0_!$Fc6!s6-!,^W13f!s62g!s62n!$GK8SV!$U-1SV^Q2mQV\QVQ!$X-'!wi+!wa5!vFB9QV[O2Q!t41SV_Q!t5%!$\\5V^O2SV`!$\\6V!'i/$!$\\$VQ!#:R%TcO2SVaQVL!$\/%VQ!{r,V:QVFO2SVbO2SV!/RG&Va!$\\'!sS/1I!#4Q$O2!#7_$2QVcQ51QV;Q3hQVG!$\\$!sy&!$\\1Vb!#<1&KQ1t!sf&SVd!#H]%VdQVbQ57!#<S$QVF!$\\-!u;$Q1tQ!+-H$1E!$F;$!$\\'VW!$\\/V:Q!v_4!$\\'V_!s=%!$\\'V`Q1!$\\+V^Q5;!sK-!$\\0V:QV^!$\\,V!+;1,V2!$Q\~!$Q\2n!zT1O3SVe!$Q\6!}KW!5Qd$V!+:<4!}H/f!}H4!}8Cb!}8Bh!s62o!$QmDO3SVg!$\r0VT!#Qg'VT!#QB%V!-'d$!$\r<P!#Lk%VhQVKO2O1SVi!$\r3V!'1<,V<!x[~!x[4o!ul5j!x[k!8`,$V!,]Z$2SVl!x^:k!x^4!xNCc!xNBi!s6140!x^ImQ2mQVl!$]09VlO2SVnO!$WO2!s]$O2QVn!$WO/Vl!$]06Vi!$]06!+[t%Vo!xu-U!xu~!xu330!v'5p!xukp!sv%q!t#$2SVr!xu:q!xu4!xeCd!xeA3j!xu21!xuIs!xu$r!$]F9VrO2SVt!xu5s!xu&t!xu1r!$]F=Vo!~s&!#Wc$VoQ5O!so%!$]F0R!:PU%VuQ3GQVK!$]F6Vu!sr%!$]F&R!+Yz%Vv!sZ,!$]F2Vv!sZ$!$]F6Rv!#<=&!+S%%KQS5!s3$SVwQ57!%e'$QVK!$]F0Vw!sc&!$[J$!$]F<45O2SVx!#Z0$!s}%yQR@QVxQ5_QT!4@y$EQ1n!%+W$Vz!'ql:V{!$]C0Vy!uP$x!#@'%|!$]C1!t4$O2SV}!sM&Vz!#P6$~!$]C,!s3$!$]C+V!8D<&KQV!7pC$SW0!se&1KQT!+{C$O2SW1!$]C/VyQV|!$]C,W1QW0Q57!tl%Q!$]C5Vx!s[$}QV{!$]C'!v6+V{!$]C;46O2SW!'xG%W3!vo%W4QR8QW2QV{p!#{M$!#3c&!#KC'V!$0,1W5!$]C?Y!$]C647O2SW!2;B%W7!tJ&8!#;r'W8!$0E/YO!$0E5W4!w\%W9!$]C1W3QVF!$]C/W:!$&m@W9!sa,!sC-VFO1SW;O2SW<!$0hgW4QW!,Z`cW3QW3!#EO%W3!{p$QW;!$]CRmQV!3IE&VFO2O<SW=!$]C?W:!$2Q+!wp+V!vS$7!#I'$W>O2SW?!$2TIW8!sb&!w#%@!v5d!s%$!v5&7!v5+W=OBSWA!$]C%W?!$2b:48O2SW!4Nw%WCO2SWD!z#'!;G@$SW!:WM$SWFO2Q1fQ!sG0!$2b,WGQ6GQWDQWF!sJ06HO2SWH!$2b'WDQWD!$2b%W!2oo$!s1%QWD!$2bEWEQWH!vTdC!u4$!vT%!ul$I!$]C?WG!$2e44:O2SWJ!$2e-WJ!$2e94<O2SWK!$2eT!2%-&!$2#&a!$2e4!#6Q&!s|1!sd$d!sd2d!sd5f!sd8!$2w3!,0}43!,0}2!+k]&2QUe!$0<3!,0}5!tN%!,\a%W!,YQ%WL!t^0!$0I%!,125!$S8$JQUE!$0<6!,0}73!,0}93!,0}73!,0`%WM!s3$!$0?4!sF'NeQWN!vE&k!vE5l!vE3!s^'OO2QWM!vH4l!vH;!2Xq%W!2;Q%WP!vH7m!vH5!sd%!&;B$SW!$@D%WQ!vU7n!vU8o!vU:o!vU74!'xF$!#Ji$!vR3!sC&SWReQWR!$]C/OO!$]C;PO2SW!6YT'UQ6pQW!,\j'1T!s3,!$4:-!s;&!$4:/U!%fU%U!,4s4U!'G}5U!3|=%U!3|=3!$%c&!$]C8SO2SWT!$4<6!s<'!$]C7TO2SWU!sG%WU!$4Q1!s?&SWVeQW!8%t;4!sI$!8%t%W!8%t%W!8%t<4!'Pd%W!3KE%W!8%t<4!'w}%W!3KE%W!8%tv!$]=~!$]=i!#p:%W[!$]=&W\!$4-C!$]=~!$]=~!$]=~!$]=@!v}+!$]=FW[!$]=;W]!$]=~!$]=K!#e>%W^!$]=J!#E/$!$D?%1KQW!$CW$!$]=~!$]=MbO2SW!5_7%!$8g$!'o7&T!s3,p+04FQ1TQ!sP&p+04HQW`!sH$!$]7'41p+04!$9I$p+045p+048p+04;p+04>p+04?!$]7~4!44o&!#Lw$!4xe%!wF%!,`/+W!,`/'47O!$8n~!$8n~!$8n5X!#Q\$W!:;g'QW4!$8n'!%pe$!$8n7!6&K$>QW5!#fR%!sh'W9!s`,!$]73W4!$3n,XQW5!$]7,W8QR8QW6!#T0%[!#T05X!#T02b!$]7?\!#T0'WC!#Sp%c!u],c!#Sp/\O!#Sp68!#Sp%d!#Sp-W>!#Sh-e!#KsAd!sY$@!#SMh8QW@QWA!$]7=We!#Qd,!ud'V!uz'!#44%f!#QaJc!s_&W;!u3fC!s%$I!#QV,!$]7%Wf!#QS;9O2SW!4HC%W!w6$!4GV&W!4HC%W!4HC%W!4HC%!sG0!#QS-lQ6GQWiQWk!sJ0!#QS$!4HC+WiQW!4HC&W!4HC+!s=$!#QSFjQW!4HCcWh!u4$!#QS$h!$]7AWl!#QP5;O2SW!9{<$!x{'nO!#QP9=O2SWo!#G7/!#F/&!#QP?!%?<&!#Pj&b!#Pj4!5KZ&!s|1!sd$e!sd2e!sd%UD!sR1!#Q>3!#PV&!#Mw,iQ!#Mw1!5mO&QWL!#Mt3!#PX&rQUF!s?'tp!#P@,!#Pq-f!tp%Uf!#MB6!#PC2WO!#M84l!sJ3!ur$m!#PZ4!#OB&peQWp!ua&l!ua5m!ua3!:}/&QWP!ua4!#Oq&!#PW,!#Od$cQWQ!w`0!uy&n!uy5!x6%!#OO$SW!$Iz%W!'t&7!#Ot2!#>W$!4MD&!v82!s>'!#PJ1!6pE'41!#PJ4!sC%SWreQWrQ6l!#OI+!#P@&UL!v>'UQUMO2QU!%5L0!#OL+!#O{-!5sv%Ui!#O{4h!#O{41T!#O+&SW!'t&%W!'t&3!#OO46p!#O%&!#Oy2U!sP2WXQW!7&x1Q!#O9'teQWt!#Od;VO2SW!,iP$SW!2@1%Wv!#Od<!+IV%W!&cz%W!2@1&!#Od5!'vm%W!'qx%W!&cw&!$]7~!$]7~!sH$!#NyE!$]7~!$]76!#Kw2!$]7~!$]7,W^!$]7D!#G:$!29g+W!#rI$!$]7~!$]7AcO2SWz!#KN-G!#3G'!#3Y&!'o0&TQ!sP&p+04IQWz!sC$!$]4'46!{w$p!#K?&<p+04?p+04@!$]4~4!+%G%!#KD%u!#KD-!'u++W{!uM+:O!#KD~!#KD~!#KD5!3s?$Q!#uW0!#KD&[O!#KD;[!#KD&b!#KD&!sh&Wd!s`,!$]43W8!#KD,[QWb!$]41WCQWCO3SW|!s:-B!td$!0a{%W}O3SW~!$]4$X0!$]4'W|QX0QWI!s2$~!$]4+W}QWBQ97QWB!$]46WBQ!$\a1WCQWBO!$]4-X1eQX1!$]45WhQW!3sg&SX!y2$=!$]4$W!$5U$SX3QR8QWgQV{!$]44!sX&!$]4'X3!$]444>!$]4-WJ!$#g+O1SX4!$]424>!$]4$!s@$O!$]41a!si$n!#IA$X5Q1KQX!$%Z%X6!tv$nQV{!$]47X6!w~-aQX5!$]43WK!ti/!$]4DWo!sV4!,\F&g039`QVJg03:hQExQ12!3ga$X7Q3\QX7!$Sm&3!'g70!s%'Ey!$S\5X8O1SX9Q3bQX7QX!/d;$X:O2QI}O2SX;O2SX<Q1!2'e3L!t013!$U13@Q1!/eM'SX=!s,%>!tK1?O2SX!0=_'SXA!,Z;2X;QVIO2O2QXAQ3@Q1;QX@O2!sG01IQ1:QVJO!/_&$XBg03;HQVIQX;!/if,XBQX@O!/i7'X<!s5&!$Ru%JQ4NQ1CQ1:g03<[Q1CQX7Q3hQX:Q1aQ3!28c%5O3O3SXCg03=CQVJQX:!t2/CQX@!/i\14D!$P|<!$Oy0VV!$R-,p!$+=%XD!s;2:O2SX!,<w,U!,@9%XFO4SXG!sO,>O2SXH!$Q-A!0Xg%!sg$I!$b6/U!/7P$SXJ!$T^/4@O2SXK!$R3=p!&WC$!$TJ3!|2$!wi%!'r;,U!2Cb%X!2BZ-4<O2SX!2BZ;4!,A+'X!2BZ/!$UT+b!$b@<U!/x\%XPO4O4SXQ!$b9K45!tE+R!uO3c!uO%S!x<-!3w;$SX!'k2-4=O2SXU!w[B`!w[-V!sC3b!t8%W!t8-!$_z%XX!uH%Y!v201KQU=!#53%ZO2SX[O2SX\!ua>!t:,!$4~$X!'tm%X^!$b9/V!,:d$SX_!uW/;O2SX!vm2nQV!&F0%Xa!sP,7O2SXb!w,53!<<j&SXcO4SXd!uL%e!$X7$BQVJp+04A!,C:@!#5]7!s8'X!/rn,SX!/Ws4X!/Ws&X!'+E$Xhg03>K!'uA%!/h,-X!/Wo%!~e$SXi!/r_;XGQ!}B+XI!w-&X!|Z$jQ!|q&XKQXQO4SXkQ2`QXeO4SXl!uj%!#6s2!&@M'SO1SXmO1SX!8X0-Xo!vA5!/M21XhO2SX!13Y&!$bl&VJO2QXp!$bl2X!/W^A!uo$O4O2SX!/XX&BQ4!t3$1QX!/XU$!/rjQXcQX!0e[$QX`QXaO4SX!4+9+4?O2SX!4+9&XVQ4KQX_!#4W0AO2SX!10U0XRQXWQ!}H$!};:p!'7V$!z>&!<8%/!#3d+c!#3d3!}1'vO4SXw!#3VA!#7y%SXxQX]Q!#7^$yQ!#7Q4X!1Qt%XzQXS!y;&SX{!~<3S!/sG,X|!tA9!~62e!sS%!#80&~QF;QXMO4Q!#6r'!#6W&p!$6F%Y0QXPO4SY1!$bR+CQ!y~%BQ!25m9XCQX!0E+04DQ!{9'!zb7!$mE9@Q!#>w1Y2!}W&Y2!}W$Y3!2>h;X=!}X&OQ!/FR$Y4!}[0!|{%!s2&YQ!#5o1X^QX\!yp$!zD$!#49$Y5O4SY6!}P9@Q!}@0Y7!}@DY3O2SY!&JC2XoO2QY!&JC3Y3!}@A!uT$!}@$Y!&JC/!s^$Y9!}@KXrQ!|l/Xj!|l'XtQXv!#;x-X{Q!z32X~!}D$!ye&!yG1!v,%!yG<!1nW$X[!/H@$Y:QX[!$a\%Y!&?:,X!1m}$SY;O2SY<!sK9!#DD$X[!#]l$2O2QY<Q4OQX[Q!/Bc,!sq&!$b%1Y;!#;|%LUO2SY=!#MJ%Y=QY;Q57!#<>$Q1!/BX'!{G1!y0'!xi7!{G<!#:F7!#88-!#:p5!sD-3!/aU/SY!|=-SY!1Zb,!s9'!1Zh3SY!1ZX&Y!1ZX$YB!|a0!#;;-Y!1ZS0!sA0!1ZS,!$w5$Y>O1SYC!$w5%YC!t'%DO4SYE!#;tP2RO2SYF!#;t1Q2`QY5!#>Z&!#;n5@QXmO1SYG!uc+2SYH!}LEBO2SY!/Q32Y7O2QY!/Q33Y!1Y~A!ua$!}L%!/Q3/!s^$YJ!}L?!#9D-!|z8X|!|z0SYKO4SYL!}$+H!}$G@!$xc+YDO3O3SYMQ2R!|f'!='h2!#NC$!x;$!#NJ-?!s9'4OQX@!x^$D!|v&!sA&!1w~'QEvQEw!-/$%C!~#$NO!0;T/2!-%u'SYO!-+f21!2UH%!s[$2!-'b;1V!sH$O2QYO!#PM%2W!u%/F1!sG&SYP!2U=%!s6$!#O7&YP!t+$!2U=0!tC+!,kr,!2U8&CFO3SYQ!2U,+C;!0:d,YQQ2W!#P-2E!#6~DYF!#6~1SYR!{_$!xU@!#3sB!#3a1!s%:2U!#3+-!11B4Y!11B4Y!11B&YU!~M%V!#3R/!0tw-Y!11=<Y!11=&C;O4SYW!#34/!uv%!vQ0!#Ay,X!0;i&2WO2SYX!#3:'|QYK!#:++!#=R4!#3++SYYO2SYZ!|L7!#3/0VO2SY!11$2YHO2QY!11$3Y!11$A!u\$!#3/$!11$/!s^$Y!11$WXPQY0!#Go%NQXO!#69$!vF+YFQXM!#@e$]!#Cy+B!%$E1XxQXSQXFO4Q!#VQ9p!'WX$!#E$$Y^!#G_8d!#G_0SY_O2!#FW&Y`O4SYa!#GbB!10g%YbQX}!#J5$Yc!|:,!sN,W!sN&d!#J92!#G_,Q!#G_+Ye!t>9!#G_1f!sS%!%5k$QYe!#Jj1!#JO&p!$+O%Yg!#J8&Yh!z5'DQ!yk%CQ!20l9YQQ2W!0uq+!t~,YY!,U-%Q!#5}-M!#5S+!#57$MO!,kA&YZQ4nO3SYig03?7!sg+!#4='iQ2M!#4=2F!uB&!wQ5!w//YdQYX!vv'YeQYhO4SYj!uY?!#TR6@!#41,!#444!sG5!#4v3@!=0{GSY!=1p4Yl!#4S&l!#4S$mg03@A!#47&!zf%!#4<,k!#4W,2Q2IO1SYn!#?Q2!u56!u;23Q1!2Z<CO1SYoQ3bQYnQY!,[U$YpO2SYq!#Ah5!}m'!xg$SYrQY!1-f%YjO4SYs!wW%2^!z27SYt!#4z0mO2SYu!#4z2ZO2QYu!#4z3m!#4zAq!#4z'v!#4z/mO1QYvO3dg03@m!#4v8!uL+YiO2!uI0!uF%!{G,NQYn!s2$!$sh$Yw!|k9!t5,!v1'!sPBYtO2!#6kTXQYg!#6k%UQXu!#=H$!|A,FQX!0Gz$YxQ!<gn1YbQX]QXaO4!#4}5!#3\'3!%:S?eQ!#W?3!}X$SYy!#clC!#8s&Yf!#8s1!sH+X!#`S$!~W$!+YA7U>!#6O,!%JY>!#6O+!:k5%!s}$z!#9W1Y^QXE!#8m%O4SY!1GU$4E!x$&DQ!2%u9YiQ2Mf0O5!0E`>YxQYrQ!v6'!t&+f0!t%>AQYwQ2^g03B8QYYQ2]!}X$!&G7&2]O2O5O4O5p+03Lf4!$};wA!$zI3Y|O3!$|a3!$|j,Y|!sO%QY_fAf5f@f9f:f7f6O;OBi2o3sfEpB212oOB!s-'OB!s2'i2p4Heqm!s4$pi2q2m!1Qa$qi2r2S!#~%$ri2s2W!#|[$si2t2M!#~;$ti2u3dW!$+T$ui2v3DL!$L`$vi2w3S!s3&wi2x3dS!s3%xi2y9diet_hull!s9$yi2z3dH!#}o$zi2{3dH!s@%{i2|3dH!#~U$|i2}2C!;Tc$}i2~2MI!s2$~i302H!uF$3!u2%n!uT&!=;V$!0&m$!;T6$s!s+$!=;_$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~p!t6;qp!t6~!t6-!uF~!uF&o!s+$!uL~!uL'!02fAQ4=!02g8p!02d7e!03p%!,VL$!->O,K~g03C@SY}p!0-\$!02gV!1H]-!1\YTg00XWQ1EQIKO!0u00QGmO7SY~O!1IXEI!$AI%g001EQ1jO1SZ!0yV$IO!$4y,!1If'Mp!3kx$!sn$;O2O6OB!w</!0=H$!0J&%!w<+3B!0Ka<!0Q84eQHT!w2/3g03DTSZ1p!0^~$!2g}aGk!v7CSZ2Q1EQFuQIN!uy/SZ3!u|%Kp!1ej$!u|%!t`$!;ED$`!;D;3]O3Q7a!;D3%!u/'O3!u1NFr!u1+Fr!u1E4!t]$SQ1Ef0Q1VO3QFv!u;15f0QD!wt$?!x7+3!x7%!s4$o!0xgC!0xH2X!0q+&JrQ!0wB&!0u13!xu&!0u6K!xu2Jl!0zt,!ty+!s-5!1~Y9!1xT6!~A/D!~A3HiQ!~<%C!z0Y!2RENQY~!$@pDSZ6Q1EQGpQ!2PT'Z!=O>$!2PJ9Z7!2$R%p!6cT&9O!0qP+6!vI/dQ!2/63!}m-!28gH!wv2GaQ!}h%@QZ2Q!|H'Ap!6Uj$!tU%QZ4Q!zM%np!2pK0!zM/!#3h0!2v|/!2lI6!xD/?!xD3F\!xD&>QZ6Q!v@'?p+01!tQ$0!v@1!yu2!#>=~!#>=~!#>=~!#>=F!uF~!uF~!uF~!uFE!t8&!t+%n!s+$!=gj$!<jG$<!17#$n201!}P$1012112?!~\$012bi313ST!s3$31!sS'1!sS-!~-%!t#$!;sf$!u9&i323LO!s?$32i331K!sj$3i344SRCR!s4$4i354DST!s4%5i363SL!s3%6i372DS!s2$7i384SSEP!s4$8i392SH!s2$9i3:2S8!s2$:i3;2S!ty%;!u4$wi3<3D!sw&<i3=4D!sk'=i3>2D!sk%>i3?2D!sk%?i3@2D!sk%@!sk$vi3A3SP!sQ%Ai3B4SP16!s4$Bi3C4LOS!sy%C!sU$r!s+$~i3D4sle!w+$3Di3E4d!s4'Ei3F3slc!s3$Fi3G3sr!s3%Gi3H3d!s@&Hi3I3dst!s3$Ii3J2lo!s2$Ji3K2t!tP%Ki3L2t5!s2$Li3M2t4!s2$Mi3N2t3!s2$Ni3O3s11!s3$Oi3P3s1!uW%Pi3Q2s9!s2$Qi3R2s!u{%Ri3S2s7!s2$Si3T2s!t<%Ti3U2s!t<%Ui3V2s!t<%Vi3W2s!t<%Wi3X2s2!s2$Xi3Y2a!sn%Yi3Z2a!sn%Zi3[2a!sn%[i3\2a!sn%\i3]2s!tw%]i3^2s!tv%^i3_2t!sz%_i3`2t!sJ%`i3a2t!sJ%ai3b2tp!s2$bi3c2g!s2%ci3d2s!s2%di3e2ra!s2$ei3f2f!w1%fi3g1F!s1$gpB012Bi3h1Q!s7$ho").
Qed.

  (** the epilogue (+0x168): the five saved registers and ra back, sp up 160, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x178))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP FR SP0 SPH K.
    do 8 zstep.
    exact K.
  Qed.

  (** inflateInit_ failed (+0x7c, a0 = its code, nonzero): straight to the epilogue *)
  Lemma u2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP rcv : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP rcv FR SP0 SPH RCR RC0 K.
    (* bnez a0 (taken) *)
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota delta [negb].
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH K).
  Qed.

  (** inflateInit_ succeeded (+0x7c, a0 = 0), dest non-NULL: next_out = dest, avail_out = 0, the cap s2 = 2^32 - 1, then
      the output refill (+0xbc) *)
  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc dst len lf : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 24) [C8 no] -> rw_cells psegs m (SP + 32) [C4 ao] ->
    0 < dst < 2^63 -> 0 <= lf < 2^64 ->
    (forall (m' : mem) (a0' a1' : word), mem_inv psegs m' -> munch [(SP + 24, SP + 36)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 24) [C8 (Z_to_bv 64 dst)] -> rw_cells psegs m' (SP + 32) [C4 (Z_to_bv 64 0)] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0' a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 4294967295) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0xcc))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 dst) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 no ao SP dlc slc dst len lf
           MI CNO CAO DSTR LFR K.
    pose proof (munch_refl [(SP + 24, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez a0 (not taken) *)
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* or a0,s2,s4 ; bnez a0 (taken: dest <> 0) *)
    do 2 zstep. rewrite (u2_or_nz dst lf DSTR LFR). cbv beta iota delta [negb].
    (* sd s2,24(sp) ; sw zero,32(sp) ; li a1,-1 ; srli s2,a1,32 ; beqz zero (taken) *)
    do 5 zstep.
    exact (K _ _ _ MI MU WM CNO CAO).
  Qed.
End Pro14.

Section Exit14.
  Context {rc : runConstT}.

  (** the loop's exit (+0x108, a0 = err): len += avail_in, *sourceLen -= len, *destLen -= left + avail_out, then
      inflateEnd(&stream) with s0 = err (returning to +0x13c). [s3'] is the register holding len + avail_in *)
  Lemma u2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP dlc slc len lf err ai ao slen dl0 : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m (SP + 32) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> rw_cells psegs m dlc [C8 (Z_to_bv 64 dl0)] ->
    0 <= ai < 2^32 -> 0 <= ao < 2^32 -> 0 <= len < 2^64 -> 0 <= lf < 2^64 -> 0 <= slen < 2^64 -> 0 <= dl0 < 2^64 ->
    -2^31 <= err < 2^31 -> 0 <= SP -> SP + 160 <= 2^47 -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' a3' s3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 (dl0 - (lf + ao)))] ->
       s3' = Z_to_bv 64 (len + ai) ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x14c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 err) (Z_to_bv 64 slc) (Z_to_bv 64 SP) a1' a2' a3' a4 a5 a6 a7
                            s2 s3' (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x118))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SP dlc slc len lf err ai ao slen dl0 MI CAI CAO SLC DLC AIR AOR LENR LFR SLR DLR ERR SP0 SPH DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lwu a1,8(sp) ; ld a2,0(s1) ; lwu a3,32(sp) ; add s3,s3,a1 ; sub a1,a2,s3 ; sd a1,0(s1) ; ld a1,0(s0) ;
       add a3,s4,a3 ; sub a1,a1,a3 ; sd a1,0(s0) ; mv s0,a0 ; mv a0,sp ; jal inflateEnd *)
    do 13 zstep.
    rewrite ?(zx32_lit ai AIR), ?(zx32_lit ao AOR) in *.
    refine (K _ _ _ _ _ MI MU WM _ _ _).
    - first [ lazymatch type of SLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegs _ slc [C8 w]) SLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of SLC with ?T => idtac "S4-PROBE u2_exit slc cell:" T end; fail 1 ].
    - first [ lazymatch type of DLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegs _ dlc [C8 w]) DLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of DLC with ?T => idtac "S4-PROBE u2_exit dlc cell:" T end; fail 1 ].
    - first [ reflexivity
            | apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
              change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
            | lazymatch goal with |- ?G => idtac "S4-PROBE u2_exit s3:" G end; fail 1 ].
  Qed.

  (** the rc, after inflateEnd (+0x13c, s0 = err, s3 = len): Z_STREAM_END gives Z_OK, Z_NEED_DICT gives Z_DATA_ERROR,
      Z_BUF_ERROR with len = 0 gives Z_DATA_ERROR, any other err is returned; then the epilogue *)
  Lemma u2_rc : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP err ln : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= ln < 2^64 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err) s1' a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 ln) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x14c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP err ln FR SP0 SPH ERR LNR K.
    (* li a1,1 ; beq s0,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 1) by lia.
    destruct (Z.eqb_spec err 1) as [E1|N1]; cbv beta iota.
    - (* Z_STREAM_END: li a0,0 ; the epilogue *)
      zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - (* mv a0,s0 ; li a1,2 ; beq s0,a1 *)
      do 3 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
      destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota.
      + (* Z_NEED_DICT: li a0,-3 ; j epilogue *)
        do 2 zstep. subst err.
        eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
      + (* xor a1,a0,-5 ; or a1,a1,s3 ; bnez a1 *)
        do 3 zstep.
        replace (if err =? Z_STREAM_END then Z_OK else if err =? Z_NEED_DICT then Z_DATA_ERROR
                 else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR else err)
          with (if (err =? -5) && (ln =? 0) then -3 else err) in K
          by (unfold Z_STREAM_END, Z_NEED_DICT, Z_BUF_ERROR, Z_DATA_ERROR, Z_OK;
              replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1);
              replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact N2); reflexivity).
        destruct (Z.eqb_spec err (-5)) as [E5|N5]; [destruct (Z.eqb_spec ln 0) as [L0|LN]|];
          cbv beta iota delta [negb andb] in K.
        * (* Z_BUF_ERROR, len = 0: not taken ; li a0,-3 ; j epilogue *)
          subst err. subst ln.
          lazymatch goal with |- context [bv_eqb ?x (Z_to_bv 64 0)] =>
            let b := eval vm_compute in (bv_eqb x (Z_to_bv 64 0)) in change (bv_eqb x (Z_to_bv 64 0)) with b end.
          cbv beta iota delta [negb]. do 2 zstep.
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* Z_BUF_ERROR, len <> 0: taken, err returned *)
          subst err.
          lazymatch goal with |- context [Z.lor ?x ln] => let v := eval vm_compute in x in change x with v end.
          rewrite Z.lor_0_l, (bv_eqb_lit0' ln) by lia.
          replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact LN).
          cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* any other err: taken, err returned *)
          rewrite (u2_xor_or_nz err ln ERR N5 LNR). cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
  Qed.
End Exit14.

Section Wrap14.
  Context {rc : runConstT}.

  (* zlib 1.4 (      ,           ): the two wrappers over uncompress2_z (NEW lemmas; the 1.3.1 image had uncompress2's
     body at uncompress2 and a 16-byte uncompress wrapper over it).
     uncompress2 (AddrU.f_uncompress2, a 48-byte frame: 8 junk bytes, the copy of *sourceLen at sp + 8, the copy of
     *destLen at sp + 16, s1, s0, ra): UBSan's checks of destLen and sourceLen (NULL, misaligned), both copies in,
     jal uncompress2_z with a1 = sp + 16 and a3 = sp + 8 (return +0x4c); then both copies out and the epilogue.
     uncompress (AddrU.f_uncompress, a 32-byte frame: sourceLen BY VALUE at sp + 0, the copy of *destLen at sp + 8,
     s0, ra): the checks of destLen, the copy in, jal uncompress2_z with a1 = sp + 8 and a3 = sp (return +0x34); then
     the copy of destLen out and the epilogue. *)
  Lemma u2w_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -48) ->
       rw_cells psegs m1 (bv_unsigned sp + -48)
         [CB 8 j0; C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x4c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                            (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 (Z_to_bv 64 (bv_unsigned sp + -32)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -40)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slc) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc slc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP SLC S0 S8 SH SSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 48%nat ST.
    (* addi sp,sp,-48 ; sd ra,40(sp) ; sd s0,32(sp) ; sd s1,24(sp) ; beqz a1 (destLen = NULL traps) *)
    do 5 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a1 ; andi a1,a1,7 ; bnez a1 (a misaligned destLen traps) *)
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* mv s0,a3 ; ld a1,0(s1) ; sd a1,16(sp) ; beqz a3 (sourceLen = NULL traps) *)
    do 4 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* andi a1,s0,7 ; bnez a1 (a misaligned sourceLen traps) *)
    do 2 zstep. rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; addi a1,sp,16 ; addi a3,sp,8 ; jal uncompress2_z *)
    do 5 zstep.
    exact (K _ _ MI ST FR DLC SLC MU WM).
  Qed.

  Lemma u2w_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 oldd olds : word) (SP dlc slc dl' sl' : Z) (j0 : list byte),
    mem_inv psegs m ->
    rw_cells psegs m SP [CB 8 j0; C8 (Z_to_bv 64 sl'); C8 (Z_to_bv 64 dl'); C8 s1; C8 s0; C8 ra] ->
    rw_cells psegs m dlc [C8 oldd] -> rw_cells psegs m slc [C8 olds] ->
    0 <= SP -> SP + 48 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> 0 < slc -> slc + 8 <= 2^47 ->
    (SP + 48 <= dlc \/ dlc + 8 <= SP) -> (SP + 48 <= slc \/ slc + 8 <= SP) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] -> rw_cells psegs m' slc [C8 (Z_to_bv 64 sl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 48)) gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x4c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 oldd olds SP dlc slc dl' sl' j0 MI FR DLC SLC SP0 SPH D0 DH S0 SH DSEP SSEP DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,8(sp) ; ld a2,16(sp) ; sd a1,0(s0) ; sd a2,0(s1) ; ld ra,40(sp) ; ld s0,32(sp) ; ld s1,24(sp) ;
       addi sp,sp,48 ; ret *)
    do 9 zstep.
    exact (K _ _ _ MI MU WM DLC SLC).
  Qed.

  Lemma uw_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegs m1 (bv_unsigned sp + -32) [C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -32)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slen) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat ST.
    (* addi sp,sp,-32 ; sd ra,24(sp) ; sd s0,16(sp) ; beqz a1 (destLen = NULL traps) *)
    do 4 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s0,a1 ; andi a1,a1,7 ; bnez a1 (a misaligned destLen traps) *)
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld a1,0(s0) ; sd a1,8(sp) ; sd a3,0(sp) ; addi a1,sp,8 ; mv a3,sp ; jal uncompress2_z *)
    do 6 zstep.
    exact (K _ MI ST FR DLC MU WM).
  Qed.

  Lemma uw_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old sl' : word) (SP dlc dl' : Z),
    mem_inv psegs m ->
    rw_cells psegs m SP [C8 sl'; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegs m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress + 0x34))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old sl' SP dlc dl' MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a1,8(sp) ; sd a1,0(s0) ; ld ra,24(sp) ; ld s0,16(sp) ; addi sp,sp,32 ; ret *)
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.
End Wrap14.

(* ---- zlib 1.4 (      ): from here to the end the 1.3.1 section, kept as commented-out text (its code is gone) ----
Section Pro.
  Context {rc : runConstT}.

  (** the prologue, from uncompress2's entry to inflateInit_'s: the frame, the traps (both pointers nonzero and aligned),
      len and left read, *destLen = 0 (or the buffer when it was 0), the stream's input fields and its three hook words *)
  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32768 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m1 : mem) (j0 j1 j2 : list byte) (s2v s3v : Z),
       ((dlen = 0 /\ s2v = bv_unsigned sp + -169 /\ s3v = 1) \/ (dlen <> 0 /\ s2v = dst /\ s3v = dlen)) ->
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -176) ->
       rw_cells psegs m1 (bv_unsigned sp + -176)
         [CB 8 j0; C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 0)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) (Z_to_bv 64 (bv_unsigned sp + -176)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -168)) (Z_to_bv 64 AddrU.d_lit_zlib_version)
                            (Z_to_bv 64 112) (Z_to_bv 64 slc) a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 slen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrU.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DLR SLC S0 S8 SH SSEP DS K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 176%nat ST.
    (* addi sp,sp,-176 ; sd ra / s0 .. s5 *)
    do 8 zstep.
    (* beqz a3 (sourceLen = NULL traps) *)
    zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a3 ; mv s2,a0 ; andi a0,a3,7 ; bnez a0 (misaligned sourceLen traps) *)
    zstep. zstep. zstep. zstep.
    rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* mv s0,a1 ; beqz a1 (destLen = NULL traps) *)
    zstep. zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* andi a0,s0,7 ; bnez a0 (misaligned destLen traps) *)
    zstep. zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld s3,0(s0) ; ld s4,0(s1) ; beqz s3 *)
    zstep. zstep. zstep.
    rewrite (bv_eqb_lit0' dlen) by lia.
    destruct (Z.eqb_spec dlen 0) as [E0|NE0].
    - (* *destLen = 0: left = 1, dest = the byte at sp + 7. li s3,1 ; addi s2,sp,7 *)
      cbv beta iota. zstep. zstep.
      (* sd a2,8(sp) ; sw zero,16(sp) ; sd zero,72/80/88(sp) ; auipc ; addi a0,sp,8 ; addi a1 ; li a2,112 ; jal inflateInit_ *)
      do 10 zstep.
      subst dlen.
      exact (K _ _ _ _ (bv_unsigned sp + -169) 1 (or_introl (conj eq_refl (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
    - (* sd zero,0(s0) ; j *)
      cbv beta iota. zstep. zstep.
      do 10 zstep.
      exact (K _ _ _ _ dst dlen (or_intror (conj NE0 (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
  Qed.

  (** the epilogue (+0x8c): the six saved registers and ra back, sp up 176, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP : Z),
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x8c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K.
    do 9 zstep.
    exact K.
  Qed.

  (** inflateInit_ failed (+0x88, a0 = its code, nonzero): straight to the epilogue *)
  Lemma u2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP rcv : Z),
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP rcv FR SP0 SPH RCR RC0 K.
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota.
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K).
  Qed.

  (** inflateInit_ succeeded (+0x88, a0 = 0): next_out = dest, avail_out = 0, the cap s5 = 2^32 - 1, then the output refill
      (+0xe0) *)
  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc s2v s3v len : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 32) [C8 no] -> rw_cells psegs m (SP + 40) [C4 ao] ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(SP + 32, SP + 44)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 32) [C8 (Z_to_bv 64 s2v)] -> rw_cells psegs m' (SP + 40) [C4 (Z_to_bv 64 0)] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) (Z_to_bv 64 4294967295) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0xe0))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x88))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 no ao SP dlc slc s2v s3v len
           MI CNO CAO K.
    pose proof (munch_refl [(SP + 32, SP + 44)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (taken) *)
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota.
    (* sd s2,32(sp) ; sw zero,40(sp) ; li a1,-1 ; srli s5,a1,32 ; beqz a0 (taken) *)
    do 5 zstep.
    exact (K _ _ MI MU WM CNO CAO).
  Qed.

  (** the loop's exit (+0x12c, a0 = err): *sourceLen -= len + avail_in, then by dest: into the caller's buffer, *destLen =
      total_out and inflateEnd (returning to +0x15c); into the byte at sp + 7, left = 1 when total_out <> 0 and err =
      Z_BUF_ERROR, and inflateEnd (returning to +0x18c). s1 = err across inflateEnd *)
  Lemma u2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP dlc slc s2v s3v len err ai slen tot : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 16) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] ->
    rw_cells psegs m (SP + 48) [C8 (Z_to_bv 64 tot)] -> rw_cells psegs m dlc [C8 (Z_to_bv 64 0)] ->
    0 <= ai < 2^32 -> 0 <= len < 2^64 -> 0 <= slen < 2^64 -> 0 <= tot < 2^64 -> -2^31 <= err < 2^31 ->
    0 <= s2v < 2^64 -> 0 <= SP -> SP + 176 <= 2^47 -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (s2v <> SP + 7 -> forall (m' : mem) (a1' a2' a3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] -> rw_cells psegs m' dlc [C8 (Z_to_bv 64 tot)] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x15c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    (s2v = SP + 7 -> forall (m' : mem) (a1' a2' a3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' -> rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x18c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 (if negb (tot =? 0) && (err =? Z_BUF_ERROR) then 1 else s3v))
                            (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrU.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x12c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP dlc slc s2v s3v len err ai slen tot
           MI CAI SLC TOT DLC AIR LENR SLR TOTR ERR S2R SP0 SPH DS K1 K2.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lwu a2,16(sp) ; ld a3,0(s1) ; ld a1,48(sp) ; add a2,s4,a2 ; sub a3,a3,a2 ; addi a2,sp,7 ; sd a3,0(s1) ; beq s2,a2 *)
    do 8 zstep.
    rewrite (zx32_lit ai AIR) in SLC.
    rewrite (Z_to_bv_eqm (slen - (len + ai) mod 18446744073709551616) (slen - (len + ai))) in SLC
      by (change 18446744073709551616 with (2^64); apply Zminus_mod_idemp_r).
    rewrite (bv_eqb_lits_u s2v (SP + 7)) by lia.
    destruct (Z.eqb_spec s2v (SP + 7)) as [EB|NB].
    - (* the buffer: snez a1,a1 ; addi a2,a0,5 ; seqz a2,a2 ; and a1,a2,a1 ; beqz a1 *)
      cbv beta iota. do 5 zstep.
      rewrite (u2_bufcond err tot) by lia.
      destruct (negb (tot =? 0) && (err =? Z_BUF_ERROR)) eqn:C; cbv beta iota delta [negb].
      + (* li s3,1 ; mv s1,a0 ; addi a0,sp,8 ; jal inflateEnd *)
        do 4 zstep. apply (K2 EB _ _ _ _ MI MU WM DLC SLC).
      + (* mv s1,a0 ; addi a0,sp,8 ; jal inflateEnd *)
        do 3 zstep. apply (K2 EB _ _ _ _ MI MU WM DLC SLC).
    - (* the caller's buffer: mv s1,a0 ; sd a1,0(s0) ; addi a0,sp,8 ; jal inflateEnd *)
      cbv beta iota. do 4 zstep.
      apply (K1 NB _ _ _ _ MI MU WM SLC DLC).
  Qed.

  (** the rc, from +0x194 (s1 = err, s3 = left, err <> Z_NEED_DICT, the case +0x15c / +0x18c settle): Z_STREAM_END gives
      Z_OK, Z_BUF_ERROR with left + avail_out <> 0 (mod 2^64) gives Z_DATA_ERROR, any other err is returned; then the
      epilogue *)
  Lemma u2_rc0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> err <> Z_NEED_DICT -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x194))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR E2 LR AOR K.
    (* mv a0,s1 ; li a1,1 ; beq s1,a1 *)
    do 3 zstep. rewrite (bv_eqb_lits_s err 1) by lia.
    destruct (Z.eqb_spec err 1) as [E1|N1]; cbv beta iota.
    - (* Z_STREAM_END: li a0,0 ; j epilogue *)
      do 2 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - (* li a1,-5 ; bne a0,a1 *)
      do 2 zstep. rewrite (bv_eqb_lits_s err (-5)) by lia.
      replace (if err =? Z_STREAM_END then Z_OK else if err =? Z_NEED_DICT then Z_DATA_ERROR
               else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR else err)
        with (if (err =? -5) && negb (wrap64 (lft + ao) =? 0) then -3 else err) in K
        by (unfold Z_STREAM_END, Z_NEED_DICT, Z_BUF_ERROR, Z_DATA_ERROR, Z_OK;
            replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1);
            replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2); reflexivity).
      destruct (Z.eqb_spec err (-5)) as [E5|N5]; cbv beta iota delta [negb andb] in K |- *.
      + (* Z_BUF_ERROR: lwu a1,40(sp) ; neg a1,a1 ; beq s3,a1 *)
        do 3 zstep. rewrite (zx32_lit ao) by lia. rewrite (u2_negcond lft ao LR AOR).
        destruct (wrap64 (lft + ao) =? 0); cbv beta iota.
        * (* left + avail_out = 0: err returned *)
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        * (* li a0,-3 ; j epilogue *)
          do 2 zstep. eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
      + (* any other err, returned *)
        eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
  Qed.

  (** after inflateEnd into the caller's buffer (+0x15c): Z_NEED_DICT gives Z_DATA_ERROR, else the rc at +0x194 *)
  Lemma u2_tail1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x15c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR LR AOR K.
    (* li a1,2 ; bne s1,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
    destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota delta [negb].
    - (* Z_NEED_DICT: j ; li a0,-3 ; j epilogue *)
      do 3 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - exact (u2_rc0 Q m F fc ra' gp tp t0 t1 t2 s0' a0 (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7
                    s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR N2 LR AOR K).
  Qed.

  (** after inflateEnd into the byte at sp + 7 (+0x18c): the same *)
  Lemma u2_tail2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP err lft ao : Z),
    rw_cells psegs m (SP + 40) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
    (forall a1' : word,
       evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && negb (wrap64 (lft + ao) =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' (Z_to_bv 64 err) a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 lft) s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x18c))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR LR AOR K.
    (* li a1,2 ; beq s1,a1 *)
    do 2 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
    destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota.
    - (* Z_NEED_DICT: li a0,-3 ; j epilogue *)
      do 2 zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    - exact (u2_rc0 Q m F fc ra' gp tp t0 t1 t2 s0' a0 (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 s2' s4' s5' s6 s7
                    s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP err lft ao CAO FR SP0 SPH ERR N2 LR AOR K).
  Qed.
End Pro.
---- end of the commented-out 1.3.1 section ---- *)
