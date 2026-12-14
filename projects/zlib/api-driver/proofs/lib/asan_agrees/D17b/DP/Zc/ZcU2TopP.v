(* mmap-port            (ZC_P): the PLAIN twin of my ZcU2TopU.v (md5         ), made by                      AddrU ->
   AddrP, uncompress2's offsets - 0x18 from + 0x60 on; the prologue lemma re-cut by hand (no pointer traps).
   The header below is the U one, adapted. *)
(** * DP/Zc/ZcU2TopP: uncompress2 on the plain image, the straight-line walks around its inflate loop (mmap-port, ZC_P).

    uncompress2(dest, destLen, source, sourceLen) on the plain image (f_uncompress2,                                      ):
    a 176-byte frame (8 bytes at sp, the last of them the one-byte buffer used when *destLen = 0; the z_stream at sp + 8; s5
    .. s0 and ra above it), no pointer traps, len = *sourceLen, left = *destLen (or 1 into the buffer), *destLen = 0,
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZcU2TopP () := KReplay.lz_vm "##PMI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v88not!vQ82eq00!uR@3!sD@!tY==mod_pos_boundK!tK19Datatypes4list01I4!sm&9micromega:ZM!s1';!t&%Proof!xj4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_s!yU6!zz,1!va=bool!{B/!sF81!tZA=!tZ0C!yQ<4find!{q<6modulo!sF<4lxor!}n9iff!s]<;lxor_nonneg!v?83a!y;H!xE$3!|D@2!{~F8!sJF5!zEE!t9G3!xD<6option02!vT<7!vT$eq!sG=div_mo!x==3ad!sC>mul!sC=div!#6/@neg!#6/$!sM+5!ux$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!|2<:comparison!#;~=7!sL%!#<'<>pow_pos!zJ&!#9_74True!t3>:pow!{29!#8-2!y77!#8z:3!{cD5Psatz06!sOK4!{$>3Pol!|~F!sp&2!u^<3nat!sEC1!u|N!vPO1!~f@3!}SF7!#3wH!#:0E3!sIE!#3WE6!sIE7!#@r=N02!{785Fals!{8?4log!#45<<log2_lt_pow2!#9O59SatDivModCZ_!~x$!|&$!#8=>!|q%1C99OSSVerify6!xC$s4zlib:api_driver3lib;asan_agrees3Lib9LiaTuning9zify_don!~P=;le_lt_trans!#5a=ax!sC<9!uv%xor!~q=max_lub_lt!sJ<6eq_dec!wh26Specif7sum!#>D$!#<K78eq_ind_!tP=3lor!vmZ7ZBridge:zb_lor_eq!#5R=l!#=^'!sJ<8!vN%!vM>3eqbC45stdpp9bitvector;definitions;bv_unsigned!sPA7Z_to_bv!#AtA!#<T=eqb_neq!v\Z6MState<!t|'_litC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqb".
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
   zlib 1.4 (      ,           ): RE-CUT for uncompress2_z (plain compress_block+0x3cc; uncompress2 and uncompress are wrappers).
   A 160-byte frame: the z_stream at sp (next_in 0, avail_in 8, next_out 24, avail_out 32, zalloc / zfree / opaque
   64 / 72 / 80, reserved 104), s4 .. s0 and ra at sp + 112 .. + 152. The code: the four argument checks (sourceLen's
   cell, destLen's cell, source when len > 0, dest when left > 0), s0 = destLen's cell, s1 = sourceLen's cell, s2 =
   dest then the cap, s3 = len, s4 = left; inflateInit_ (back at +0x7c); next_out = dest (or &stream.reserved when
   dest = NULL and left = 0), avail_out = 0; the loop (+0xa0 .. +0x108); the exit (+0x108): len += avail_in, *sourceLen
   -= len, *destLen -= left + avail_out, inflateEnd (back at +0x13c); the rc (Z_STREAM_END -> Z_OK, Z_NEED_DICT ->
   Z_DATA_ERROR, Z_BUF_ERROR with len = 0 -> Z_DATA_ERROR, else err); the epilogue (+0x168).
   1.4 has no one-byte buffer and does not write *destLen before inflateInit_. The 1.3.1 section follows as
   commented-out text.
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
  ltac2:(KReplay.run1z (kr_t_ZcU2TopP ()) [] "#$u6p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%,!sD$!sH%9O1S1:O2S1;O1S1<f1O2g004LS1=f1Q1;O2!s7%hS1>g005AS1?Q10f2g005[S1@!sx$5!s{&S1AO1S1BO3S1CO1Q11Q!u#$69S1Df2O2S1EQ1=f2Q13Q!tm$!sb$!s%2!sq&F!tu,GO1S1HO2S1IO2S1JO2S1Kg006WS1Lf4!sn:!s%~!s%dG!uS'!s$~!s$6S1Mg007>S1Ng007^S1OO1g008JS1PQ!s3'jS1QQ10!s3$9HS1R!s3+fS1Sg00:JS1T!s;';5S1Ug00;TS1VQ1Vg00<4S1Wg00<TS1X!{&%=?S1YQ10Q1DO2S1Zg00=bS1[Q!s<&MO2S1\O4g00>IS1]O7g00>iQ!t6&Q1WO2S1^g00?Kf!z>%@=S1_g00@WS1`g00A7S1aO2Q1?Q!s6%Wf0f2O2Q1aO3dg00BC!tO%f1O3O4S1bi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1=Q1D!tz&cf0i237__arith!sG$3O3!{Y%Q1Dg00BbS1df4!sV&eO!sf%e!s6$!|d$CBS1fQ1df5!s:$!{,$8!|_'8!s%~!s%o9!z4E!s$yS1gO2!x?$!s%%!w?&Q1ff1f0!w%'`S1hQ1E!sB%f1O2S1iO2S1jpB1000Q1hQ1i!sD&0O2S1kO2!so,2f1O2O2!sR%S1lQ1j!sC,3f2!sC,g00D9!tG%f0n20010!s#$12!s-%0i241bpB0124i251a!s1$5!u3'lpB1124!s+$5f0Q1df7!yO&mQ1gg00D^!tH'mO2S1n!s4'gO2S1o!uD'o!s='df8!sf&p!tq'Q1nQ1_!t=$fQ1p!sa&q!|@&0f2Q1qO3S1reS1sQ1rQ1N!~q$Q!~y&Q!~t&Q!~o&Q1S!}U,UQ!~[$Q1WQ!~Q$Q!~A$E9S1t!~A'!t=$uO4Q1]O7Q1^Q1b!}/%!|{%!|r'of!s7%3S1vi265heq_a!s8$6i272_H!vX$7!ub$sQ1rp-!va%!t{1g00E`S1wQ10!xd%xQ!#4v+F>S1y!u27g00FbS1z!uN9!ueAQ1tg00GFS1{!s7$6O2S1|!ue&S1}g00GiS1~!sk7f3O6S20O7g00HMS21Q1VO1Q1}O8!vG;i284__x1!v+$8i294__p!s4%9S22!v4'1Q1kf1O2Q1i!xt%!yy$8!s+$9S23f0Q1=Q1df:!yE%2!#4^$Q24f5O3!wO%!wC%!w=%O4O3i2:1H!s;$:Q1keQ1k!yX%!yn$m!xW$Q1DO3S25g00Ho!z'%f0O3!sN'!z;$3g00IPS26f9!#5V%>!sF'M!sf&7O1S28!z^&:g00J1S29g00JNS2:Q1Mg00JkS2;!u5&!u/$O2O3!{X'L!s?&Q1c!#3$,df;!ud&<!#7<$2<!s6&=!~--KHS2>!sP&!vC$!td$2S2?!sq$!s7%df!sa'@!#3?$2@!sL$!sn/oS2A!sM&Q27!uZ&2;f=!t%&D!t~'g00LUS2B!s@'!sS+1df>!s9$f>!uR+2;!s:&!sG&?!tV&CQ10f5Q1_g00M;S2Dg00MaS2E!#:Z&!v+$eS2F!#C$%kQ1=f!#<q%2GO2!#3''f1!}k%2H!#3&';Q2HO3S2IeQ2Ig00NBS2JQ17Q1HO2S2K!#;i&7O2S2L!w6'HO!#<&'IO2S2M!#6O%2N!s/'O!sQ'!s_$Pg00NjS2Qg00OFS2R!t0%f1O3pB!#6K$;2H!#6A$;S2SQ2PQ2Q!si'!t1$T!{T-;S2UQ!tu&:O2S2VQ!tj,:!tj,;!#88'2W!s/'X!t&&!tR&:!tR,!tL'Y!tL1;O2S2Z!tL1[f1Q1_Q2DQ!wL&7!zi%LeS2\O1Q2Wf4Q!s0%N!}o'!#Ir%OjS2]Q1Og00PJS2^g00Q6S2_!sD%Q_S2`!s1%RH!sZ$@!#Gf$2S2ag00RiS2b!sF%SRS2cQ!s%'g00T1S2dO1O1S2eO1S2fO1S2!x]$hO3S2iQ!t3$Q!t-$Q2aQ!so$Q2fO2S2jO3S2k!s9'dO2S2lO3O3Q2^!s]'!sA%cQ2g!t]%m!s?'hQ2jO3!~\$TP!sT4dO1O2Q2l!sF$U<O2S2n!vK%]Q1O!t--!tn+!tU+eO2S2o!tU2!tE/!sB&!sv%!#8~%!s9$!#9&+UhS2p!vg$!#;2$f1Q!s6&wQ10f3O2S2qf2!sE'O4O4!#;U+!#9I7Q!#9`;VFS2r!#9`U\g00VjS2sQ1Z!#9U%O6Q!#9&'!sb@|Q2sg00WQ!y'%X4!sx%Q!#:R%AO2S2tO3!s6'8!yd+uO3!t:'8!t:,y!u5U2uQ2sQ!#>F+!srB!v@X|!t1$!#?\$BO2!vC6!u/:!#>7Tg00XW!s-%Y:S2v!tB$!tH%7O2S2wg00Y]S2x!#GP$3S2yO2Q1tQ!#>Y'!uBD1[Q2y!u:'!vO-!#?085O6S2zO8!s$%!#>|:!#>t&<4__x!s4%<i2=4__x3!s4$=!#?0$!#4<-Q27g00Z;S2{!#<M&?Q10f1Q29Q2:Q1Mf3O2f2!#<n-!#E/&gO3Q1CQ!s`,!#<z$<f3O2Q1=f3!#Vj%f7!#68'!s+5!#@F&<!s+$=!#@R$f0Q2{f:f9fIf?f@fFfGO8!#@F$i2>6__sat7!s6$>i2?!s6%5!s6$?i2@!s6%4!s6$@!s<'A!s<%6!s6$A!sb%!#A:$i2B2H!vg%Bi2C1r!s1$Ci2D1q!s1$Di2E2H!#Ah$Ei2F2H2!s2$Fi2G2H!wC%G!sf%!s+$:i2H1E!s1$!#FV$HQ1>Q25O1e!#AE'f1!#AD%|O1S2}eQ2}!wZ'=!#LC&2~!#?z$!#YQ&!#K~$Q1=g00ZXS30f3O1f2O2S31!#:y%32Q1=Q30f2O1!#DP$!wM$!sd$2O!sQ$!x5&S34Q3!t+$4!sF&3!#@o/[6f2f1f0O3S35!#Ll8!#;y,4!#Lh$S36!ym'~Q34!xS-!#Lt%S37f0f3Q1H!#K|,d!#DZ%S38!#@&$39!#@&'3Q39O3S3:eS3;Q3:Q2KQ2OQ2SQ2UQ2VQ2XQ2YQ2[g00[\S3<!#Au'2Q1Df>!s0'!t-&=!#D[+@!s9&>!uj'!{'&26!#BS%Q!#Ez'@!{r+Q2;!s_&O2Q3>!#Ek0!s?%!#Ek2A!t6&?!#?y$3!t'%!#N}'2>!sH&Q!#EX1B!s^&!#EX%3!#EX0Q2A!sH&!#ES/C!s[&A!#EV,Q2B!s>&!#EQ/!v1'Bf!#F$-\MS3Cg00\iS3D!sJ+EeQ3Ef4Q2FO1S3F!uV0E!sJ&G!uV&G!uV&S3Hf1Q2QQ2Pf:f0f1O2!y:'IQ2PQ2Z!y$'Jf;Q2\O1S3K!#Ak%!s[$?!s[1L!s[$T!s['Mf@!s[&NQ2N!uJ$!#R72x!#=[B!#9}]!#=:+S3O!#9xC}!#=_IZQ1[!#9:+S3P!#8<DS3Q!sa$!zg$0!#3Z$3R!#7:'S3SQ1i!#3Z%2!{Q1!#6{$S3Tf0fGfEfF!#P%/?!s+$@i2I2z!#^H$Ii2J!#6C$!sH%Ji2K!s6%!#5e$K!sL%!#5_$!tA&?O2ei2L2H!#74$L!s+$!#5q$F!s+$!#661M!sw%!uY%M!s}-J!t]%!s+$!ti%6g00^4Q30Q39O1g00^YS3U!s6$8O1S3VQ30Q1gO1S3WO2Q1Hg00_6Q38Q1gQ!#3R%2Q23f0Q2=Q2<f6!#Ry0!sJ&1v!s5%O4g00_YS3XQ3VQ3W!sw%`=S3Y!sz$DO2g00`]S3Z!|s&!s<%3S3[Q1>Q3[O1O2Q!sD+24!sD&\!sD$\O!~Z$30Q2<O1Q1HO2f!xE&Q2<!sQ&]g00a=S3^!xa$D!#8|%30f0!sY&i2N1z!y/$N!#6^+2@!#6T%_!#6T'6Q3_O3S3`eS3aQ3`!#[\bQ!#fr+H!#By'!#[T<=!#PO&!#[\'3!sN%6!uz&1D!uG&S3ceQ2@f0O6i2O2e!#9d$O!ug%>Q3]O1Q!#9g'11Q32Q34Q33!v6&4O1f3!#62'35f1!#:fJd!s},32!#:f6e!#`_$!#U'$S3f!#:q/3f!w9&g!w9+7Q3gO3S3heS3iQ3h!#:g:Q3<!#8J'!#bv%fBO2Q!#:Z'3BO2S3k!~$/S3lQ26!#8L'm!#:Y+D!#:Y/!#V%'3B!#:Y+S3nQ1L!#8:'oQ1cQ3H!sB'pQ2>!#82'q!#:C2F!s?&r!#:C%r!#:C/S3sQ2A!sK+t!#:I/!#8v$S3u!#:I,S3vQ2B!sA+w!#:O/H!s<&xfH!sV,yQ3CQ3D!sC+zeS3{Q3zQ!#:D1I!sF&|!#:D%|!#:D'}!#:D$3IQ3JQ!#9x,3LQ3MQ3N!#Tl0!|52!#PU$!#P[-!sz$~!#P[-S40f!|_+!#PhD!#9ED!#:UW!#Oa$FO2S41!#:`/S42O6S43!#Of_1ZQ1tQ41!sz+4!#NTZ}!#Lq:4O6S45!#MA,!#;d$!#;hD!#Lv$!#Lh23S!#L6+DO3S46!#L6,!}'$3O2S47Q11Q47f5!yN%1Df4O2S48!#<61!#L?<9!#eb'Q!zA%4!#Fj$fKQ49fEfIfJfLO7!#9o,?!#;0,!#<;$!#;B$!#<M5Q3|O2e!s8$!#<HA!s+$!#<>AQ3iQ3h!#k@8!#B+E!x@:20!#RjF1\!yQ+:!xR-4:!xLH!xF+1f1Q!#ct$=f1!w-$!w]4!wW$!~u$2CO2Q2Cf:!#>60O!#@9$:i2P2NZ!t-$Pf0O1i2Q1si2R1ei2S1nn211112Q01021112R1112S!sa$QQ3dQ!#8o$g!#8e/24!#8e$4;!#8e'4Q4;O3S4<eS4=Q4<!#<xgu!#<pIg!#<p+!xq&!tRgu!x?0!tR@g!{r%0!wF7O5O5!#=]%3O!#>L%4>e!sE'Q1J!va%g00a[S4?f3f8O!~+'@!#7W&1!#97%4?!#wn$S4!#M2$!~6$6Q2|!#:K'4BQ11Q2|Q3R!wd'Q4?!#x|$S4C!t#&D!#3&%4D!t&+f3!sB&EQ46!#SH,b8!#y1%!#?[:!#?U'!t{&4B!#?I-f0f5f:f1!$#f%?!#lp%D!#q#&f:!s3$O2Q!#CI$!#?6=!#Q:%4F!#51%AO2S4GQ!#Rm-!#>z%4H!#JB0S4IQ26!#?w&4J!#?@+C!#?@+3AO2Q4H!#?9,4KQ1L!sz+L!#Rr%3k!x>$!ss%!w>,MQ2>!#?e&4N!#?I/!#Pd$2Q3G!#??04OQ2A!#?}&4P!#??/!#?U$!#?<-4QQ2B!#?m&4R!#?</!#?R%4SfG!sV,T!#?<%!sC'UeS4VQ4U!#?</3x!#?2%x!#?2&4W!#?2G!#6`9!#?2/x!#>q-!#>}N!#7+942Q20!#eoD!#>ED!#=p,45!#<mK9i2T4__p!s:%T!u{-1Q3Rf1O2Q2|!#Qk+4XQ1Ef5!#<M?9!s+$Tf0Q2{!zQ&O!xc$fJfDfHfIO6!#3\,!#<CH2{!#<;k!s+$!#|>%!uk$HQ1>Q4@O1S4YeQ4Y!#4O,!ye$4AO2!s4$EQ1iO2S4!#su%!s:$iQ!$-A,4C!{n,[Q4Z!s='?!$-;3cB!$-;>!#406[!#404!#:],<!#:]%\!#:]'5Q4\O3S4]eQ4]!#GNB3~!{0P}!#lHu!#F$%!#G5%!$?>%!#Qg&S4^Q!#E9/!#E{<4^O7!#EQZ1k!xV%!#jE$!x`$47!#Z96!#Du3f<Q1IO2f<f7f6f9O!#ii$!#;~&!s-%:!x},4f9!#OT$6Q37f0Q4?f6f;O2S4_Q1H!#9,A4FQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4TQ!#5k'!#5PF!y1@!#w@+40!y1g!#M\x2t!#a324`!#MNe2t!z?+a!#LMY!yq,4XQ4E!#L:24O2Q!#K{Hf0fJQ4?fJfOO2fEfF!#6IY!#E8$4?fBfGO2!#Klo^Q10Q3UQ30f6O1Q30f;O1O!$/X$=f!#\q$!v4$NQ3X!sL1!{]$!#Hj$f7!s3$!#Z%@jQ3lQ3mQ3nQ3oQ3pQ3qQ3sQ3tQ3vQ3wQ3yQ!#Vm'!#VHFQ3QQ3Tf0fKfIfJ!#eF6!s+$!vuBfC!#O\s!}P7!#OYE!#{'Ev!|G$wQ2xQ1GO1S4bO3S4c!{X+d!#?6+d!{RC!xQ,IO2S4e!#OM%!s3$f!{2/f0f9f6O!#hf$!#Jv1Q3Yf;Q1D!#ec,!s6%3S4gQ1>Q4g!#f$/f!#eT%4h!sC$hO!#f#%f=O!#e~0f=!sO&iQ!#ex/1!}M$eO!$:j,4?f;!#wE$DO3O!#>A'?f<!#=X$Q4>i2U1P!uD$Ui2V1N!s1$Vi2W2H!$DF$Wi2X1l!v7$X!#?,+!uN$2MO2S4j!t>0:!sA%!t?3!v$%O!$8-+Q3!#gU%4k!#=|'<Q4kO3S4leQ4lQ!#f&'3ce!tM$U!s+$V!s+$Wf>f0f;f5f4O9!s8$!#f''4iO1!}4+?!#d^0>!tB&m!tB+:Q4mO3S4neS4oQ4n!#LN>!#J#$!#5B%E!#d[-4SO!#x,3!#J?%!#L8'G!#L8,uO2!sZ$!#w~-!#I|$Q1cQ4!$8P%Q2>!#bP%!#Kt0|!#Kt%|Q!#wR2!#b^$!#Kn/J!#Kn2Q2B!s;'!#Kh-K!s9$fK!sM+!#Kb$!s=%S4peQ4p!#cu2L!sC&q!#Ki$4q!#Ki%!#crO!#Ki@3~f3!#Ki/!sC&q!s=/!#cuf!#;Z,!sH;`!#LFo!#EDQ}Q2z!#bu7!#DNO!$0i63SQ4!xw&f!#s4$!#M9,rQ4r!{X&5O2S4sQ11Q4s!#XR$=Q1Df6!#E&3!#><C!s+$=!#EH-SQ1IO2Q4?fNfSO2fNfS!#c<&fMfPO:!#6a,!#:aNK!#:an4oQ4n!#c?u4d!#bj-d!#bjT4eO2Q!#:90!v{+4GfA!$I0$!#bZ6Y2NB!sv$Yf0O!#\/$12Q00!#bK4O5Q30Q4_O1g00cff6f;!#IQ%!v+Y!#H&,}!#=#Gk!$PU1f0f8f7!#<k0!#K3&!#|_%1=f=!#L9$=!#eU4O!#=A+1=Q4?f5f:O2!zF%!#<G$4!#9-$!$`a%dHS4tf0g00deS4uQ4bg00eOS4vQ4bQ1DO2S4wO2S4xO2g00f5S4yO3!#DP&!#=@-?Q1`Q4tQ4?f7f<O2S4zf0O2Q!sV-1!#Td'!sS&!#Sh$!sI$!$7C+2f1O3O1S4!#HU'!$7]'f0!#<o$!se'2f1!t0+!~8%|Q4{!sF,3f2!sF0g00fU!$\B@Z1y!t|$Zi2[1x!s1$[!u/&4|!wj$!$0J$[f0Q4z!#oR$!#PK&4xg00g6S4}Q1DQ!#~[I!#T6\!#Ma&!#iMF!#Dc'!#g{=4j!#gs12O6Q!y&$Q!x}%4_O2S4~O2Q4}Q4_!|8_!#F9,!|ZF!#VI<d!#VIF!x'$eQ1iQ1K!#7d4!#U3$8f=O2f2!x<+!uz/!|;'hA!u|$~Q4wO3!ym$ei2\1R!sQ$\!s+$U!s+$Vi2]2A!s>%]i2^2AN!s2$^i2_2A!tp%_!s+$5i2`2E!#7J$`!#D3$i2a2N!#DK$ai2b2H!s2%!$cq$X!s+$Ro").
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
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    0 <= slen < 2^63 -> 0 < dst < 2^63 -> 0 < src < 2^63 ->
    (forall (m1 : mem) (j1 j2 : list byte) (a3' : word),
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegs m1 (bv_unsigned sp + -160)
         [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x7c))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 AddrP.d_lit_zlib_version)
                            (Z_to_bv 64 112) a3' a4 a5 a6 a7
                            (Z_to_bv 64 dst) (Z_to_bv 64 slen) (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrP.f_uncompress2_z) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 DH DSEP DLR SLC S0 SH SSEP DS SLR DSTR SRCR K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 160%nat ST.
    (* addi sp,sp,-160 ; sd ra / s0 .. s4 *)
    do 7 zstep.
    (* mv s2,a0 ; li a0,-2 ; beqz a3 (sourceLen's cell NULL) *)
    do 3 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s0,a1 ; beqz a1 (destLen's cell NULL) *)
    do 2 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    (* mv s1,a3 ; ld s3,0(a3) ; snez a1,s3 ; seqz a3,a2 ; and a1,a3,a1 ; bnez a1 (len > 0 with source NULL) *)
    do 6 zstep.
    first [ lazymatch goal with |- context [bv_eqb (Z_to_bv 64 ?e) (Z_to_bv 64 0)] =>
              replace e with 0
                by (symmetry;
                    repeat match goal with |- context [?a <? 1] =>
                             replace (a <? 1) with false
                               by (symmetry; apply Z.ltb_ge;
                                   first [ lia | rewrite Z.mod_small by lia; lia
                                         | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                                           rewrite Z.mod_small by lia; lia ])
                           end; reflexivity)
            end
          | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S4-PROBE u2_pro pc after the source check:" pc end; fail 1 ].
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
    (* ld s4,0(s0) ; bnez s2 (dest non-NULL: taken, over the left > 0 check) *)
    do 2 zstep. rewrite (bv_eqb_lit0' dst) by lia.
    replace (dst =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    (* sd a2,0(sp) ; sw zero,8(sp) ; sd zero,64/72/80(sp) ; auipc ; mv a0,sp ; addi a1 ; li a2,112 ; jal inflateInit_ *)
    do 10 zstep.
    exact (K _ _ _ _ MI ST FR DLC SLC MU WM).
  Qed.

  (** the epilogue (+0x168): the five saved registers and ra back, sp up 160, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegs m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x168))) fc None m (seg_rom psegs)).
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x7c))) fc None m (seg_rom psegs)).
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
                       F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xbc))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 dst) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x7c))) fc None m (seg_rom psegs)).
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
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x13c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 err) (Z_to_bv 64 slc) (Z_to_bv 64 SP) a1' a2' a3' a4 a5 a6 a7
                            s2 s3' (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x108))) fc None m (seg_rom psegs)).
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x13c))) fc None m (seg_rom psegs)).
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

  (* zlib 1.4 (      ,           ): the two wrappers over uncompress2_z on the plain image (NEW lemmas; the UBSan
     twins are DU/Zc/ZcU2TopU's, whose signatures these keep so that the composing text is one text on both
     layers: the alignment premises are unused here, the plain code has no checks).
     uncompress2 (AddrP.f_uncompress2, a 48-byte frame: 8 junk bytes, the copy of *sourceLen at sp + 8, the copy of
     *destLen at sp + 16, s1, s0, ra): both copies in, jal uncompress2_z with a1 = sp + 16 and a3 = sp + 8
     (return +0x34); then both copies out and the epilogue.
     uncompress (AddrP.f_uncompress, a 32-byte frame: sourceLen BY VALUE at sp + 0, the copy of *destLen at sp + 8,
     s0, ra): the copy in, jal uncompress2_z with a1 = sp + 8 and a3 = sp (return +0x28); then the copy of destLen
     out and the epilogue. *)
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
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                            (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 (Z_to_bv 64 (bv_unsigned sp + -32)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -40)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slc) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrP.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc slc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP SLC S0 S8 SH SSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 48%nat ST.
    (* addi sp,sp,-48 ; sd ra,40(sp) ; sd s0,32(sp) ; sd s1,24(sp) ; mv s0,a3 ; mv s1,a1 ; ld a1,0(a1) ; ld a3,0(a3) ;
       sd a1,16(sp) ; sd a3,8(sp) ; addi a1,sp,16 ; addi a3,sp,8 ; jal uncompress2_z *)
    do 13 zstep.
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x34))) fc None m (seg_rom psegs)).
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
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress + 0x28))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -32)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_uncompress2_z) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slen) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrP.f_uncompress) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat ST.
    (* addi sp,sp,-32 ; sd ra,24(sp) ; sd s0,16(sp) ; mv s0,a1 ; ld a1,0(a1) ; sd a1,8(sp) ; sd a3,0(sp) ;
       addi a1,sp,8 ; mv a3,sp ; jal uncompress2_z *)
    do 10 zstep.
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress + 0x28))) fc None m (seg_rom psegs)).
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

  (** the prologue, from uncompress2's entry to inflateInit_'s: the frame, len and left read, *destLen = 0 (or the buffer
      when it was 0), the stream's input fields and its three hook words *)
  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32768 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> 0 <= dlc -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegs m slc [C8 (Z_to_bv 64 slen)] -> 0 <= slc -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m1 : mem) (j0 j1 j2 : list byte) (s2v s3v : Z),
       ((dlen = 0 /\ s2v = bv_unsigned sp + -169 /\ s3v = 1) \/ (dlen <> 0 /\ s2v = dst /\ s3v = dlen)) ->
       mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -176) ->
       rw_cells psegs m1 (bv_unsigned sp + -176)
         [CB 8 j0; C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegs m1 dlc [C8 (Z_to_bv 64 0)] -> rw_cells psegs m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m m1 -> wmono psegs m m1 ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x70))) (Z_to_bv 64 (bv_unsigned sp + -176)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -168)) (Z_to_bv 64 AddrP.d_lit_zlib_version)
                            (Z_to_bv 64 112) (Z_to_bv 64 slc) a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 slen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_inflateInit_) fc None m1 (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrP.f_uncompress2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 DH DSEP DLR SLC S0 SH SSEP DS K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -176, bv_unsigned sp); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 176%nat ST.
    (* addi sp,sp,-176 ; sd ra / s0 .. s5 *)
    do 8 zstep.
    (* mv s1,a3 ; mv s0,a1 ; ld s3,0(a1) ; ld s4,0(a3) ; beqz s3 *)
    do 5 zstep.
    rewrite (bv_eqb_lit0' dlen) by lia.
    destruct (Z.eqb_spec dlen 0) as [E0|NE0].
    - (* *destLen = 0: left = 1, dest = the byte at sp + 7. li s3,1 ; addi s2,sp,7 *)
      cbv beta iota. zstep. zstep.
      (* sd a2,8(sp) ; sw zero,16(sp) ; sd zero,72/80/88(sp) ; auipc ; addi a0,sp,8 ; addi a1 ; li a2,112 ; jal inflateInit_ *)
      do 10 zstep.
      subst dlen.
      exact (K _ _ _ _ (bv_unsigned sp + -169) 1 (or_introl (conj eq_refl (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
    - (* mv s2,a0 ; sd zero,0(s0) ; j *)
      cbv beta iota. do 3 zstep.
      do 10 zstep.
      exact (K _ _ _ _ dst dlen (or_intror (conj NE0 (conj eq_refl eq_refl))) MI ST FR DLC SLC MU WM).
  Qed.

  (** the epilogue (+0x74): the six saved registers and ra back, sp up 176, ret *)
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 s5 : word) (SP : Z),
    rw_cells psegs m (SP + 120) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 176 <= 2^47 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (SP + 176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x74))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K.
    do 9 zstep.
    exact K.
  Qed.

  (** inflateInit_ failed (+0x70, a0 = its code, nonzero): straight to the epilogue *)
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x70))) fc None m (seg_rom psegs)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 SP rcv FR SP0 SPH RCR RC0 K.
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota.
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 SP FR SP0 SPH K).
  Qed.

  (** inflateInit_ succeeded (+0x70, a0 = 0): next_out = dest, avail_out = 0, the cap s5 = 2^32 - 1, then the output refill
      (+0xc8) *)
  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc s2v s3v len : Z),
    mem_inv psegs m -> rw_cells psegs m (SP + 32) [C8 no] -> rw_cells psegs m (SP + 40) [C4 ao] ->
    (forall (m' : mem) (a1' : word), mem_inv psegs m' -> munch [(SP + 32, SP + 44)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 32) [C8 (Z_to_bv 64 s2v)] -> rw_cells psegs m' (SP + 40) [C4 (Z_to_bv 64 0)] ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) (Z_to_bv 64 4294967295) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0xc8))) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x70))) fc None m (seg_rom psegs)).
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

  (** the loop's exit (+0x114, a0 = err): *sourceLen -= len + avail_in, then by dest: into the caller's buffer, *destLen =
      total_out and inflateEnd (returning to +0x144); into the byte at sp + 7, left = 1 when total_out <> 0 and err =
      Z_BUF_ERROR, and inflateEnd (returning to +0x174). s1 = err across inflateEnd *)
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
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x144))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    (s2v = SP + 7 -> forall (m' : mem) (a1' a2' a3' : word), mem_inv psegs m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegs m m' -> rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x174))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 err) (Z_to_bv 64 (SP + 8)) a1' a2' a3' a4 a5 a6 a7
                            (Z_to_bv 64 s2v) (Z_to_bv 64 (if negb (tot =? 0) && (err =? Z_BUF_ERROR) then 1 else s3v))
                            (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrP.f_inflateEnd) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 s2v) (Z_to_bv 64 s3v) (Z_to_bv 64 len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x114))) fc None m (seg_rom psegs)).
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

  (** the rc, from +0x17c (s1 = err, s3 = left, err <> Z_NEED_DICT, the case +0x144 / +0x174 settle): Z_STREAM_END gives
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x17c))) fc None m (seg_rom psegs)).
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

  (** after inflateEnd into the caller's buffer (+0x144): Z_NEED_DICT gives Z_DATA_ERROR, else the rc at +0x17c *)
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x144))) fc None m (seg_rom psegs)).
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

  (** after inflateEnd into the byte at sp + 7 (+0x174): the same *)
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
                    F (Z_to_bv 64 (addr! (AddrP.f_uncompress2 + 0x174))) fc None m (seg_rom psegs)).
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
