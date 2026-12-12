(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zh_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 114 lines of code are new or changed and 148 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Layout Exit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.K1A.P Require Import Printf_stdio_iface.   (* k1g: the K1A printf fork *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Zlib_iface Driver_iface Drv_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zh_kit () := KReplay.lz_vm "##MRI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq00!u;<3nat00C!sE;6lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib3TacAmk_CB_cells_bytesK!w^A2!sFB!tdd5Cells;!t`-!u^g;!u^-!svg>!vV/wf!uki8!su'!z/83and!yi/5Lists7ListDef6firstn!sE;5skipn!s~84True!{14!{K'x!s@/!|u4Z00!uq_1P:Zlib_iface6zs_pubC56Stdlib6ZArith6BinInt1Z2le!~O>Z01!s`>t!sB<3pow!s}@2!uWa6Zh_kit<le8_of!{7jMem3le8C!#5y?7Z_to_bv!u6k4!u6s4K!z1;1K!{g<1C!sA78eq_ind_r!#6p;3appI!}\h4cell00K!ssn1!sso2!sso5K!#39<!#89_6Malloc9!s,%Rep2wzC4!}[&9micromega;ZifyClasses7rew_iff!~&<6of_nat!smB5mkrel!y]87iff_sym!t034Znat5Nat2Z7inj_iff!zz:q!zz/!#?9<1!t0>9is_nonneg!u_<>pow_po!sND:pow!sJ&!#@8;:comparison00!sp<7!sL%eI!vz5:ZM!w,,!s\$!xy$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Eb<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Cz=!v>$!uvG3!sj<6option02!wk<8B!sl&C!z<@CZ!sT$Checker_sou!xH?bool!#Ja-!sF81!t@A=!t@0C!{8<4find!wUI5!wUE7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Lemma Z_to_le_bytes_inv : forall (bs : list byte), Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb.
  assert (R0 : 0 <= bytes_le_to_Z bs).
  { clear. induction bs as [|c cs IHc]; cbn [bytes_le_to_Z]; [lia|]. pose proof (bv_unsigned_in_range 8 c) as Rc. change (bv_modulus 8) with 256 in Rc.
    rewrite lor_shiftl8_add by lia. lia. }
  rewrite lor_shiftl8_add by lia. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    symmetry. apply (Z.mod_unique_pos _ _ (bytes_le_to_Z bs)); lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z bs) / 256) with (bytes_le_to_Z bs); [exact IH|].
    apply (Z.div_unique_pos _ _ _ (bv_unsigned b)); lia.
Qed.

Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> exists z, 0 <= z < 2^64 /\ le8 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^64). split; [apply Z.mod_pos_bound; lia|].
  unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Z.mod_mod by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 8 (bytes_le_to_Z bs) 64) by lia. reflexivity.
Qed.

Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> exists z, 0 <= z < 2^32 /\ le4 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^32). assert (R : 0 <= bytes_le_to_Z bs mod 2^32 < 2^32) by (apply Z.mod_pos_bound; lia).
  split; [exact R|].
  unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite (Z.mod_small _ (2^64)) by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 4 (bytes_le_to_Z bs) 32) by lia. reflexivity.
Qed.

Lemma rw_cells_addr_eq : forall m A A' cs, rw_cells psegs m A cs -> A = A' -> rw_cells psegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma rw_cells_recast : forall m A cs cs', rw_cells psegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb.
  assert (Es : cells_size cs' = cells_size cs).
  { rewrite <- (cells_bytes_length cs' Hwf'), <- (cells_bytes_length cs Hwf), Eb. reflexivity. }
  split; [split|]; [exact Hwf'| rewrite Eb; exact Hb| rewrite Es; exact Hw].
Qed.

Lemma zs_pub_of_bytes : forall bs : list byte, length bs = 48%nat ->
  exists ni ai ti no ao to p1 p2,
    cells_bytes (zs_pub ni ai ti no ao to p1 p2) = bs /\ cells_wf (zs_pub ni ai ti no ao to p1 p2)
    /\ 0 <= ni < 2^64 /\ 0 <= ai < 2^32 /\ 0 <= ti < 2^64 /\ 0 <= no < 2^64 /\ 0 <= ao < 2^32 /\ 0 <= to < 2^64.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zh_kit ()) [] "#%glp%1p%2p%3p%4p'2g0000S10g000Pg0013S11g001QS12Q!s%$g0026S13O1O1S14O1S15!s2%6O1S17g002[S18g0035S19g003TS1:Q16f0O2g0044S1;Q!s%~!s%Tg004SO1!s$%S1<!s1,=!s1'!s$kS1>O3g0052g006HS1?Q19Q1=Q!s/&<!s/4=Q!sJFg006hS1@Q19O1O3!s$1S1Af1f0O3Q18Q!wh$7HS1Bg008ZS1CQ1Af1O2O1f1!ti$9jQ1Af2!s4&;=S1DQ!sL%2O2O1g00<LS1E!ss$9Q!xH$g00<gS1FQ16Q1=f3O3O2Q1=O3Q!sN1Q!sI&<g00=FS1G!sW,S1H!s\%<!s\=Q!sW&<Q1HO3S1I!sXC=!sX-IO3S1J!thC!sX+=Q1JO3S1K!uBD!sX-KO3S1L!u>OLO3S1M!u>OMO!v},g00=dS1NO2!s$/g00>@S1Og00>ZS1PQ1PQ1OQ!s/Q7!s%$!s/+!te%7Q!yM$?8S1Qf7f6f5f4f3f2!yu$8S1RO1S1Sf!u?'DQ1RO1!s1$Eg00@HS1Tg00@dS1Uf7!tw$ABS1Vf7g00A^S1Wg00B;S1XQ12Q!#3j&YQ!s6&!s%%!#3t%ZO1S1[O1S1\O2S1]O2O2S1^!t;%Q1TQ1Uf6O2S1_Q1Vf6Q1WQ!sp&!s`$`O2S1aO2O2!sX05O2S1bQ1Vf5Q1]O2S1cO2S1d!sK04O2Q1Vf4!sH$!sg23O2S1eQ1Vf3Q!t-%S1f!sE,!sU$Vf2!sa&S1gO2S1hO2S1iO2S1jO2S1k!sA%lO2i202p2pB0120O2i212p1!s4$1O2i222to!s4$2O2i232a!s4%3O2i242n!s4%4O2i252ti!s4$5O2i262a!s4%6O2i272n!s4%7O2f0!z<8f5!{kMf6O3S1m!{jOmO3S1n!{jOnO3S1o!~&OoO3S1p!~&OpO3S1q!u>OqO3S1r!u>Or!~&-Q!}}3!w1E7O3S1s!tqOsO3S1t!tqOtO3S1u!w1OuO3S1v!w1OvO3S1w!u>OwO3S1x!u>Ox!w1=!#5sT!#5|CSf@O3Q1lO!}s+!}m'!}g'!}a'!}['!}U'!}O'!}IA!xs-9!uO'!vXI!s]':!#>X$y!vbOyO3S1z!xzOzO3S1{!xzO{O3S1|!uHO|O3S1}!u>O}!xz?!v`L;!v`%~!tHO~O3S20!v`N20O3S21!v`N21O3S22!v`N22O3S23!u>N!sS$!v`8!|ZxD!|Z~!|Z-!xJ-=O3O!v/O!sh5>!#HJ%24!x\O4O3S2!#<\MQ25O3S26!x\O6O3S27!x\O7!x\=!v7U?!v7'8!v7O8O3S29!v7O9O3S2:!v7O:O3S2;!v7O;!v79!{kxH!{k~!wyBA!{t&!wvM!ss>B!ss'S2<!x>O<O3S2=!x>O=O3S2>!x>O>!x>;!uf^C!uf,?!ufO?O3S2@!ufO@O3S2A!ufOA!uf7!z|xL!z|~!z|-!wP@E!{,+!wMM!s~GF!s~,S2B!wxOBO3S2C!wxOC!wx9!u=gG!u=/D!u=ODO3S2E!u=OE!u=5!z5xPO!#HT~!#HT+!w#HI!z>-!v|M!t1PJ!t1/S2F!wZOF!wZ7!tlpK!tl1G!tlOG!tl3!yFxTO!#E@~!#E@5!vVHM!vV/!vSN!t<YN!t<2!w<2!tCyO!tC=!xWxXO!#B+~!#B+>!v,HQ!v,?!t2&fSO3!uD$!s['T!s6&!z'&f0O3S2H!sI-<f1O3S2IQ17Q!s?%!s2%!sx+!sX$J!s{0!sX$K!sR$!s?$!s2&!sd-!s20J!#mw$BYS2Lf>f\!}^0!#dV,0O2S2MQ1Vf0!#e?$2NO2S2O!wh%g00CkS2Pg00E3S2QQ11Q1[O1S2R!s`%SO1S2Tf?O3O2i281z!wV$8!t<2!su'Q2Tf@O!x<'8!ygxl!ygn!u34!#?;%!v^-1O2S2UQ1Vf1!v^&VO2S2W!sZ'PQ2QQ2R!sN%XO1S2YfCO3!uqxp!uqnEQ!#j\'!#j@$2Z!uI34O2S2!x{$\fFO3g00EYS2]fEfa!z+5!yz+aO2S2^O2S2_!yz+FkS2`Q!yc%afF!y8,!y^3!sY&Q2afG!y^~Q1Sfu!y^t!u3-I!y^-!yT+!v8$bO2S2c!sP'`Q!yJ%dfJ!yJzy!u]nf!u,-!y-$efMO3Q2LfJfb!~q>K!x_=!sL-L!x_~Q1Sf~!#3?~N!x_'!~x,YfO!xByp+01C!uCm!~W,\fR!x=%Qfg!wo>R!x=HS!x=~!u{&H!x@~fU!x@7V!x@}L!x@yYO3Q2]fXfl!#6j=Y!#78GZ!x@~!x@&Q!#7;~\!x@+!#6~'df]!x@}U!#6yvef`!}Z%]fm!}4>^!}ZH_!x@~!x@&Z!}Z~fa!}Z7b!x@}^!}ZyeO3g00H3S2f!u,xa!u,hfbQ!tnT!te;BQ1Qfi!$4F32gO1p+01`O!#S{$DQ2g!$4F&!#H^%iO2S2hQ1Vfi!#H^%iO2Q!$1A$!uX[fY!uPL!uG@hf_!uG3j!uG%_!uG,j!uG2hO2Q1Vfh!$4S6_!sB%_!$4P%Q1j!#jH&!u_QfP!uWC!uN@gf^fU!uN1k!uN%^!uN,k!uN2g!u2%g!uN7^!sB%^Q!$8$5U!sB%U!s^+i!uj'!ulKfG!ud:!u[@ff]fTfK!u[/l!u[%]!u[,l!u[2f!t{%f!u[7]!sB%]!u[7T!sB%T!s^7K!sB%K!sB+h!uw,!uyCf>!uq1!uh@ef\fSfJfA!uh,m!uh%\!uh,m!uh2e!tl%e!u07\!sB%\!uh7S!sB%S!s^7J!sB%J!sB7A!sB%A!sz+g!v+/!v-;f5!u~$!uu@df[fRfIf@f7!uu'n!uu%[!uu,n!uu2d!t]%d!ty7[!sB%[!uu7R!sB%R!s^7I!sB%I!sB7@!sB%@!sz+^!uu?fp!um-!ud1cfZfQfHf?f6fq!ud%o!ud%Z!ud,o!ud2c!tL%c!th7Z!sB%Z!ud7Q!sB%Q!s^7H!sB%H!sB7?!sB%?!sz/!$DE&]!uo1!us,fhg00HMS2p!ug0bfYfPfGf>f5fpfhO8S2q!ug%YO3S2r!uj'qO1S2s!tU0bO2S2tQ1Vfb!tF$S2uO2S2v!sK0YO2S2wQ1VfY!#U1%xO2S2y!sK0PO2S2zQ1VfP!sp&{O2S2|!sK0GO2S2}Q1VfG!sK&~O2S30!sK0>O2S31Q1Vf>!t=%32O2S33Q1dO2S34O2S35O2S36O2S37O2S38O2g00HhS39Q17ft!v:$8!#Z0$IFS3:Q16f0Q!s-$Q2`!#[<%ZO2O1!s;%fq!sC'!#[Y&Q!sC,!s;,H!s;/!sm'?!sm-i!sX36!sC$1@Q16O1S3!$7G$3<O3S3=O3S3>!s7%?O3O3!za&i291l!x_$9Q!uF%r!uF+!t5&uQ!uI+!s`/!s[0n!s[;s!ui1f0Q!tT%!so;l!soKo!sw,=!#h5+!sy7j!sySm!t%,<!#i:-!t'7f!t'[k!s-&i!t;,;O!#jS1!t?0p+01W!xZ,!zS$@O1f0O!y5-!{5$AO1f9O!y--GO2S3BO1fB!s</PO2S3CO1fK!sh/YO2S3DO1fT!sR/bO2S3EO1f]O6!~m-?g00IcS3Fg00K0S3GQ3EO1Q1?Q!s9$L=S3HQ3D!s9-MJS3IQ1<fpO2S3J!s>%Q3GQ3C!sL'!s4$B!s4,HQ3A!s4,!sc$hO2S3K!sU-@!{^%3F!$[D4!#4K'eQ2reQ2pQ2sQ38Q2pQ1N!~g$!s+%!#ol+fpO!#tP$S3L!sG-!sS:h!sS+M!sG'NO2S3!s'$OO2S3!w/$QO2S3RO2S3SO2g00NWS3T!tS&3SQ!s2%3LQ3Rp+01K!s@'QQ!sL,P!s2-O!sX'MQ3Nfz!uD'NQ3TQ3TO4!s$1Q1D!vK+g00O3S3UfbO1!w'0UfY!s8/!wb/UfP!sA/!s8$G!se4>!s8/!wd/Uf5!sA%!wh;eQ2s!wa%vQ37!s/$tQ2ug00PCS3V!w60fO2S3W!#sT%8Q1Pg00PjS3XQ3WO1S3!$X3$5O1S3ZO3S3[g00QJS3\!si$P!sr%O1Q3X!se%O1!s?$9g00Qo!s9%Q3Xf1!sI$f0O1!t6&9!$az$g00RL!s1$2O3i2:1y!}U$:i2;1x!s1$;S3]Q3WQ3Yg00RoS3^!sy$YO2Q1=Q3ZQ!s7&ZO2S3_O<fvO4S3`Q3[Q!ua2iO2S3a!#{s%!tg&Q3aO1S3b!u\$4O1S3cO3S3dQ!uW?3]Q3aQ3b!tI'b!zr$Q3c!s7'cO2S3eO<f{O4S3fQ3d!tZ3lO2S3g!tZ3gO1S3hQ!tR%i!tRDgQ3h!tA'h!tR,eO<p+01AO4S3jQ3i!tJ3oO2S3k!xa-!tJ$kO1S3lQ!xT%m!tJDkQ3l!tJ'l!wR,_!tJ%FO4S3nQ3m!tJ3rO2S3o!tJ3oO1S3p!tJ&q!tJDoQ3p!tJ'p!tJ4KO4S3rQ3q!tJ3uO2S3s!w:3sO1S3t!w:&u!tJDsQ3t!tJ't!w:4PO4S3vQ3u!tJ3xO2S3w!tJ3wO1S3x!tJ&y!tJDwQ3x!tJ'x!tJ4UO4S3zQ3y!tJ3{O2S3{!w:3{O1S3|!w:&}!tJD{Q3|!tJ'|!w:4ZO4S3~Q3}!tJ2p+01aO2S40Q1>!tM/40O1S41!$eb02g00SI!$f$%!$oI'42O3S43!tpC40Q41!tp&41O2Q1>Q42!s7'2O2!tx%`O4S44Q43g00SnS45!xp%46!#F@$!xC$S47Q45!we%48!s?'xO2S49!s?${O1S4:!s?'|O2S4;Q45!w6&~O2S4<O1S4=!sI'XQ4<O1O2S4>!sN+p+01fO2S4?O1S4@!sQ-?!sQ%A!sQ0CO2S4BO1S4C!sQ-B!sQ%DQ46Q47Q48Q49Q4:Q4;g00TSS4EQ1YQ1`O2S4FQ1VQ1UQ1YO2S4G!sl&1`O2!s?'aO2pB1000S4H!s/'I!sN'!s\$JQ1Ng00U;S4K!t$%f1O3pB0000i2<2HapB012<S4LQ!sS$!sd'!t%+pB1!sF$MQ!tj&\O2S4NQ!t_,\!t_,]!t_,O!s/'P!t#&!tO&\!tO,!tI'Q!tI1]!tI3Rf1Q3^g00U_g00VE!uU'O2Q4GeS4SO1S4TQ4Of4Q!s3%UQ4Hp-!#f[$@g00VfS4VO1Q10Q4VO1g00WRQ1Pf!wS$Wg00X0S4X!zZ$g00XNS4Yg00Y2S4Z!s;'Y]S4[g00Z<S4\Q4\g00Z\S4]g00[<S4^Q!sQ&Q4[Q!sG$Q!sB%`S4_!sB:\DS4`!#=Y$\oS4a!t}$UO2g00]Rg00^!|M%3O2S4bO4g00^\S4cO7S4dg00_<!s~7f3O6S4eO7g00_`S4fQ4\O1Q4dO8g00`B!sZ,]O2S4gg00`df0f2!w%%aVS4hg00b6S4iO2Q18Q!s6%Vf0f!w8$iO3dg00cB!t}%f1O3O4S4ji2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!$o7$@i2A4__!$oE%AS4k!x+'EQ2Mf1O2Q2U!y'-@!s+$AS4lf0Q1Vf{!yL$f{fwO3i2B7__arith!t8$Bi2C7__sat11!s7$Ci2D6!s7$9!s6$Di2E!s6%8!s6$E!s<'F!s]&0!s7$F!sc'G5cstr7!s5$Gi2H!s5$6!s5$Hi2I!s5$5!s5$Ii2J!s5$4!s5$Ji2K!s5$3!s5$Ki2L!s5$2!s5$Li2M!s5$!tt%Mi2N!s5$!tL%Ni2O4cstr!s4$Oi2P2L!t}%P!s+SQ!#BL%!#@v$!#?X$!#>:$!#<t$!#;V$!#:8$~Q3}Q44Q43!#4`4Q4=Q4>Q4@Q4AQ4CQ!#5+6Q4FQ4IQ4LQ4MQ4NQ4PQ4QQ4RQ!}f$Q!}_1Q!}Z/Q4WQ!}I&Q4Y!{P7Q!}'9Q4eQ!}%9Q!||$Q4bg00caS4mg00dHS4n!s<$!}5%YO2S4oQ2RO3O4Q!|{%pO7Q!|V+pO8Q4gQ4j!vk$=!s+$>!s+$?!{1%!{%'q!{%+f1Q2NO2Q2V!{%7rf0!#Z+%{!{%'!su$B!s+$C!s+$D!s+$E!s2-F!sD-G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!yNTO4Q2pQ2yQ36!s/$wQ2x!yb~!ybXQ4kQ!~s'rQ1aO2frfn!vp~!vp`!}@~!}@~!}@oQ4mQ!}6&oQ11Q1ZO1!}0-s!}0/s!}0Kt!}00^O2Q2b!}07u!}0+r!y>~!y>f!}0&|Q35!s/$zQ2{!}0~!}0a2ifife!}%~!}%~!}%~!}%:Q4qQ4rf0Q2h!vU~!vUd!z@%30Q3!zI%}Q2~!#8J~!#8Jb`!#D?$`f\!zG~!zG~!zG~!zGC!#5h$`!v\~!v\f!zN&3Q1d!s/$1Q32!zN~!zNdW!#?r$WfS!zN~!zN~!zN~!zN<tQ!#=8,W!v\~!v\f!zN%1bQ1c!zE~!zEdN!#5m$NfJ!#5m~!#5m~!#5m~!#5mEN!v\~!v\f!#uP2!s$3i2Q3E!%Im%Qi2R3R!s3&R!#r2$n200100001012!s/$00i2S1H!sK$S!s+$2!sQ+1!sQ,12;!sQ$T1e!tX$Ti2U3E!%Jq%Ui2V3R!s3&V!t8=!t3-3!t3=!t-'W3E!%Kk%Wi2X3R!s3&X!t-H4!t-EY3E!%Le%Yi2Z3R!s3&Z!t-H5!t-E[3E!%M_%[i2\3R!s3&\!t-H6!t-E]3E!%NY%]i2^3R!s3&^!t-H7!t-E_2c!#^B$_i2`2!#^?%`i2a2c!s2%ai2b2!#^H%bi2c2c!s2%ci2d2!#^Q%di2e2c!s2%ei2f2!#^Z%fi2g2c!s2%gi2h2!#^c%hi2i2c!s2%ii2j2!#^l%ji2k2c!s2%ki2l2!#^u%li2m2c!s2%mi2n2_!{1%ni2o2L7!s2$o!ub'1!v0:i2p2L6!s2$p!sR+1!sR;q2L5!s2$q!sREr2L4!s2$r!sREs2L!$/2$s!sREt2L!$9~$t!sREu2L!#eM$u!sREv2L!s2%v!sR=i2w2W!#5R$wi2x2E!#5|$xi2y1L!sc$yi2z2bs!s2$zo").
Qed.


(* ai1r's env block (Section WithCeiling0: LXW .. heap_sep) is cut here;
   only P/Zg_inflate_top, outside MAIN_A's cone, used it, and it rests on ai1r's P / MallocP statics. *)
Section BindR.
  Import ITree.Exc.
  Lemma impl_bind_assoc_r : forall {A B C} (t : itree node A) (g : A -> itree node B) (f : B -> itree node C) Q ms,
    impl psegs (at_node psegs) (ITree.bind node (ITree.bind node t g) f) Q ms ->
    impl psegs (at_node psegs) (ITree.bind node t (fun x => ITree.bind node (g x) f)) Q ms.
  Proof.
    intros A B C t. induction t as [r|n k IH|k IH]; intros g f Q ms H; cbn [ITree.bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
    - cbn in H |- *. destruct H as [bs H]. exists bs. apply IH. exact H.
  Qed.

  Context {St : Type}.
  Lemma implM_bind_assoc_r : forall {A B C} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C) s Q ms,
    implM psegs (Monad.mbind (Monad.mbind m g) f) s Q ms ->
    implM psegs (Monad.mbind m (fun a => Monad.mbind (g a) f)) s Q ms.
  Proof.
    intros A B C m g f s Q ms H. unfold implM, Monad.mbind, ebind in *.
    apply impl_bind_assoc_r in H. eapply MonadX.impl_bind_cong; [| exact H].
    intros [|[a s']] ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.

  Lemma implM_bind2 : forall {A B C} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C) s Q1 Q ms,
    implM psegs (Monad.mbind m g) s Q1 ms ->
    (forall b s' ms', Q1 b s' ms' -> implM psegs (f b) s' Q ms') ->
    implM psegs (Monad.mbind m (fun a => Monad.mbind (g a) f)) s Q ms.
  Proof. intros A B C m g f s Q1 Q ms H1 H2. apply implM_bind_assoc_r. eapply implM_bind; eassumption. Qed.
End BindR.

Lemma to_bytes_zrepeat0 : forall n, to_bytes (zrepeat 0 n) = MallocRep.zeros (Z.to_nat n).
Proof. intros n. unfold to_bytes, zrepeat, MallocRep.zeros, MallocRep.b8. apply map_repeat. Qed.

Lemma to_bytes_len : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
