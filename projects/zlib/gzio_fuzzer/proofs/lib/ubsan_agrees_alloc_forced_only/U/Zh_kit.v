(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zh_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 7 of its 272 lines of code are new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout Exit Printf_stdio_iface Zlib_iface Driver_iface Drv_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zh_kit () := KReplay.lz_vm "#$-cI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Logic2eq00!u;<3nat00C!sE;6lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3TacAmk_CB_cells_bytesK!wiA2!sFB!too5Cells;!tk-!utr;!ut-!t%r>!vw/wf!v4t8!t$'!zf83and!zH/5Lists7ListDef6firstn!sE;5skipn!s~84True!{h4!|&'x!s@/!}T4Z00!u|j1U:Zlib_iface6zs_pubC56Stdlib6ZArith6BinInt1Z2le!#39=Z01!s`>t!sB<3pow!s}@2!ubl6Zh_kit<le8_of!{nuMem3le8C!#6y?7Z_to_bv!uLv4!uL~4K!zh;1K!|F<1C!sA78eq_ind_r!#8-;3appI!~Fs4cell00K!s~y1!s~z2!s~z5K!#4D<!#9pj6M!s9$9!s,%Rep2wzC4!~f&9micromega;ZifyClasses7rew_iff!#35;6of_nat!smB5mkrel!z<87iff_sym!t034Znat5Nat2Z7inj_iff!{Y:q!{Y/!#A-<1!t0>9is_nonneg!u_<>pow_po!sND:pow!sJ&!#B,;:comparison00!sp<7!sL%eI!vz5:ZM!w,,!s\$!y+$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#GW<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ed=!v>$!uvG3!sj<6option02!wk<8B!sl&C!z<@CZ!sT$Checker_sou!xH?bool!#LV-!sF81!t@A=!t@0C!{8<4find!wUI5!wUE7!#FenFrame3ivlI!wfC0!#<di4Spec4Prog6PState!#F0k!#9J%<!s,%Blocks5block!#B/k7Drv_kit@RHEAP_frame_stmt!#HCwlx_en!#D<j7!v5%U=R!s/%!t2%5!u?$!u4w:lx_statics!t,xzl!t,t;Stdio!t-%=stderr_wfile!#Mjl6Layout9ssp!#Rpo!xL';!xL&Tree8rauxv_ok!#K<@;bv_unsigned!#3atstk!s{oImage5useg!#L7n7Ceiling=!sD%c!s4%!xcs;GLOBALS_TOP!u3n4Step8rw!yf&!#SS;add!#SS?3!zIr:R!#IS'4RAT!uio3Mem7mem_i!#5uk!zq,5munch!s}uwmono!#<U+!#[t1Forall!#c~=4prod!#;rk!#8\8@rclient_write_ok!#\r8or!#eW3!#U0%no!#;Pl!#<Z&;!#70%addr!#9@wZH_STATICS!xct7outside!v3tA!sI$_on_of_!zoo!t1,8!t1'K!xs;2!tBt@!#>s+!sT%!uLulxs!ya$!#K{E6!#H[D3!smF7!|T85False!#f,x;ZL_RELRO_LO!t-~RO_HI!t-w9ZL_GOT!u4z!t+'!u2y8ZL_MREPL!#BT@D!#BT,_in_range!sYA:bv_modulu!#fCr2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!#8[76!#fJ$!tyn6MStateC!#jE%_!#F7-!tP78eq_trans!#3Ls>!#BM&!#4To!#e_+:!t'%size!#cUA9and_morph!sOB!wU$ff!vG9iff_refl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#f#Dapp!x%t?!#N9'!#9Xzssp!#@;p!z4,!#O7%!sR%!#=-;!#kkj!#I@5:RAUXV_CELL!~7u<!#5g'lit!#ge?1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation usegs := Image.usegs.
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

Lemma rw_cells_addr_eq : forall m A A' cs, rw_cells usegs m A cs -> A = A' -> rw_cells usegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma rw_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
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
  ltac2:(KReplay.run1z (kr_t_Zh_kit ()) [] "#%glp%1p%2p%3p%4p'2g0000S10g000Pg0013S11g001QS12Q!s%$g0026S13O1O1S14O1S15!s2%6O1S17g002[S18g0035S19g003TS1:Q16f0O2g0044S1;Q!s%~!s%Tg004SO1!s$%S1<!s1,=!s1'!s$kS1>O3g0052g006SS1?Q19Q1=Q!s/&<!s/4=Q!sJFg0073S1@Q19O1O3!s$1S1Af1f0O3Q18Q!wh$7SS1Bg0090S1CQ1Af1O2O1f1!ti$:KQ1Af2!s4&;iS1DQ!sL%2O2O1g00=CS1E!ss$9Q!xH$g00=^S1FQ16Q1=f3O3O2Q1=O3Q!sN1Q!sI&<g00>=S1G!sW,S1H!s\%<!s\=Q!sW&<Q1HO3S1I!sXC=!sX-IO3S1J!thC!sX+=Q1JO3S1K!uBD!sX-KO3S1L!u>OLO3S1M!u>OMO!v},g00>[S1NO2!s$/g00?7S1Og00?QS1PQ1PQ1OQ!s/Q7!s%$!s/+!te%7Q!yM$?oS1Qf7f6f5f4f3f2!yu$8S1RO1S1Sf!u?'DQ1RO1!s1$Eg00AJS1Tg00AfS1Uf7!tw$BDS1Vf7g00B`S1Wg00C=S1XQ12Q!#3j&YQ!s6&!s%%!#3t%ZO1S1[O1S1\O2S1]O2O2S1^!t;%Q1TQ1Uf6O2S1_Q1Vf6Q1WQ!sp&!s`$`O2S1aO2O2!sX05O2S1bQ1Vf5Q1]O2S1cO2S1d!sK04O2Q1Vf4!sH$!sg23O2S1eQ1Vf3Q!t-%S1f!sE,!sU$Vf2!sa&S1gO2S1hO2S1iO2S1jO2S1k!sA%lO2i202p2pB0120O2i212p1!s4$1O2i222to!s4$2O2i232a!s4%3O2i242n!s4%4O2i252ti!s4$5O2i262a!s4%6O2i272n!s4%7O2f0!z<8f5!{kMf6O3S1m!{jOmO3S1n!{jOnO3S1o!~&OoO3S1p!~&OpO3S1q!u>OqO3S1r!u>Or!~&-Q!}}3!w1E7O3S1s!tqOsO3S1t!tqOtO3S1u!w1OuO3S1v!w1OvO3S1w!u>OwO3S1x!u>Ox!w1=!#5sT!#5|CSf@O3Q1lO!}s+!}m'!}g'!}a'!}['!}U'!}O'!}IA!xs-9!uO'!vXI!s]':!#>X$y!vbOyO3S1z!xzOzO3S1{!xzO{O3S1|!uHO|O3S1}!u>O}!xz?!v`L;!v`%~!tHO~O3S20!v`N20O3S21!v`N21O3S22!v`N22O3S23!u>N!sS$!v`8!|ZxD!|Z~!|Z-!xJ-=O3O!v/O!sh5>!#HJ%24!x\O4O3S2!#<\MQ25O3S26!x\O6O3S27!x\O7!x\=!v7U?!v7'8!v7O8O3S29!v7O9O3S2:!v7O:O3S2;!v7O;!v79!{kxH!{k~!wyBA!{t&!wvM!ss>B!ss'S2<!x>O<O3S2=!x>O=O3S2>!x>O>!x>;!uf^C!uf,?!ufO?O3S2@!ufO@O3S2A!ufOA!uf7!z|xL!z|~!z|-!wP@E!{,+!wMM!s~GF!s~,S2B!wxOBO3S2C!wxOC!wx9!u=gG!u=/D!u=ODO3S2E!u=OE!u=5!z5xPO!#HT~!#HT+!w#HI!z>-!v|M!t1PJ!t1/S2F!wZOF!wZ7!tlpK!tl1G!tlOG!tl3!yFxTO!#E@~!#E@5!vVHM!vV/!vSN!t<YN!t<2!w<2!tCyO!tC=!xWxXO!#B+~!#B+>!v,HQ!v,?!t2&fSO3!uD$!s['T!s6&!z'&f0O3S2H!sI-<f1O3S2IQ17Q!s?%!s2%!sx+!sX$J!s{0!sX$K!sR$!s?$!s2&!sd-!s20J!#mw$C[S2Lf>f\!}^0!#dV,0O2S2MQ1Vf0!#e?$2NO2S2O!wh%g00E8S2Pg00FKS2QQ11Q1[O1S2R!s`%SO1S2Tf?O3O2i281z!wV$8!t<2!su'Q2Tf@O!x<'8!ygxl!ygn!u34!#?;%!v^-1O2S2UQ1Vf1!v^&VO2S2W!sZ'PQ2QQ2R!sN%XO1S2YfCO3!uqxp!uqnEQ!#j\'!#j@$2Z!uI34O2S2!x{$\fFO3g00G1S2]fEfa!z+5!yz+aO2S2^O2S2_!yz+HNS2`Q!yc%afF!y8,!y^3!sY&Q2afG!y^~Q1Sfu!y^t!u3-I!y^-!yT+!v8$bO2S2c!sP'`Q!yJ%dfJ!yJzy!u]nf!u,-!y-$efMO3Q2LfJfb!~q>K!x_=!sL-L!x_~Q1Sf~!#3?~N!x_'!~x,YfO!xByp+01C!uCm!~W,\fR!x=%Qfg!wo>R!x=HS!x=~!u{&H!x@~fU!x@7V!x@}L!x@yYO3Q2]fXfl!#6j=Y!#78GZ!x@~!x@&Q!#7;~\!x@+!#6~'df]!x@}U!#6yvef`!}Z%]fm!}4>^!}ZH_!x@~!x@&Z!}Z~fa!}Z7b!x@}^!}ZyeO3g00IaS2f!u,xa!u,hfbQ!tnT!te;BQ1Qfi!$4F32gO1p+01`O!#S{$DQ2g!$4F&!#H^%iO2S2hQ1Vfi!#H^%iO2Q!$1A$!uX[fY!uPL!uG@hf_!uG3j!uG%_!uG,j!uG2hO2Q1Vfh!$4S6_!sB%_!$4P%Q1j!#jH&!u_QfP!uWC!uN@gf^fU!uN1k!uN%^!uN,k!uN2g!u2%g!uN7^!sB%^Q!$8$5U!sB%U!s^+i!uj'!ulKfG!ud:!u[@ff]fTfK!u[/l!u[%]!u[,l!u[2f!t{%f!u[7]!sB%]!u[7T!sB%T!s^7K!sB%K!sB+h!uw,!uyCf>!uq1!uh@ef\fSfJfA!uh,m!uh%\!uh,m!uh2e!tl%e!u07\!sB%\!uh7S!sB%S!s^7J!sB%J!sB7A!sB%A!sz+g!v+/!v-;f5!u~$!uu@df[fRfIf@f7!uu'n!uu%[!uu,n!uu2d!t]%d!ty7[!sB%[!uu7R!sB%R!s^7I!sB%I!sB7@!sB%@!sz+^!uu?fp!um-!ud1cfZfQfHf?f6fq!ud%o!ud%Z!ud,o!ud2c!tL%c!th7Z!sB%Z!ud7Q!sB%Q!s^7H!sB%H!sB7?!sB%?!sz/!$DE&]!uo1!us,fhg00J;S2p!ug0bfYfPfGf>f5fpfhO8S2q!ug%YO3S2r!uj'qO1S2s!tU0bO2S2tQ1Vfb!tF$S2uO2S2v!sK0YO2S2wQ1VfY!#U1%xO2S2y!sK0PO2S2zQ1VfP!sp&{O2S2|!sK0GO2S2}Q1VfG!sK&~O2S30!sK0>O2S31Q1Vf>!t=%32O2S33Q1dO2S34O2S35O2S36O2S37O2S38O2g00JVS39Q17ft!v:$8!#Z0$K4S3:Q16f0Q!s-$Q2`!#[<%ZO2O1!s;%fq!sC'!#[Y&Q!sC,!s;,H!s;/!sm'?!sm-i!sX36!sC$1@Q16O1S3!$7G$3<O3S3=O3S3>!s7%?O3O3!za&i291l!x_$9Q!uF%r!uF+!t5&uQ!uI+!s`/!s[0n!s[;s!ui1f0Q!tT%!so;l!soKo!sw,=!#h5+!sy7j!sySm!t%,<!#i:-!t'7f!t'[k!s-&i!t;,;O!#jS1!t?0p+01W!xZ,!zS$@O1f0O!y5-!{5$AO1f9O!y--GO2S3BO1fB!s</PO2S3CO1fK!sh/YO2S3DO1fT!sR/bO2S3EO1f]O6!~m-?g00KQS3Fg00LiS3GQ3EO1Q1?Q!s9$NAS3HQ3D!s9-OYS3IQ1<fpO2S3J!s>%Q3GQ3C!sL'!s4$B!s4,HQ3A!s4,!sc$hO2S3K!sU-@!{^%3F!$[D4!#4K'eQ2reQ2pQ2sQ38Q2pQ1N!~g$!s+%!#ol+fpO!#tP$S3L!sG-!sS:h!sS+M!sG'NO2S3!s'$OO2S3!w/$QO2S3RO2S3SO2g00Q1S3T!tS&3SQ!s2%3LQ3Rp+01K!s@'QQ!sL,P!s2-O!sX'MQ3Nfz!uD'NQ3TQ3TO4!s$1Q1D!vK+g00QMS3UfbO1!w'0UfY!s8/!wb/UfP!sA/!s8$G!se4>!s8/!wd/Uf5!sA%!wh;eQ2s!wa%vQ37!s/$tQ2ug00RhS3V!w60fO2S3W!#sT%8Q1Pg00SOS3XQ3WO1S3!$X3$5O1S3ZO3S3[g00SoS3\!si$P!sr%O1Q3X!se%O1!s?$9g00TT!s9%Q3Xf1!sI$f0O1!t6&9!$az$g00U1!s1$2O3i2:1y!}U$:i2;1x!s1$;S3]Q3WQ3Yg00UTS3^!sy$YO2Q1=Q3ZQ!s7&ZO2S3_O<fvO4S3`Q3[Q!ua2iO2S3a!#{s%!tg&Q3aO1S3b!u\$4O1S3cO3S3dQ!uW?3]Q3aQ3b!tI'b!zr$Q3c!s7'cO2S3eO<f{O4S3fQ3d!tZ3lO2S3g!tZ3gO1S3hQ!tR%i!tRDgQ3h!tA'h!tR,eO<p+01AO4S3jQ3i!tJ3oO2S3k!xa-!tJ$kO1S3lQ!xT%m!tJDkQ3l!tJ'l!wR,_!tJ%FO4S3nQ3m!tJ3rO2S3o!tJ3oO1S3p!tJ&q!tJDoQ3p!tJ'p!tJ4KO4S3rQ3q!tJ3uO2S3s!w:3sO1S3t!w:&u!tJDsQ3t!tJ't!w:4PO4S3vQ3u!tJ3xO2S3w!tJ3wO1S3x!tJ&y!tJDwQ3x!tJ'x!tJ4UO4S3zQ3y!tJ3{O2S3{!w:3{O1S3|!w:&}!tJD{Q3|!tJ'|!w:4ZO4S3~Q3}!tJ2p+01aO2S40Q1>!tM/40O1S41!$eb02g00Un!$f$%!$oI'42O3S43!tpC40Q41!tp&41O2Q1>Q42!s7'2O2!tx%`O4S44Q43g00VSS45!xp%46!#F@$!xC$S47Q45!we%48!s?'xO2S49!s?${O1S4:!s?'|O2S4;Q45!w6&~O2S4<O1S4=!sI'XQ4<O1O2S4>!sN+p+01fO2S4?O1S4@!sQ-?!sQ%A!sQ0CO2S4BO1S4C!sQ-B!sQ%DQ46Q47Q48Q49Q4:Q4;g00W8S4EQ1YQ1`O2S4FQ1VQ1UQ1YO2S4G!sl&1`O2!s?'aO2pB1000S4H!s/'I!sN'!s\$JQ1Ng00W`S4K!t$%f1O3pB0000i2<2HapB012<S4LQ!sS$!sd'!t%+pB1!sF$MQ!tj&\O2S4NQ!t_,\!t_,]!t_,O!s/'P!t#&!tO&\!tO,!tI'Q!tI1]!tI3Rf1Q3^g00XDg00Xj!uU'O2Q4GeS4SO1S4TQ4Of4Q!s3%UQ4Hp-!#f[$@g00YKS4VO1Q10Q4VO1g00Z7Q1Pf!wS$Wg00ZUS4X!zZ$g00[3S4Yg00[WS4Z!s;'\BS4[g00\aS4\Q4\g00]AS4]g00]aS4^Q!sQ&Q4[Q!sG$Q!sB$^ES4_!sB;iS4`!#=Y$_TS4a!t}$UO2g00`7g00`!{r$13O2S4bO4g00aAS4cO7S4dg00aa!s~7f3O6S4eO7g00bES4fQ4\O1Q4dO8g00bg!sZ,]O2S4gg00cIf0f2!w%%d;S4hg00d[S4iO2Q18Q!s6$e;f0f!w8$iO3dg00eg!t}%f1O3O4S4ji2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!$o7$@i2A4__!$oE%AS4k!x+'EQ2Mf1O2Q2U!y'-@!s+$AS4lf0Q1Vf{!yL$f{fwO3i2B7__arith!t8$Bi2C7__sat11!s7$Ci2D6!s7$9!s6$Di2E!s6%8!s6$E!s<'F!s]&0!s7$F!sc'G5cstr7!s5$Gi2H!s5$6!s5$Hi2I!s5$5!s5$Ii2J!s5$4!s5$Ji2K!s5$3!s5$Ki2L!s5$2!s5$Li2M!s5$!tt%Mi2N!s5$!tL%Ni2O4cstr!s4$Oi2P2L!t}%P!s+SQ!#BL%!#@v$!#?X$!#>:$!#<t$!#;V$!#:8$~Q3}Q44Q43!#4`4Q4=Q4>Q4@Q4AQ4CQ!#5+6Q4FQ4IQ4LQ4MQ4NQ4PQ4QQ4RQ!}f$Q!}_1Q!}Z/Q4WQ!}I&Q4Y!{P7Q!}'9Q4eQ!}%9Q!||$Q4bg00fFS4mg00fmS4n!s<$!}5%YO2S4oQ2RO3O4Q!|{%pO7Q!|V+pO8Q4gQ4j!vk$=!s+$>!s+$?!{1%!{%'q!{%+f1Q2NO2Q2V!{%7rf0!#Z+%{!{%'!su$B!s+$C!s+$D!s+$E!s2-F!sD-G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!yNTO4Q2pQ2yQ36!s/$wQ2x!yb~!ybXQ4kQ!~s'rQ1aO2frfn!vp~!vp`!}@~!}@~!}@oQ4mQ!}6&oQ11Q1ZO1!}0-s!}0/s!}0Kt!}00^O2Q2b!}07u!}0+r!y>~!y>f!}0&|Q35!s/$zQ2{!}0~!}0a2ifife!}%~!}%~!}%~!}%:Q4qQ4rf0Q2h!vU~!vUd!z@%30Q3!zI%}Q2~!#8J~!#8Jb`!#D?$`f\!zG~!zG~!zG~!zGC!#5h$`!v\~!v\f!zN&3Q1d!s/$1Q32!zN~!zNdW!#?r$WfS!zN~!zN~!zN~!zN<tQ!#=8,W!v\~!v\f!zN%1bQ1c!zE~!zEdN!#5m$NfJ!#5m~!#5m~!#5m~!#5mEN!v\~!v\f!#uP2!s$3i2Q3E!%Im%Qi2R3R!s3&R!#r2$n200100001012!s/$00i2S1H!sK$S!s+$2!sQ+1!sQ,12;!sQ$T1e!tX$Ti2U3E!%Jq%Ui2V3R!s3&V!t8=!t3-3!t3=!t-'W3E!%Kk%Wi2X3R!s3&X!t-H4!t-EY3E!%Le%Yi2Z3R!s3&Z!t-H5!t-E[3E!%M_%[i2\3R!s3&\!t-H6!t-E]3E!%NY%]i2^3R!s3&^!t-H7!t-E_2c!#^B$_i2`2!#^?%`i2a2c!s2%ai2b2!#^H%bi2c2c!s2%ci2d2!#^Q%di2e2c!s2%ei2f2!#^Z%fi2g2c!s2%gi2h2!#^c%hi2i2c!s2%ii2j2!#^l%ji2k2c!s2%ki2l2!#^u%li2m2c!s2%mi2n2_!{1%ni2o2L7!s2$o!ub'1!v0:i2p2L6!s2$p!sR+1!sR;q2L5!s2$q!sREr2L4!s2$r!sREs2L!$/2$s!sREt2L!$9~$t!sREu2L!#eM$u!sREv2L!s2%v!sR=i2w2W!#5R$wi2x2E!#5|$xi2y1L!sc$yi2z2bs!s2$zo").
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition LXW (m : mem) : Prop := lx_statics m /\ zl_statics m /\ stderr_wfile0 m.
Definition lxw_addr (a : Z) : Prop := lxs_addr a \/ zls_addr a \/ stderr_addr a.

Lemma lxw_addr_range : forall a, lxw_addr a -> 0x30000 <= a < 0x63000 /\ ~ ralloc_static a.
Proof.
  intros a H. unfold lxw_addr, lxs_addr, zls_addr, stderr_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
    RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, LX_GOT_STDERR, LX_STDERR_PTR, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia.
Qed.

Lemma LXW_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, lxw_addr a -> P a) -> LXW m -> LXW m'.
Proof.
  intros P m m' AG HP (A1 & A2 & A3). split; [| split].
  - eapply lx_statics_agree; [exact AG| | exact A1]. intros a Ha. apply HP. left. exact Ha.
  - eapply zl_statics_agree; [exact AG| | exact A2]. intros a Ha. apply HP. right; left. exact Ha.
  - eapply stderr_wfile0_agree; [exact AG| | exact A3]. intros a Ha. apply HP. right; right. exact Ha.
Qed.


Lemma LXW_heap : forall LB SP m m', rheap_pres LB SP m m' -> LXW m -> LXW m'.
Proof.
  intros LB SP m m' HP. apply (LXW_agree _ _ _ (agree_of_heap_pres _ _ _ _ HP)).
  intros a Ha. destruct (lxw_addr_range a Ha) as [R NS]. right; left. split; [lia| exact NS].
Qed.



Lemma lx_pres_of_munch : forall LB' SP X W m m',
  munch W m m' -> wmono usegs m m' -> (forall a, lx_client LB' SP X a -> outside W a) -> lx_pres LB' SP X m m'.
Proof. intros LB' SP X W m m' MU WM HW. eapply agree_on_mono; [exact (agree_on_of_munch _ _ _ MU WM)| exact HW]. Qed.

Lemma lx_env_munch_gen : forall W m m' s OW LB (sp sp' tp : word) B lo errv canary,
  RHEAP_frame_stmt ->
  lx_env m s OW LB sp tp B lo errv canary -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  stk usegs m' lo (bv_unsigned sp') -> bv_unsigned sp' <= B ->
  Forall (rclient_write_ok (OW ++ LB)) W ->
  (forall a, B <= a \/ (0x30000 <= a < 0x63000 /\ ~ stderr_addr a /\ ~ (ZH_STATICS <= a < ZH_STATICS + 16)) -> outside W a) ->
  stderr_wfile0 m' ->
  lx_env m' s OW LB sp' tp B lo errv canary.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zh_kit ()) [] "#%|Dp%1p%2p%3p%4p%5p'2g0000S10g00gPO1g000PS11g0013S12g001QS13Q!s%1g0026S14O1O1S15O1S16O1S17!s7%8O1S19O1S1:g00heQ11Q12Q16!sE%;O1S1<pB1!tI$=Q1=g00iGQ!tT$jaS1>O1Q10Q!s-%:!s%%g00?QS1?Q1?!s7+lBp,4CE__p,4RN__O2g00mdS1@!s>1f<f:f9f8f7f5f4f3f2f1O<g00=CS1Ag00o?S1!sr2f;g00K4S1CQ1>f:f9O3f=O5Q1Ag010bS1Df=O1!s5%2AS1E!s5,3`S1F!s5,5CS1Gf=f2O2!s7%6]S1H!t<2=f5O4!sE$0AJS1Ig018AS1JQ19f8O2S1Kf5!sf&0BDS1Lf5g00B`S1Mg00C=S1N!wa$!wY&OQ1Ng00UnS1PQ!s%0!sG&QO1!s$%S1RO2S1S!tk'8kS1Tg01:@S1Uf=f4Q1K!th$Q!tc$;WS1V!u2&O1f4!s]$!sA%=8S1W!s8&g01>TS1XQ1Uf=g01?mS1YQ!uE%6O2S1Zg01@J!yg'P!s/14!tk'!ts,[!xJ$6SS1\g00KQS1]g00NAS1^f3!zv$73S1_Q1]O1O3!vi'2[S1`Q1:f6g00QMS1ag01@hS1bO1O3g01BGS1c!ts$O2!s$;g01C^S1df?f>f=!s]$E5S1eQ1Uf?f>O3Q!si%?O2Q1TQ1Uf@f8!ub&;O2S1fO4Q1I!s8&<O2S1gf:!s~$FLS1hg01Fm!{=$?O2S1ig01GMS1j!w+&Q!z@%@f?O3O2fDO3Q1?g01I;S1kQ1If=f0!wL&A!t5$NQ!}f4!s%CP!w:-S1lO1S1m!wJ3!wT/n!tA%Lf0!t=L!z<%!t%$oO1S1p!t-?qO2O2S1r!y`%IUS1sg01InS1tf0O1O1Q1s!z6+KKS1u!t_-YQ1u!te$7O1S1vO2S1w!x8$1!s|%x!wA$LjS1yfGf1O2!#48$i201apB1120Q1FfDO1Q!#3N3EfDfCfBf@!xz%f<f;O!#4w%!s+Mf0Q!#3s3=!xT&<f;O3f?O5!uT$Df@O1!s0$E!s0+F!s0+Gf@!~r&Q!#3U3@f8!}k'Q1ff8!sM&Lf8Q!~I&!zi+7Q!z_%!sR%!~:-7!~:'Q1W!s3+!~0$@Q!~'+9O2Q1[O2Q1\Q1]Q1^f6O1Q!}?1Q!}:%9Q1aQ!}0%!|@&@!}'=!uv&A!uv+!s0'F!s0+GfAf6!uv:Af9!uJ,g!tt%!uv$9!uv2Af8Q1g!uv88!uv/8!uv/A!uv,:!uv47!uv;:!uv4A!ut=d!y~$AO3Q!#3o$CfB!s]+CO!#3o&Df<!tV&?O2S1z!#3o-@O2S1{f>O2Q1hQ1iQ!#3X2DfCO3O2fHO3Q1?Q!#3S$A!|W%xO2Q1yfK!|,,!|$,H!|$7IfHfGfF!|-&Af@f?!|$YDfC!xb+D!xb+!s0'GfD!x;+!xb3Df<!x6,zf<!xb+<!xb2Df;Q!vJ%!xb4;!xb/;!xb/D!xb,=!xb4:!xb;=!xb4D!xb=!uj$E!uj+!s0'GfE!y}%!uj6Ef=!u>,{!th%!uj$=!uj2Ef<Q1{!uj8<!uj/<!uj/E!uj,>!uj4;!uj;>!uj4E!uh;d!yJ$E!{L+GfF!s[+GO!{L'Hf@!tT&CO2S1|!{L/DO2S1}fBO!{L;HfG!{L$L!{L/E!{L0O!{L7L!{L7MfLfKfJ!{R&E!|Q$!{LXEfG!xV+H!xV+H!x/+!xV3Hf@!x&,|f@!xV+@!xV2Hf?Q!v@%!xV4?!xV/?!xV/H!xV,A!xV4>!xV;A!xV4H!xV;!u^$I!u^+I!ye%!u^6IfA!u2,}!t\%!u^$A!u^2If@Q1}!u^8@!u^/@!u^/I!u^,B!u^4?!u^;B!u^4I!u\9d!y2$I!{4+KfJ!sY+KO!{4'LfD!tR&GO2S1~!{4/HO2S20fFO!{4;LfK!{4$P!{4/I!{40S!{47P!{47QfPfOfN!{:&I!|9$!{4XFfK!xJ+L!w{+!xJ3LfD!wv,~fD!xJ+D!xJ2LfCQ!v6%!xJ4C!xJ/C!xJ/L!xJ,E!xJ4B!xJ;E!xJ4LO!{$;GfM!yM%!uR6MfE!t~+20!tP%!uR$E!uR2MfDQ20!uR8D!uR/D!uR/M!uR,F!uR4C!uR;F!uR4M!uP7d!xr$M!zt+OfN!sW+OO!zt'PfH!tP&KO2S21!zt/LO2S22fJO!zt;PfO!zt$T!zt/M!zt0W!zt7T!zt7UfTfSfR!zz&M!{y$!ztXGfO!w,+!x>3PfH!x>,1fH!x>+H!x>2PfGQ!v+%!x>4G!x>/G!x>/P!x>,I!x>4F!x>;I!x>4P!zh:!uD3QfI!uD,2!tB%!uD$I!uD2QfHQ22!uD8H!uD/H!uD/Q!uD,J!uD4G!uD;J!uD4Q!zZ7SfRfQ!zZ+SfR!sU+!u/$!u+$TfL!tN&OO2S23!zZ/PO2S24fNO!zZ;TfS!zZ$X!zZ/Q!zZ0[!zZ7X!zZ7YfXfWfV!z`&Q!{_$!zZX!x03Sf!#Y{'Q23fL!x0+L!x02TfKQ23!x08K!x0/K!x0/T!x0,M!x04J!x0;M!x04T!zL8IQ24!s~%!u$$M!u$2UfLQ24!u$8L!u$/L!u$/U!u$,N!u$4K!u$;N!u$4U!z05WfVfU!z0+WfV!sS+WO!z0'XfP!tL&SO2S25!z0/TO2S26fRO!z0;XfW!z0$\!z0/U!z00_!z07\!z07]f\f[fZ!z6&U!{5$!z0X!u5'RO2S27!#8H$!wv$P!wv2XfOQ!uh%!wv4O!wv/O!wv/X!wv,Q!wv4N!wv;Q!wv4X!yv6LfQ!tq2YfPQ26!tq8P!tq/P!tq/YQ1YQ27!tj2O!tj;R!tj4Y!y`3[fZfY!y`+[fZ!sQ+[!y`+\fT!v6&WO2S28!y`/XO2S29fV!y`<\f[!y`$`!y`/Y!y`0c!y`7`!y`7af`f_f^!yf&Y!ze$!y`XLfS!wV2\fSQ28!wV8S!wV/S!wV/\!yI,U!yI4R!w];U!w]4\!yG4!tb$]fTQ29!tb8T!tb/T!tb/]!tb,V!tb4S!tb;V!tb4]!y?1_f^f]!y?+_f^!sO+_!y?+`fX!tH&[O2!y</\O2fZ!y9<`f_!y9$d!y9/]!y90g!y97d!y97efdfcfb!y?&]!z>$!y9X!uH$_fV!u9&ZO2S2:!wR8W!wR/W!wR/`!wR,Y!wR4V!wR;Y!wR4`!y42!tN1X!tN/X!tN/aQ1YQ2:!tG2W!tG;Z!tG4a!xq/cfbfa!xq+cfb!sM+c!xq+df\!ug&_!xq1`O2f^!xq<dfc!xq$h!xq/a!xq0k!xq7h!xq7ifhfgff!xw&a!yv$!#9fZ!w,-Z!w,/[!w,/d!xU,]!xU4Z!w4;]!w44d!xS3Wf\!t6/e!t6,^!t64[!t6;^!t64e!xB,gfffe!xB+gff!sK+g!xB+hf`!tD&c!xB1dO2S2;fb!xE<hfg!xE$l!xE/e!xE0o!xE7l!xE7mflfkfj!xK&!~F$!xE\W!v_%!vw'h!vw,a!vw4^!vw;a!vw4h!x,-!t#$i!t#,b!t#4_!t#;b!t#4i!wv'kfjfi!wv+kfj!sI+k!wv+lfd!tB&g!wv1hO2ff!ws<lfk!ws$p!ws/i!ws0s!ws7p!ws7qfpfofn!wy&!}H$!wsY!ve$kQ1YQ2;!v^2a!v^;e!v^4l!w]+!sG$f!sG4m!v}%ofnfm!v}+ofn!sG+o!v}+pfh!vn&k!v}1lO2fj!v}<pfo!v}$t!v}/m!v}0w!v}7t!v}7uftfsfr!w'&!|$$!v}Y!v,$h!v,4p!v,%rfq!x}%!v,$rfq!sG+r!v,+sfk!uv&n!v,1oO2!vu%!v,8sfr!v,$w!v,/p!v,0z!v,7wO1g01NCfzfyfxf7f6O5g01Of!sl$yf{f0O2pB0120fyfx!t+&rQ1sQ1tf!#}R$2<!#}2'Q1u!$-s$Lf2Q!#|r&S2=f6f3g01Q@Q1Ifvf3!yT&!sY%n!s6%Lf3Q!#~E%2>!sB$!t2$3!t2%?!t20!sW,!t2+@O2S2AO2g00J;S2BQ2>Q2Af2Q2BQ2?Q2@f1f0O4O4O3O2i212Hz!uN$1i222Hs!s2$2i232Ha!s2$3!ul%!uf&2<Q2=Q1yp+01@f3!vg-!s+/120Q2B!#~&4y!wl&xfwO3S2Cfz!#~,'zO!#uQ&!s0'F!s0+GfzfpO2S2D!s5$!#Ux2zfsO4S2E!v5'!y=$uO2S2FfsO2S2G!s@$LfsQ1SO2S2H!s6$!y}$zfrQ2FO4S2I!se'!#=2,rO2S2J!s?'W!s6%K!s6$X!sd$!#7-+tO!#7-$S2L!#3Q+q!#3Q-S2MO4S2N!se$!|/$t!|/,S2O!{i&zO2S2PO2S2QO2S2RO2S2!u+$TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2fofyQ2Cf{fzf|fkf9f8f4O9!wU$!w+%2[g01QZ!{?&}!{?,S2\!s]$1!$04$S<f0O1f2f1g00W8S2]Q1OQ1!t_$^Q1Lg00AfS2_Q1OO2S2`Q1IQ2_!sG$Q1L!s1$S!y6'S2a!s/'b!sN'!s\$cg00>[S2dg00W`S2e!t2%f1O3pB0!yd$0123S2fQ2cQ2d!sc'S!}y03S2g!tu$UTS2hg00XDg00Xj!t6'O2Q2`eS2iO1S2jQ2a!us$_g00YKS2kO1Q10Q2kO1g00Z7Q1?f1O2S2lg00ZUS2mQ1?!sB$[3S2ng00[WS2o!s;'\BS2pg00\aS2qQ2qg00]AS2rg01TVS2sQ!sQ&Q2pQ!sG$Q2rg00]aS2t!sB:^ES2u!sB;iS2v!wh$0_TS2w!uA$N!$386!s/5!$4H%S2xO1S2yO1S2z!$3I32{O2S2|g00`7S2}g00`^!t3$4O2S2~O4g00aAS30O7Q!tt9Q!to$Q2~g00fFS31g01U:S32!s<$|Q!u',6O1S33O2S34O3O4Q30O7S35O7Q!v:9!t?B!v'8!u}-2y!uZ&36!ui037O2S38Q2}Q2~!tU&!uRCQ31Q!uH%38Q!u509O7O7g00bES3:Q2qO1!uD_nO2!tfT!sa&qO2!s[&O7S3;O8g00bg!sd,rO2S3<g00cIf0f2Q!|I$d;S3=g00d[S3>O2Q1`Q!s6$e;f0f2O2Q3>O3dg00eg!t?$_f1O3O4S3?i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!~@$7Q!#=D%A!~@${!$:3/2{Q33O2O2S3!#{$+37!sJ037!sJ+A!#LZ-nf1!sL%1!#<C&3B!#3@,7f0f5f4O2S3Ci287__arith!tp$8i297__sat65!s7$9i2:!s7&4!s7$:!s=%Q3BeQ2^Q2bQ2fQ2gQ2jQ2ap-0!s%%!#3s$Q!#3n-Q2lQ!#3]%Q2n!x>9!#3?7Q!#3:;aaS3D!sB7f3O6S3EQ!|e?!s`:4O6S3FQ!{8%S3GQ!{6&g01U]S3H!tpN!}pTP!#4l,!s8/!$A4;S3IO2S3J!|<0S3K!uS;5O6S3LO7O6O8Q3<Q3?!zw%!zk%!zb%!zZ%i2;4__p!zh%;i2<4__p!#;{$<i2=4__p!#A\$=!xb1kQ1Af1Q!zs&f2Q!zY%S3M!{&'If1O2S3Nf4O2g01VAS3O!#B&37!s+$;!s+$<!s+$=!#bK$5!{_$I!vV43Q!$Kk+!v8%PO2S3QO2!|G&5O2S3R!|x&!s3$S!{l$!ul%8!{<%!{H02<!{Hu!yf,Q!ya~!v72P!s>77!vJ/TO!ys8UO2S3V!ys2WQ!yXI!yP%!yH%!y@6!y#,U!y#%Xf4O2Q!xzUUQ1vO2S3YO2Q3RQ!xED!#Jj-!#5~+!#Jj&3ZeO4!#I{-fgO6Q2B!#Ht&2Z!sd$:!sj%g01V^!#G4%0O2S3[!#D7$3[g01X>!{`%\Q1`Q1<f}f1O1Q3:Q1;O1S3]O3S3^!#NS0!t$0Y^Q!sv0[<!sv%_Q!s]3XQ1Uf{g01\ZS3`!#HZ'Q1aQ2_O1!#H`/3aO4O2Q1Ef{O1fcQ1:Q!tp'!#LO$!ts$]O3!th63_!sO,A!sO:!tZ$~Q3`Q!t8'!sa4B!sa>!tR$!sd'Q1E!s6$O1f0!sk3D!skBC!sk,:!#N{%F!vn$S3b!sl,F!sl+S3cg01^7Q19f!#<:+2_!xL&!w@$d!wT&dg01^jQ19!$P3$f=!sK&3O2S3ef0f2O3!#La&!t5$Gg01_SS3fQ3eO1S3gO1p+01HQ3g!#V%$s!sR%g01`eS3h!u:&!sF$3!tm$O1!sK+Q!sF/f!tI&4!z|%i!sU+!v4%O2!tV0HQ3i!tI%I!s0$!tI-!s|,!sA$!tD>I!tD,5O2S3j!sn$!tD/!t?,If5!v~&f!s<-J!sh$ZO1S3k!t]%KQ3k!t]:L!t=,7O2!t:-!sR<K!t_4g01abS3l!$a?$FKS3mQ19Q1KO2!y5$!tg'Mf0!t^%Nf0O1O3i2>1b!~f$>f1f8g01b>f8O1O6!sZ,Lf8!sZ%M!s@$3g01cd!sv+9!sv'9!u~$f0f7O6i2?2E'pB212?i2@2_H!t2$@!s+$?f1f0O2n20110!s#$12!s/&i2A2a0!s^$Ai2B2Ra!s2$Bi2C1E!sc$Ci2D2Po!s2$D!#4o$!|G$bQ3c!{\/2!|J3!#Wk0!~r$3c!~a9!s>1S3n!}',D!}''S3o!vy%3\f2f1f;!x0&1O2S3p!#<E4!#D^Y!#;rk!#;i02x!#;V8q!#K^\!t>4!#NM2rO2S3s!#<T'tO7!#>h+;!#<ZB!t1$!#<<$q!#JA+!sz%uO2Q!#Iv2Q3j!#Iw$v!#;m<!#Jj%Q3p!#5L%p!#Jl'w!#AO;!x6p3EQ3tO7S3x!#AkY3KQ3FO7O6S3y!#@=O!uB,Af1Q3uO2S3zQ1AQ3Nf3!#@4,S3{!#@7:f0!vS$jQ3QO2S3|!wc%Q3jO2S3}!wG%4!wD=sQ1tQ3p!y2%~!w6r!vo]W!vo'40!voY!ve&X!ve141!veEYO2S42Q!vZI!#Cg%!z{0!#Ci&43eO4f8!#6e$O3!#Cs-Q2BQ3nQ3o!#5A$!#4i%!#4_~!#4_D3s!#3zf!$r3,!#^>544O2S45!#4+&46!#4+Zr!#4++!sz%7!#4+3Q!#3{=!#3`~!#3`146O7S48!u],!#3$^47O2S49Q!~m@!~b&r!~b%4:!{-C!~Ut!ud-!}u[49Q!}b@42Q!uOE!}7%4!}77g01dBS4;!uW$yp+01G!#ks+p+0!#J/$!#?M%f:f1!z:-`!#^[0`g00SOS4<g01ebS4=Q3a!{U$2O2O2f;f1g00Rh!#32&!#>O?!s;0oO1S4>!|R3!|\/!#jj$4@!#Pj%YQ4?Q4<g0044S4AQ!s%'g004S!s\,BO1S4CO2S4DO2S4!$Ul%!sl11NQ15O1S4FO2S4GO2O2S4Hg01g>Q4@Q4E!sV3?f0i2E1x!v`$EQ4FO1S4IO2S4JO2g01gg!s^$@Q2hp-0Q4@O2Q1`!s1%Q4@O3eO3g00So!w/$?Q1L!sz$!su&!s4$!#pI$hM!tF$!xA$1i2F1y!sJ$F!sP%f1f1Q2h!#m}%Q4DQ4Jg01hk!s}'!s%/Y!t10!s19Y!sS&!sz$g01iQ!tX+j4Q1Y!tX&4O2i2G1m!s]$Gi2H1n!s1$H!wY$!se&Q4?O2Q4CQ4Ig01jXg0035S4K!ta,4<Q4<!tY:4K!sl'<f0O1!zk&EQ4BQ4F!sA'FO2O<OBO<O6f0O4S4LQ4H!#G,~!#G,H4?O2S4M!#[$04N!#lvL4M!sp'!zO$O!#m%'!#97Y4?f0O2S4P!#9:%!{H$!#F=3f6f4O2!#3f:i2I3H!#M=%IQ3BeQ!w4:!#9Ou4NQ3EO7S4Q!#B@ZF!#q;MJ!wC&3PO2!#qC+4R!#C$$S!#:oZQ4P!#4o$TQ1Af3!#3V$3QO2S4U!#C</V!#C<>IQ3I!$|`$Lf6!x8$S4W!x$$!#8h;!wy&2<!wyx!wZ~!wZ-V!#B\&v!wZ0X!wZ%Y!#<eY!wP0YO2S4Z!wP0[!wPBU!wP$!wFJ!#d23O8O4O4i2J2TR!sJ$J!#`$%CO1ei2K3MRP!sP$Ki2L2N!#5X$!#8[%n2101!#Wn3M1!#XA$Mi2N2N!#m|$N!sW+!#XG3Q2B!$/C&2Y!$1N%DQ2Xg01k=Q!$'J%p!$'L&l^!$'L&!#6`ks!#6wk45!#|aY45!#|a/4\!#~pl!$%i1!#t2,4>O1S4]!#@y<^O2S4_!#971`!uLN_!uL/!#9-V!#|/&44!#D-/44!#{c&4a!#fM'4^!#9U$b!sM,^!sM$S4c!#DF$!#Ks3C!|;;!#{H>!y|~!y|+3EQ!xr?4`!#TY$7S4d!#Y5\!#9B$!#9?Y!#xZ%!wF'4bf!w%$S4e!#YA$Q!#9E/!#UX?f5Q4cO2!xV&5O2f5f4O4S4f!we<!#we=!#96Y!vf\WQ!#8N$!#8KY!vM%XQ!#8B/!vM;Q!v1>!#u34[O7Q2BQ2EQ2Wg01n8!$>f0!#6Y&s!#N#%Iftf0!wC$1g01oXQ1If!#vD%AQ3BQ1AQ2<Q3ZO2O2f0O3!#G3%!$AF-!#u3$202S4g!}g1g!}g&O2!#7ao!#gJk!#Ov6!#5q>hO2S4i!#5q1j!#5qMi!#5q0!#GwXh!#5H$k!w-,h!#5H%l!#5F~!#5FG!#4h9j!#Gj%m!#WU+!#FJ]k!#FJ$nQ!#F,E5!zN%5Q4lO2S4o!#3l$!v0<!#3it!ui-!#DYZnQ!#D<E5O2Q!uUD!#354WO:Q2BQ2GQ2Vf5!s1$HQ2UfO!s1$IQ2Tf6!s1$JQ2SfG!s1$KQ2RfC!s1$NQ2QQ4;!#3\%Q2LQ2Mf1f?!zm,1YQ2F!$J3$4p!~}1pQ4<Q4=!$JH+rO!$Vs-1!#Zx&Q3lQ1:fv!$&%'Q1YQ3[!s{&q!$Pr,YQ4q!s{3t!s{1S4rO1S4s!t%%i2O2tp!v&$Of0!$KP&f=O6!t8,1JQ1!%KB+!$LO%4t!$,A,YQ4t!tE3s!uB>?!sz&!#zR%!$F67!#CE&!$1@94u!st$!w,-f0!th&v!$Ro,YQ4v!th3u!th9i2P1!$Rc$Pf0Q4ug021W!s-$0VSQ4!wb$IQ2_Q4sO2!|31!$M&$NQ18O1S4wO2Q!$Lw'!s4$!$Lw%MQ1O!s7$S4x!$M&'4y!s/%!$LH%!$Lj$4w!$Lj2!$Lg/!se,!{k$3Q2jQ4yf4Q2iO1Q2a!}^3g0236!}R&!}e'!#9;[2_!#y&%!#Xt$uO2S4z!#IrG4zQ31g00fm!#:1,OO2Q19!#8c/!#3%8!xW&2_!tB$Q1LQ4u!v$$O2f!#Xi$8i2Q!$Bx%7!s7$Q!~a5i2R!sI&6!s7$!#Od$Qi2S4cstr!s4$SO2!{f/4u!yo&{!|x1{Q!|T'f4f3!#p_~!#p_C!#<L$z!vr'[O2O3S4|!#=@1}!#=@M|Q!#^9e{!#=@$~!#5I+{!#_=$50O!#^D77!#^D>Q2>!#=E~!#=E,}!#=E$51!#=Eg~f1O2S52!#=EF7!yw%7Q50O2S53!v0$!#=E=?!v0r!ui/!#=EY52!#=EF7O2Q!uUE@e!sD&3!s+'!#Za-Q2BQ2OQ2Pf;f7O4!s$;!$iX4!$f]$w!$i`'qfpO<ei2T3IMG!t8$Ti2U2A!s2%Ui2V4SEW'!tF$Vi2W3OUT!s3$Wi2X3WOK!s3$Xi2Y4SPB!sN%Yi2Z3ST!s3%Zi2[3MI!s3%[i2\2WM!s2$\i2]2MU!s2$]i2^2MI!s2$^i2_2T!#\q$_!$5U'!#\e$1!#\4+!sF$Mi2`3ERR!s3$`!sSEa3LOG!s3$a!$6W1!sS6b3LOC!s3$b!sSEc2S!v6%c!sREd3B6!x8%d!sSEe3SPB!s3$e!sSEf3AUX!s3$f!sSEg3SS!w,%g!sSEh3SEW!s3$h!sSEi3ZLS!s3$i!sSEj3LX!sS%j!sSEk2H!u%%k!sREl6HFRAM!$;R$li2m6canar!#ty$mi2n4errv!s4$ni2o2l!$;p$oi2p1!w8%!#DL%i2q3sp!{$%qi2r2s!s?%ri2s2L!sQ%si2t2O!v@%ti2u1!$m_$ui2v2m!sa%!t9%Gi2w1!sN%wo").
Qed.

Lemma lx_env_munch_se : forall W m m' s OW LB (sp sp' tp : word) B lo errv canary,
  RHEAP_frame_stmt ->
  lx_env m s OW LB sp tp B lo errv canary -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  stk usegs m' lo (bv_unsigned sp') -> bv_unsigned sp' <= B ->
  Forall (rclient_write_ok (OW ++ LB)) W ->
  (forall a, B <= a \/ (0x30000 <= a < 0x63000 /\ ~ stderr_addr a) -> outside W a) ->
  stderr_wfile0 m' ->
  lx_env m' s OW LB sp' tp B lo errv canary.
Proof.
  intros W m m' s OW LB sp sp' tp B lo errv canary HFRAME ENV MU WM MI' ST' SPB' WOK OUT SEW'.
  eapply lx_env_munch_gen; try eassumption.
  - intros a [Ha|(Ha & Hs & _)]; apply OUT; [left; exact Ha| right; split; assumption].
Qed.

Lemma lx_env_munch : forall W m m' s OW LB (sp sp' tp : word) B lo errv canary,
  RHEAP_frame_stmt ->
  lx_env m s OW LB sp tp B lo errv canary -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  stk usegs m' lo (bv_unsigned sp') -> bv_unsigned sp' <= B ->
  Forall (rclient_write_ok (OW ++ LB)) W ->
  (forall a, B <= a \/ 0x30000 <= a < 0x63000 -> outside W a) ->
  lx_env m' s OW LB sp' tp B lo errv canary.
Proof.
  intros W m m' s OW LB sp sp' tp B lo errv canary HFRAME ENV MU WM MI' ST' SPB' WOK OUT.
  eapply lx_env_munch_se; try eassumption.
  - intros a [Ha|[Ha _]]; apply OUT; [left| right]; exact Ha.
  - destruct ENV as (_ & _ & _ & SEW & _). eapply stderr_wfile0_agree; [exact (agree_on_of_munch _ _ _ MU WM)| | exact SEW].
    intros a Ha. apply OUT. right. unfold stderr_addr in Ha. lia.
Qed.

Lemma u8arr_agree : forall (P : Z -> Prop) m m' A bs, agree_on P m m' -> u8arr usegs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> P a) -> u8arr usegs m' A bs.
Proof.
  intros P m m' A bs AG [Hb Hw] HP. split; [eapply bytes_at_agree; eassumption| eapply wr_at_agree; eassumption].
Qed.

Lemma to_bytes_len0 : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma bytes_at_inj : forall m a (l1 l2 : list byte), bytes_at usegs m a l1 -> bytes_at usegs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) L. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi), <- (H2 i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i) Hi), (proj2 (nth_error_None l2 i) ltac:(lia)). reflexivity.
Qed.

Lemma ssp_canary : forall m s LB (c : word), ssp_cells m c -> RHEAP s LB m -> c = rr_guard.
Proof.
  intros m s LB c [_ H1] HP. destruct (RHEAP_ssp _ _ _ HP) as [_ H2].
  apply rw_cells_bytes_at in H1, H2. cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  pose proof (bytes_at_inj _ _ _ _ H1 H2 ltac:(rewrite !Mem.length_le8; reflexivity)) as E.
  apply (f_equal le_bytes_to_word) in E. rewrite !Mem.le_bytes_to_word_le8 in E. exact E.
Qed.

Lemma lx_env_heap : forall m m' s s' OW OW' LB (sp tp : word) B lo errv errv' canary,
  lx_env m s OW LB sp tp B lo errv canary -> rheap_pres LB (bv_unsigned sp) m m' -> RHEAP s' (OW' ++ LB) m' ->
  mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) -> rw_cells usegs m' (errno_addr tp) [C4 errv'] -> rauxv_ok m' B ->
  lx_env m' s' OW' LB sp tp B lo errv' canary.
Proof.
  intros m m' s s' OW OW' LB sp tp B lo errv errv' canary (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) PRES HP' MI' ST' ERR' AUX'.
  destruct (LXW_heap _ _ _ _ PRES (conj LXS (conj ZLS SEW))) as (LXS' & ZLS' & SEW').
  unfold lx_env. split; [exact HP'|]. split; [exact LXS'|]. split; [exact ZLS'|]. split; [exact SEW'|].
  split; [rewrite (ssp_canary _ _ _ _ SSP HP); exact (RHEAP_ssp _ _ _ HP')|].
  repeat (split; [assumption|]). assumption.
Qed.

Lemma payload_ok_agree : forall (P : Z -> Prop) m m' LB D d, agree_on P m m' -> payload_ok m LB D d ->
  (forall a, D <= a < D + zlength d -> P a) -> payload_ok m' LB D d.
Proof.
  intros P m m' LB D d AG (PB & PF & PD & PD2 & PD3 & PIN) HP. split; [| repeat (split; [assumption|]); assumption].
  eapply bytes_at_agree; [exact AG| exact PB|]. intros a Ha. rewrite to_bytes_len0 in Ha. apply HP. unfold zlength. lia.
Qed.

Lemma payload_ok_mono : forall m LB LB' D d, payload_ok m LB D d -> (forall b, In b LB -> In b LB') -> payload_ok m LB' D d.
Proof.
  intros m LB LB' D d (PB & PF & PD & PD2 & PD3 & PIN) HL. repeat (split; [assumption|]).
  destruct PIN as [E|(b & Hb & Hr)]; [left; exact E| right; exists b; split; [apply HL; exact Hb| exact Hr]].
Qed.

Lemma lx_env_blocks : forall m s OW LB OW' LB' (sp tp : word) B lo errv canary,
  lx_env m s OW LB sp tp B lo errv canary -> RHEAP s (OW' ++ LB') m -> lx_env m s OW' LB' sp tp B lo errv canary.
Proof.
  intros m s OW LB OW' LB' sp tp B lo errv canary (_ & REST) HP. split; [exact HP| exact REST].
Qed.

Lemma lx_pres_sub : forall LB SP X LB' SP' X' m m', lx_pres LB SP X m m' ->
  (forall a, lx_client LB' SP' X' a -> lx_client LB SP X a) -> lx_pres LB' SP' X' m m'.
Proof. intros LB SP X LB' SP' X' m m' H HC a Ha Hc. apply H; [exact Ha| apply HC; exact Hc]. Qed.

Lemma lx_env_sp : forall m s OW LB (sp sp' tp : word) B lo errv canary,
  lx_env m s OW LB sp tp B lo errv canary -> stk usegs m lo (bv_unsigned sp') -> bv_unsigned sp' <= B ->
  lx_env m s OW LB sp' tp B lo errv canary.
Proof.
  intros m s OW LB sp sp' tp B lo errv canary (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) ST' SPB'.
  unfold lx_env. repeat (split; [assumption|]). assumption.
Qed.

Lemma heap_sep : forall s L1 L2 m b1 b2, RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  RHEAP s (L1 ++ L2) m -> In b1 L1 -> In b2 L2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros s L1 L2 m b1 b2 HND HBD HP H1 H2.
  apply (HBD _ _ _ _ _ HP); [apply in_or_app; left; exact H1| apply in_or_app; right; exact H2|].
  pose proof (HND _ _ _ HP) as ND. rewrite map_app in ND.
  intros E. revert ND. apply (in_map blk_id) in H1, H2. rewrite E in H1. clear - H1 H2.
  induction (map blk_id L1) as [|x l IH]; [contradiction|]. cbn [app]. intros ND. inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH H1 ND')].
Qed.

Lemma blocks_write_ok : forall (LBz LB : list block),
  Forall (rclient_write_ok (LBz ++ LB)) (map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz).
Proof.
  intros LBz LB. apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as (b & <- & Hb).
  right; right. exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
Qed.
End WithCeiling0.

Section BindR.
  Import ITree.Exc.
  Lemma impl_bind_assoc_r : forall {A B C} (t : itree node A) (g : A -> itree node B) (f : B -> itree node C) Q ms,
    impl usegs (at_node usegs) (ITree.bind node (ITree.bind node t g) f) Q ms ->
    impl usegs (at_node usegs) (ITree.bind node t (fun x => ITree.bind node (g x) f)) Q ms.
  Proof.
    intros A B C t. induction t as [r|n k IH|k IH]; intros g f Q ms H; cbn [ITree.bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
    - cbn in H |- *. destruct H as [bs H]. exists bs. apply IH. exact H.   (* gzio: Pick *)
  Qed.

  Context {St : Type}.
  Lemma implM_bind_assoc_r : forall {A B C} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C) s Q ms,
    implM usegs (Monad.mbind (Monad.mbind m g) f) s Q ms ->
    implM usegs (Monad.mbind m (fun a => Monad.mbind (g a) f)) s Q ms.
  Proof.
    intros A B C m g f s Q ms H. unfold implM, Monad.mbind, ebind in *.
    apply impl_bind_assoc_r in H. eapply MonadX.impl_bind_cong; [| exact H].
    intros [|[a s']] ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.

  Lemma implM_bind2 : forall {A B C} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C) s Q1 Q ms,
    implM usegs (Monad.mbind m g) s Q1 ms ->
    (forall b s' ms', Q1 b s' ms' -> implM usegs (f b) s' Q ms') ->
    implM usegs (Monad.mbind m (fun a => Monad.mbind (g a) f)) s Q ms.
  Proof. intros A B C m g f s Q1 Q ms H1 H2. apply implM_bind_assoc_r. eapply implM_bind; eassumption. Qed.
End BindR.


Lemma to_bytes_norm8 : forall l, to_bytes (norm8 l) = to_bytes l.
Proof.
  induction l as [|b l IH]; [reflexivity|]. cbn [norm8 map to_bytes] in *. unfold to_bytes in *. cbn [map]. f_equal; [| exact IH].
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_mod. lia.
Qed.

Lemma to_bytes_zrepeat0 : forall n, to_bytes (zrepeat 0 n) = MallocRep.zeros (Z.to_nat n).
Proof. intros n. unfold to_bytes, zrepeat, MallocRep.zeros, MallocRep.b8. apply map_repeat. Qed.

Lemma to_bytes_len : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
