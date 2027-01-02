(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_vfprintf_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 4 of its 395 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core F_printf_snsink F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_pieces Printf_stdio_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_vfprintf_stdout () := KReplay.lz_vm "##jTI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!tT=Z00C56Stdlib6ZArith6BinInt1Z6moduloC!u]@8bv_swrap!sMA;bv_unsigned!t?<3pow!vP>Z02I!u^72eq!u<>3sub!sC=add!u/AD!u/-_in_range!tU83and!tV>2le!uR@1!s`>t!trA:bv_!wr$us!xw86!xw%!t/<7di!sg$!sc83not!v^=mul!sC=div!sC<=mod_pos_bou!ti>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!uc19Datatypes4list02I4!sl&9micr!sp$:ZM!s1';!tv%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!z6@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B1I!sFA!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!sI8!st13Op2!y9?!us$!sF=6option!xW8!tZ23!sIE!#>[G!umF5!sIE4!v8I5!wyF5!sqI3!z?<8B!sq&!sH6!~4-CZ!sT$Checker_soundK!#?#:!~4>bool!#CQ-!sF81!tZA=!tZ0!sR6!}~&4f!|i5!ts%5False00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1UAF_vfprintf_stdout=mod_128_of_32!t7l:P!t3%lib:swrap32_eq!#@a@7Z_to_bv!tSj3Lib6MStateA!#CT'lit_wrap!t2n3Mem4sx32!yd=prod00I!#3#B!xVk4Spec5Stdio9so_activ!#F>82ex!tDl3Lib4Step8rw_cells!t#n5Image5useg!s}k1U6Layout:file!u$p!wG$6Prelim7zlength!xJu6so_buf!t#u8so_first!zNylbf_n!#Ja<4landI!yQnCells4cell00K!s~y5!#M]+5Lists7ListDef6!vf$nC!~Y<!y3{8to_byte!};pFrame5munch!s}uwmonoI!vf;Forall!#6C3!#4u%or00!w&<3snd!sC=fst!#>_73a!#F0$!#6491!uwtB!#65&_transpor!}6k1U?F_!#>4&nsinkD!vm%_disjoint_from!#[[<of_natC!|Js:!ue%size!#AT5;ZifyClasses;rew_iff_rev!sQB5mkrel!#^[8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#>Z;3nat!#D/m>!xw+iface?sink_frame_stmtI!#8?utdout_s!u<o4Exit;!t$&fi!#_L-!#Hw7!#WN<!#By$1!#3\74True!#Rr7!x-/9and_morph!sOB8or!sNH6eq_iff!#MkE6!sJF3!sJF!#4zt=!#3_/".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM usegs c s Q ms) | _ => idtac end.

Lemma land_mod_low : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma land_sub_mask : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32 : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof.
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma sx32_mod128 : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_vfprintf_stdout ()) [] "##y+p%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1S14!s2%5O1S16O1S17O1g002;S18g002YS19g0037S1:g003WQ10Q15!sK$4>S1;Q17f0O2S1<O2S1=g004hS1>g005ES1?!tG$!t?&@Q1?Q16O1O2S1AO2Q!t%$5cS1BQ19Q1:f0Q!sX&!tY$CO1S1DO2Q1:Q!t7%!s`$EQ1DO2S1FO3i201zpB0120Q18!sv%6=S1GQ!t|$6ZS1HQ1<!s|'!s%hCO1!s$QS1IO1S1JO2!tV'!s6$KO1S1LO2Q!s@%9Q!u|'!v#&!v?$!ut$FO3!uZ%g0077!w7&g007jS1Mg008ES1Ng008aS1OQ1<!sC$9?S1PQ1<g009[Q17O1O2!s?$:D!t5+Q1EQ1>Q!w_&5!sI%!tC&!t^0Q!vp$Q1H!wN&2!u,+!u7,!w%n!s%;K!w3E!s$CS1QO2S1R!yZ&Sf0!v{-:`S1T!ue1E!u^4Q!vA&g00;AS1U!vF'DQ1OO3S1VO1S1W!s<'RQ1Hg00;ZS1XQ1Dg00<7S1YQ!tP&O2Q1SO2O3pB1!}v%<TS1Z!sE'Q1PQ1O!tz&[Q1MQ1N!s7$!w[73!w[6!uc$\!sg&]!sw&]!tI&!tB+=;S1^Q!sN&!sI$!uC$2S1_!tB$!s7%!tB74!tB;`!tB&aO2!u&$a!sw$!tB/bS1bQ!sN&Q1V!vO'Y!t465!t4;c!sd&O!v_->HS1dQ!sA+V!{-?6!t#;e!sd&e!t#'!tg$e!|&,!st77!st9!s[,!yr%!sR$8!sM+!sC$W!tt-!sF$9!sF&S1f!t/$X!wI$YQ1f!yN+:!s3,!tt,Z!s;'Q!yF6!t$$:!t$+g!wj&hO!xc%h!y-0Q1^Q!sI&Q!xv6!sr$;!sr+i!sr&jO!x^%j!x^0Q1bQ!sI&!xY4!so$<!so+k!xA3Q1dQ!s<+!x<2!sb$=!sb+l!sL&l!w|0l!w|3!s\$>O!wG0!wd%!s@$?!s@+!~:+L!~:&mO1S1n!s<'!sT$@O2S1o!wj'L!t@$o!sf$O!wj%!s3'!wj0!s;%!~='!u3$p!wu1!t'$AO2S1q!sG&r!sW&r!sw&!wm-q!su,L!}p&s!wx'L!su,BO2S1t!su&uO!wp%u!wp5!sI%Q1m!wp-!sg$CO2S1v!sD&!wh1v!sZ3!tC'!y,$w!sD&w!w`0!s<'!sT-E!wC+!wX%!|p1FO!|p:!wp+Q!wp&xO1!s9'!si1G!si4S1y!x,'Q!te$y!s{$O!x,%!s3'!x,0!s;%!x,'!s1$!x&/!t@1H!t@6z!#3n%{!sl&{!t4&!xB-z!t2,!uK$2!x?'Q!t26I!t26|!t2&}O!xW%}!xW5!sI%Q1x!xW-!t#1J!t#6~!s\&!xo1~!sr3!ts4K!sr520!s\%20!y//!s<'!sl8LO!xr:!yG%!sM'M!sM1!}k+!sF'N!tQ+1!}s021!sX$O!xl$!s3+!xl/!s;&Q!}h3!t$'O!t$+!#4F%23O!x6$23!st&!xT,!sI&Q!}e3!sr'P!sr+4!sr&5O!x<$25!x<4!sI&!}m1!so'Q!so+6!sL&!x+0!s<+!}u/!sb'R!sb+7!sL%27!wt0!s<&!s\2SO!wG09!s%Dg00>nS28g00?NS29g00@:S2:g00@fS2;!sI%AOS2<!s1%B!#Ih%BY!#K%$2S2=g00C7S2>!s@%C`S2?Q!s%:g00D?S2@O1O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO2S2IO3S2JQ!t]$Q!tX$Q2=Q!t?$Q2GO2S2KO3S2L!sH'!s?%FO2S2M!s:1CO2S2N!sp:?Q!tg$2S2OO3!s;'@O2S2PO3!s$'g00D^S2QQ!v;'EJ!s-%F3!vq$DO2Q2PO3S2R!tI1?Q2H!t+%S!s?'I!s/'!u0+M!ti:DO2S2TO3!sy1BO2!s1'AO2S2U!tu,!ty&F\S2V!|h$28Q29Q2:!tJ4K!tA4M!t6,!s:+N!s:,OQ!v-/Q!v%'Q!ug,!s\+S!s\,J!t>4!u/%EO2!s7'T!s/'N!si-!uJ2O3Q!uG%g00GHQ29O1!ua&Gh!s4$g00HHS2W!sf$!s+,g00HfS2XQ19f8O2f4g00IDS2YQ19O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!sD0;O2f7!sj/O!tC$b!s6$g00J@S2Zg00JdS2[!s;'KOS2\g00KnS2]Q2]g00LNS2^Q2ZQ!sL&Q2\Q!sB$Q2^g00LnS2_!sB:MRS2`!sB:N6S2a!v8%NaS2bQ19!#5E%cg00ODS2dQ!s<&OO2S2e!u5$OkS2fO7O6S2gg00PKS2hQ2]O1Q!t79Q!t2'PmS2i!s1%QPS2j!s1%R3S2k!#3P'l!t?'JO2S2mO3Q2dQ!s\'RXS2n!v|$cQ!se$Q2kQ2kQ1!#X;'2oO1O2O3!sE,13!t#%pO3O4Q!u/$8Q!u#+!vp8!s=<!w&8!ul@!uD'QO2S2q!uB$e!tU'6Q!vVJS!{y%pQ!v-0Q!v%&q!ub&11Q!ut213O2S2r!uofg!tyHQ2l!tl4!wo'14!tg/1Q!xa'!wb$s!tqf!tf@eg00S^S2t!wV'DO2S2u!tC&S2v!tD'g00TES2w!t2ZTiS2x!u[,!{;'y!t7&!shByQ2tQ!td+!zg~!zg8u!z\2S2z!xdJs!xd4u!}U1!xW&O3Q2y!xYf!wt+Q!woYQ!wj,2O2S2{!weI{!wel!vwKr!vw=o!vm%{!vm8!u=CdQ!zQ+O8!s$/g00UP!sc,^O2g00V2f0f!s/$dg00W>S2|g00W^S2}O2Q1BQ!s6$X>f0f2O2Q2}O3dg00X!w$%Of1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#av$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>Q1!#G{Cmg00YIS2~!#H}$S30!#Lv'f3!#Hm%!#Lk%f;O2f9!#LY-xQ!s^'!#SQ'f:!s[0Q!s[$5!s[-!t/'f5!t#,:O2f8!t#/!#]0+!#`i$Pf5!#\i1V!tI+S3!#Tw%f:!sx'Df;O2S32f6!s{:6!s{%6!s{1!so132f7!se/!s@$7f8!s8'!s+J124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$!zi$f9f1f@fGf?fNf8!#MT%UO2fFfMf7f>fEfKfLfRfSOBi2?7__arith!z^$?i2@2r3!s2$@i2A2q!s2%Ai2B3H2!s3%Bi2C3H22!s3$Ci2D3H21!s3$Di2E3H20!s3$Ei2F3H19!s3$Fi2G2r!sY%Gi2H2q!s2%Hi2I3H18!s3$Ii2J3H17!s3$Ji2K3H16!s3$Ki2L3H15!s3$Li2M3H14!s3$Mi2N2r!tM%Ni2O2q!s2%Oi2P3H1!u$%Pi2Q3H1!tA%Qi2R3H1!sM%Ri2S3H1!u$%Si2T2H!u#%Ti2U2r!s>%Ui2V2q!s2%Vi2W2H!t~%Wi2X2H!t}%Xi2Y2H!t|%Yi2Z2H!t{%Zi2[2H!tz%[i2\1r!s1$\i2]1q!s1$]i2^2H!tw%^i2_2H!tv%_i2`2H!tu%`i2a2H!tP%ai2b1H!s1$bQ1Fg00YfQ1EO1O6i2c1R!s@$cQ1=g00[OQ1<O1O6!xu%g00\nQ17Q1=!#K-%]TQ1=!sG%!#_M/g00_8f0O1O!#cX&:Q1<!{g%3ei2d1wpB012do").
Qed.
Lemma land_low7 : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_low; lia. Qed.

Lemma flags_noerr_nowr : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.
Lemma flags_noerr_104 : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 104 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 104) with 72.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. exact H.
Qed.
Lemma flags_olderr_72 : forall (flags2 flags : word), Z.land (bv_unsigned flags2) 104 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32)) 72 = 0.
Proof.
  intros flags2 flags H. rewrite Z.land_lor_distr_l. rewrite <- (Z.land_assoc _ 32 72). change (Z.land 32 72) with 0. rewrite Z.land_0_r, Z.lor_0_r.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.

Section StdoutSinkProofs.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Let SINK := SINK_stdout (St:=St) get_so.

  Lemma stdout_sink_frame : sink_frame_stmt RSTDOUT RSTDOUT_BUF 1024 SINK.
  Proof using get_so.
    ltac2:(KReplay.run1z (kr_t_F_vfprintf_stdout ()) [] "#%'up%1p%2p%3p'2g00GhS10g00`Lg002YS11Q11O2S12O1g0000S13g000SS14g0011S15Q!s%1g001VS16O1O1O1S17!s/'8O1S19O1S1:g00`lQ13Q14Q!sG%S1;O1pB1!t1$<Q1<p,2Stp,4SINKf2f0O2g007jS1=g005cS1>g00W>S1?g00aNS1@p,6get_sof!t?$g00W^S1AO3g00bjS1BQ1:!s%$!s//0Q1;O1S1CQ1C!s7$!s/%=g00cDS1Dg00d]S1Ef7g005ES1F!u_/R3S1G!s4$G!s='G!s%15!s>-!v1$S1H!v/'I!s/%!s$7S1Jg00f4S1Kf3g006ZS1LQ!tK-!t$1!s55!t&>O1S1M!sr48!sE/NO2S1OQ1LQ1Mg00gOS1PQ11g00hjS1Q!w0,5!sV%RO2S1SO2Q1MQ1?!sP%jCS1T!sP2!tD4!vC+!vO8!s++!yc+U!tt/VO!uR8W!t41G!v@4!s^:Xn010!s#$20000!uB$N!sr$6O1f2!uO+k^S1Y!uO7UO1S1Z!s1$G!s%~!y^'[!u=7!s$KS1\!ue01f1O;O4Q1=Q1>!u^%m:S1]g004>S1^Q19f3O2!vy4H!sy/_!}[$8aS1`O3S1a!st$DQ1Ef7!y_%>nS1bg00mXS1cg00o0S1dg00C`S1eQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00D?O1!s$~!s$~!s$~!s$~!s$~!s$&S1f!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1g!#lZ%GHS1hQ1cO1O3S1i!#bz+Cg010HS1jQ1;g010gS1kQ11Q1RO2f0O3g011GS1lQ1RO1O3g008ES1mQ1SQ1NO2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3O2g012bS1nf5f4f3!tJ$49S1oQ1Ef5f4!s7$5PS1pQ12Q12g0161S1qQ1mg016K!u,$1f0O3S1rQ1JO2Q1mQ1LQ1J!#e@35Q!#fp0S1sO2S1tg016h!so/u!uT%42iv!tu$4S1vf7O3Q!tT'Q!tO$Q1rQ1M!t@&OQ!s]%!sW'wf8O3!#q4&7f6O2!#qR$!s+5f0!w[$?Q!#q7-3O1O1Q1AO3Q!#q,8!#p}2!#gM%:!uo$Kf3Q!#n<&Q1P!uR$!#n2,8!ut%xO2S1y!#n2,Q!#n,-!sK$Q1WQ!#lEHQ!#l@-!sb&ZQ!#jB=a!u'0MQ!z_0Q!zZ$Q!zU&x!zU%Q1lQ1xO1O3!w8$y!zK0!z?'!z7'!z/'!y~'!veQ;!veG9!ve%zO2S1{!ve;9!ve^9!veQ;!veBz!ve-z!ve+{!veNQ1nf9f8!{r%!}Y$9f8!{~,vf;!s3,wf<!{g,;f:!{gA!w]I=!w]G;!w]%|O2S1}!w];;!w]^;!w]Q=!w]B|!w]-|!w]+}!w]H!vTH>!vT&4!vT?<!vT%~O2S20!vT;<!vT^<!vTF>!s[$]Q!#v+$4O2Q1_O2Q1`O3!uE0!vn@~!vn-~!vn'20!vnFQ1nf=f<!{+%!{E$=f<!{E/?!{E/@!{E,?f>!{EG!wf:@!wf&6!wf?>!wf$21O2S!xg%!wf7>!wf^>!wfT6!wf9@!wfA21!wf,21!wf+2!wf@!v]?A!v]&7!v]??!v]%3O2S24!v];?!v]J3!v]6?!v]T7!v]9A!v]B3!v]-3!v]+4!v]>Q1nfAf@!z|%!{=$Af@!{=/C!{=/D!{=,CfB!{=A!wU7C!wU&9!wU?A!wU%5O2S26!wU;A!wUJ5!wU6A!wUT9!wU9C!wUB5!wU-5!wU+6!wU8!vL6D!vL&:!vL?B!vL%7O2S28!vL;B!vLJ6!vL6B!vL<2!vL::!vL9D!vLB7!vL-7!vL+8!vL6Q1nfEfD!zZ%!zs$EfD!zs/G!zs/H!zs,GfF!zsD!t}'F!wD&<!wD?D!wD%9O2S2:!wD;D!wDJ8!wD6D!wD<4!wD:<!wD9F!wDB9!wD-9!wD+:!wD0!st,G!v;&=!v;?E!v;%;O2S2<!v;;E!v;J9!v;6E!v;<5!v;:=!v;9G!t;$bQ1cQ1dQ1gf1O2Q!#R~'!vR<;O2f1!vR&;!vR+<!vR-Q1nfIfH!zO%!zh$IfH!zh/K!zh/L!zh,KfJ!zhA!u-$I!wM&?!wM?GO1O1O!#>V;G!wGJ;!wG6G!wG<7!wG:@!wG9J!wG34!wGG!u\/H!z'%=O2f4!wY&=!#GW'!v2$2!xk$N!{30!tk1A!tk9K!tk35!tkSI!tk%>O2f5!tk&>!tk2>!tk-Q1nfMfL!y3%!yL$MfL!yL/O!yL/P!yL,OfNO!#VJB!uf-C!uf9N!uf38!ufSL!uf%?O2!#Oi$lQ2?!uf2?!uf0!tI'O!tI39!tISM!tI%@O2f9!tI&@!tI2@!tI+Q1nfQfP!vn%!w/$QfP!w//S!w//T!w/,SfR!}UFQ!uD3;!uDSP!uD%AO2!#K3$lQ2A!uD2A!uD-!suCQ!su%BO2f=!su&B!su2B!su&Q1nfUfT!ux%!v9$UfT!v9/W!v9/X!v9,WfV!zBD!tp=S!tp%CO2!#Ei$lQ2C!tp1!sT/T!#51$!u#+X!tL$!u#'X!tr/vfZ!u#/[O3g017ES2D!t`$!#_H0Y!#5-$!#_HS^!#W&F]!uY%EO2S2FO!#7<9]O!#Nl\]O!#F^Da!u'0!#>X?E!#>X,E!#;+'F!#[aMS2GO2fUg017`S2HQ1:Q2GfQQ!s1%!vqA]!vq&T!vq?\!vq%IO2S2J!vq;\!vq^\O!#JQRTO!#6Z7]!w3BI!w3-I!w3+J!w3FfM!vn$!ve:\!ve&S!ve?[!ve%KO2S2L!ve;[!veJO!ve6[!veTS!ve9\!veBK!ve-K!ve+L!ve>fI!v]-!t5'[!vT&R!vT?Z!vT%MO2S2N!vT;Z!vTJN!vT6Z!vT<J!vT:R!vT9[!vTBM!vT-M!vT+N!vT6fEQ2D!s|&Z!vC&Q!vC?Y!vC%OO2S2P!vC;Y!vCJM!vC6Y!vC<IO;S2Q!vF8Q!vF/S2R!vI,Z!tA$!#=Q,EO!#=Q,S2SO4S2T!vf:OO2fE!vf&O!sV%U!vi$P!vi$S2VO2S2WO2S2XO2g018:S2Y!{>$f[!vn%2QfAf3f2g019^S2Z!}w&sQ1Jg01;LS2[g01;lS2\Q2!#=m%]f1Q1hg00?NS2^O1Q10Q2^O1g00IDS2_Q1!$eO$IbS2`!s3'MRS2ag00JdS2b!s;'KOS2cg00KnS2dQ2dg00LNS2eg00N6S2f!$\q$NaS2g!vn$JO2S2hg00TiS2iQ2hO4g00OkS2jO7g00UPQ!t'&Q2eO2S2kg00V2f0f2g00VdS2l!xA$AO2!#<|$g00X>f0f2O2Q1AO3dg00Xj!t:$`f1O3O4S2mi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q1m!vb$JO2f0i287__arith!sD$8g01=HS2nQ!#xq'2[Q1fO1S2oO2S2pQ1tO!#wu$t!s1$S2qg01>3S2r!tf$1!sB$1f0i291x!|5$9!s9%!vL$1>XQ1mf1f0O2O1i2:1y!sJ$:!sP%S2sQ!t2$g01?6S2t!sz'!s%/L!t-$!t%'!s19L!sS&2l!tE%?\!tP+@?Q1L!tP&4O2i2;1m!s]$;i2<1n!s1$<S2u!vD%!sh%!#{}$2oQ1sg01@cS2vg01AHS2w!tg,2[!vK$!t_82w!so&2[f0O!#:L&9S2xQ1fQ1s!t5'sO2O<S2yOB!w#%!s>'tO2O<Q1hQ!{8/Q!{3&Q!{-&Q2a!yw,cQ!zr$Q2eQ!zh'PmS2z!tS$hQ!zq&sO2S2{O3S2|Q2iQ2|O4Q2jO7Q2kQ2m!yi%!y]%!yT&2qf0!yA%O4!y;-]O2!ts$eQ!yR&`Q2o!y?&`!t5&}Q!y:3!y5,2s!sN$`!uf'`O2S2~!w8%Q2y!urb!ud'`O2S30!u_${!u_D}!u_2`!u\$eO9O:Q2DQ2RQ2Xf=!s1$TQ2WQ!#4i/MQ2Sf9f3f2Q!#4d$!#7`$M!y;$\Q2!#IW$31f0!uOhMO2S32Q2iQ32!uOC1m!t\$MO2!uW'Q!~N,!to$1gO1S33O2S34Q1OO!$'E'OO2S35!x5A!sY$Q!}p_2u!to%!xz'MO2Q33Q1NQ2vQ!}#LxQ1g!sZ$!sk%N!|g$36OB!u@%!s>'O!|gdQ!|b%32!wS'NO2S37O3S38!wX$8!wXC35!|b5MQ31O2!tn$!|b-33!|b,!t5$9!|bH~!v^&36!ubc!|L%37!uID9!|L431!|L/UQ2Vf5f4O!s$4i2=2D!#5v$=i2>2D1!s2$>i2?2WM!s2$?i2@2MU!s2$@i2A3LEN!s3$Ai2B3PFX!s3$B!#83$n20!#A@$1012!#AI%i2C1H!sK$Ci2D3BUF!s3$D!sX'11!sX3!sS'E2FL!s2$E!t++!sR<F2FC!s2$F!s~C!s+$0!sx7129!sL11!sLH2!sLH3!sLCi2G3ACT!s3$G!ugEH2st!s2$Hi2I2m'!s2$I!s+$;i2J1W!s1$Jg01Agp,2StQ1!#cy$N!#Y,%O5eo").
Qed.

  Lemma file_cells_flags_byte : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
    rw_cells usegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
    rw_cells usegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
  Proof using .
    intros until tail. intros FC. unfold file_cells in FC.
    apply (proj1 (rw_cells_app usegs m A [_] _)) in FC. destruct FC as [F0 _].
    pose proof (rw_cells_recast m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                  ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
    apply (proj1 (rw_cells_app usegs m A [_] _)) in F1. exact (proj1 F1).
  Qed.

  Lemma stdout_sink_flags : sink_flags_stmt RSTDOUT SINK.
  Proof using get_so.
    unfold sink_flags_stmt. intros m st (ACT & flags & mode & tail & bufbytes & FC & FL & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. eapply land_sub_mask; [|exact FL]. reflexivity.
  Qed.

  Lemma topok_none : topok_stmt TOPOK_none.
  Proof using . unfold topok_stmt, TOPOK_none. intros. exact I. Qed.
End StdoutSinkProofs.

Lemma implM_upd_l {St B} : forall (f : St -> St) (k : unit -> M St B) s Q ms,
  Monad.implM usegs (k tt) (f s) Q ms -> Monad.implM usegs (mbind (mupd f) k) s Q ms.
Proof. intros. exact H. Qed.

Section Stdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall x so, get_so (set_so so x) = so.
  Hypothesis SS : forall x so so', set_so so' (set_so so x) = set_so so' x.
  Hypothesis FWX : fwritex_stdout_stmt.

  Let OUT := OUT_stdout get_so set_so.
  Let SINK := SINK_stdout (St:=St) get_so.

  Definition vfprintf_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.

  Definition vfprintf_stdout_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stdout_file m (get_so st) ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDOUT RSTDOUT_BUF 1024 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk usegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM usegs (stdout_towrite get_so set_so ;;; outsk OUT ps (mret tt)) st
        (vfprintf_stdout_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x2a450) fc None m (seg_rom usegs)).

  Theorem vfprintf_stdout_proof : vfprintf_stdout_stmt.
  Proof using FWX GS SS.
    unfold vfprintf_stdout_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & PFX & BLEN & INACT). unfold file_cells in FC.
    pose proof (rw_CB_length _ _ _ _ BUF) as LBB.

    unfold stdout_towrite, upd_so. apply implM_upd_l.
    apply (printf_model_outs usegs OUT (OUTFP_stdout (St:=St)) fmt args ps r (fun _ => mret tt) _ _ _ PP).
    ienter.
    carve_frame 368%nat ST.

    apply (rw_cells_split_CB usegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 12 zs. do 14 zs.

    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | unfold fmt_ok; left; lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit. zs. zs. zs.
    destruct (so_active (get_so st)) eqn:ACT.
    -
      if_lit. cbv beta iota in FC.
      zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try (unfold fmt_ok; left; lia). all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS, ACT. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode, tail, bufbytes.
          split; [unfold file_cells; exact FC|]. split; [exact FL'|]. split; [exact BUF|]. split; [exact PFX | exact BLEN].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells usegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
    -
      if_lit. cbv beta iota in FC. zs. zs. zs.
      pose proof towrite_proof as TW. unfold towrite_stmt in TW.
      eapply evt_cut.
      { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
        rewrite unsigned_lit; [apply flags_noerr_nowr; exact FL72|].
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      cbv beta. intros ms' P. clear TW.
      destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
      rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
      fix_ret.
      zs. if_lit. zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try (unfold fmt_ok; left; lia). all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, bufbytes.
          change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
          split; [exact FCt|]. split; [exact FL'|]. split; [exact BUF|]. split; [reflexivity | lia].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells usegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
  Qed.
End Stdout.

Lemma stdout_file_stk : forall m m' so lo hi, stdout_file m so -> munch [(lo, hi)] m m' -> wmono usegs m m' -> 405504 <= lo -> stdout_file m' so.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_vfprintf_stdout ()) [] "#%<>p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g00`lQ10Q11Q!sG%S19O1pB1!t4$:Q1:g01COg002YS1;Q1;g01DmS1<f4f2O2g00bjS1=Q18!s%$!s/,g00GhS1>Q19O1S1?Q1?!sE$?Q1?g007jS1@g00cDS1Ag00d]S1Bf9g005ES1C!u?/R3S1D!s4$D!s='D!s%12!s>-!ui$!ua'EO1S1F!s8,!s$1S1Gg00f4S1Hf3g00W>S1I!uY$0aNS1Jf7O1g006ZS1KQ!tb-!t?1!s55E!t?;!tC%L!sr46!sE/MO2S1Ng008aS1On010!s#$20100Q!tn$Q!ti%Q1KQ1Lg00gOS1P!u-%hjS1Qf7O1O2S1RO2Q!sh00!sh4L!sG:g00jCS1S!sL%C!u\4D!s/-D!uw4!s+%!wP&S1T!uU/UO!v38V!t41D!vy4!s^:W!u43LQ1M!sr$3O1f2!uD+k^S1X!uD+TO1S1Y!s1$D!s%~!}6'Z!u27!s$KS1[!uZ01f1O;O4Q!|M$5cS1\!uX%m:S1]g004>S1^Q17f3O2!vs44!s~/_!y6$O3S1`Q1@Q1AQ1Bf9!yj%>nS1ag00mXS1bg00o0S1cg00C`S1dQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00D?O1!s$~!s$~!s$~!s$~!s$~!s$&S1e!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1ff0O2g00GHS1gQ1bO1O3S1hO4Q1@Q1\Q1?g010HS1iQ19g010gS1jQ1;Q!#hq&f0O3g011GS1k!s;'1O3!#ca$8ES1lQ1RQ1MO2!su$I!#i,%g01FGS1mO3!s=$>Q1;O1Q1Qf8O1Q1g!s5$O3!#o'$O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3g012bS1nQ1ag00`L!uB$;O2S1og01FgS1p!s9%f3f2O4!tZ$oO1S1qO3f6f5!ud$49S1rQ1Bf7f6O3Q1l!#mq9!s%5F!wS?sf5O2Q1<f8f7O2!us%!s+/f0!#qW1Q!#qJ0!#g$+;Q1GQ1Hf3!#mB+9O1Q1NQ!#nM<9!#nM&Q1P!xP&9!#nC$t!#nC?9!#nC>Q1S!sG%VQ!#lVHQ1X!sW%YQ!#jS;Q!#ic-;!sn$!zp/Q!zk$Q!zf+9!zf'Q!za%9!za+!x$$t!z\2!tL$!zW5:!zW?!zK'!zC'!z;'!wsH<!ws&4!vr,:!wsC:!ws5:!ws%u!ws@:!wsC:!wsS:!wsD\!sP$]Q!#o9$4O2Q!#nu'!u{0!x5B:!x52:!x51u!x52:!x59;!x5UQ1nQ1aQ1oQ!~z+7f6O4Q!~r$:f9O3Q!~m%;f:!~m&sf9!~%%<f;!~%A!y':>!y'&6!x&,<!y'C<!y'5<!y'%v!y'@<!y'C<!y'S<!y'R6!y'9>!y'D<!y'2<!y'1v!y'2<!y'9=!y'O!w|??!w|&7!v{,=!w|C=!w|5=!w|%w!w|@=!w|C=!w|H!#8q'X!sW%!w|N7!w|9?!w|D=!w|2=!w|1w!w|2=!w|9>!w|M!}y6;f:!}y'>f=!}y+?f>!}y+=!}y%@f?!}y;!xr7A!xr&9!wq,?!xrC?!xr5?!xr%x!xr@?!xrC?!xrH5!xr,?!xrR9!xr9A!xrD?!xr2?!xr1x!xr2?!xr9@!xrG!wk6B!wk&:!vj,@!wkC@!wk5@!wk%y!wk@@!wkC@!wkH!#8X'X!sW%!wk62!wk::!wk9B!wkD@!wk2@!wk1y!wk2@!wk9A!wkE!}W6?f>!}W'BfA!}W+CfB!}W+A!}W%DfC!}W>!ud'D!xa&<!w`,B!xaCB!xa5B!xa%z!xa@B!xaCB!xaH8!xa,B!xa:4!xa:<!xa9D!xaDB!xa2B!xa1z!xa2B!xa9C!xa?!t],E!wZ&=!vY,C!wZCC!wZ5C!wZ%{!wZ@C!wZCC!wZH!#7}'X!sW%!wZ65!wZ:=!wZ9E!t0$aQ1bQ1cQ1ff1O2Q!#T<'!wq>!um$f1!wq+C!wq1{!wq2C!wq9D!wq=!}L6CfB!}L'FfE!}L+GfF!}L+E!}L%HfG!}L;!um$G!xj&?!wi,E!xjCE!xj5EO1!ty%!xg<E!xgCE!xgH;!xg,E!xg:7!xg:@!xg9H!xg34!xgJF!xg$4!xg+F!xg1P!sM/!xs2F!xs9G!xs?!uF4A!uF9I!uF35!uFJG!uF$5!uF+G!uF9G!uF6G!uF9H!uF;!{96GfF!{9'JfI!{9+KfJ!{9+I!{9%LfK!{9;!v?1C!v?9L!v?38!v?JJ!v?$8!v?+J!v?9J!v?6J!v?9K!v?=!t|'M!t|39!t|JK!t|$9!t|+K!t|9K!t|6K!t|9L!t|9!x;6KfJ!x;'NfM!x;+OfN!x;+!t?$<fPfO!#4N?O!uu3;!uuJN!uu$<!uu+N!uu9N!uu6N!uu9O!uu;!tP:O!tP$=!tP+O!tP9O!tP6O!tP9P!tP7!wE6OfN!wE'RfQ!wE+SfR!wE+Q!wE%TfS!|Z>!uI4Q!uI$?!uI+Q!uI9R!uI6R!uI9S!uI9!sv1S!sv6S!sv9T!sv5!v?6SfR!v?'VfU!v?+WfV!v?+U!v?%XfW!v?;!to-U!to6V!to9W!toHVfU!to'YfX!to+ZfY!to+XO2g017`S1|!$[;4!#N$&!#N13_!#hb4^O!#>-A!sG$!#>-0^O1O2S1}O!#>1>!s^$!#>1>!sG$!#]hN!sW$!#hbJ_!#H4C!u<$!#H4,^!{51}!x@2^!x@9_O!#cSS!s-&3fTQ!x+0!w{:^!w{&W!vz,]!w{C]!w{5]!w{%~!w{@]!w{C]!w{S]O!#WsPWO!#=M7^!x=D]!x=2]!x=1~!x=2]!x=9^!x=UfP!x5$!x+:]!x+&V!w',\!x+C\!x+5\!x+$!#Y@$!x+<\!x+C\!x+HR!x+,\!x+RV!x+9]!x+D\!x+2\!x+020!x+2\!x+9]!x+MfL!w|-!tv'\!ws&U!vr,[!wsC[!ws5[!ws%1!ws@[!wsC[!wsHQ!ws,[!ws:M!ws:U!ws9\!wsD[!ws2[!ws11!ws2[!ws9\!wsEfHg017ES22!tj&[!wg&T!vf,Z!wgCZ!wg5Z!wg%3!wg@Z!wgCZ!wgHP!wg,Z!wg:LO;S24!wj8T!wj/S25!wm,[!t6$!#GB,HO!#GB,S26O4S27!x2<!uy$fH!x2+!$j;$3S28!x5'3!x5$S29!x8,Z!x89[!x85S2:O2S2;O2S2<O2S2=O2g018:S2>Q1B!#A$2YfX!#A$%S2?f\!xV%24fDf2f1g01=HS2@Q1@g0161S2AQ1l!xB$Gg01;LS2BQ1eO1S2CO2S2DfYO2S2EQ1lfXQ1GO2S2FO2S2Gg01GGS2!vH$@Q!sm-!$kh32Q!$mE0S2IO2S2J!t%%KQ!sw%LQ2H!uN$GcS2MQ2GQ2HQ!s<$g01HLS2NQ2EQ2FQ!sX$g01>3S2O!uj%!tJ$;f0i241x!{U$4!s9%!$x+$>XS2PQ1lf1f0O2O1i251y!sM$5!sS%S2QQ2DQ2Jg01?6S2R!s}'!s%/K!t1$!t+'!s19K!tB'0VdS2S!tM%?\!tX+@?Q1K!tU&4O2i261m!sb$6i271n!s1$7S2T!ve$GQ!sh$!w<$Q2CQ2Ig01@cS2Ug01AHS2V!tl,2BQ2B!td:2V!so&2Bf0O!#<Z&4S2WQ1eQ2I!sD'IO2O<OBfYfY!s9%!wg%XO<g01I4S2Y!wE$FQ2Sp-0!w}$O3O6Q2PQ2HO1O6p-0!t]$gg00?NS2!{I$>Q2ZO1g00HfQ1;f1O2S2[g00IbS2\!{N$g00J@S2]g00JdS2^!s;'KOS2_g00KnS2`Q2`g00LNS2ag00MRS2bQ!sQ&Q2_Q!sG$Q!sB$N6S2c!wK%NaS2d!ta$sO2g00TiS2eg00Q!#4k$3O2S2fO4g00OkS2gO7S2hg00PKS2iQ2`!tT$TES2j!t991IZS2k!sB7Q!tl9Q!tg'PmS2!z^$!tm&!xP$d!wL+3Q2eQ2fO4Q2gO7g01J>!su7f3O6S2m!sH%!t?8O5S2nO7O8g00UP!sH,aO2S2og00V2f0f2!x]$Ig00W^S2p!#9f&g00X>f0f2O2Q2pO3dg00X!#5J$Of1O3O4S2qi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zA$;i2<4__p!s4%<!yU'lQ1sf0O2S2r!#3a+2Jf1O2!tZ%H!#PW,12;!s+$<f0Q1lfY!vj$fZf1O3i2=7__arith!tK$=O4g01KFS2sQ2?!|n$Bg01;lS2tQ2!$y>$3eO:Q22Q25Q2=f@!s1$7Q2<Q!#6i$!#6O&LQ26f<f2f1Q2@!#5V0L!}?$fO1S2uO2S2v!|T%w!#6@%LO2S2xO2S2yQ!#6;1N!sP%zQ!sF%{!sF%2MQ!sQ$Q!s7$Q2NQ2wQ2xQ!sN$Q!#5X2!#5S+2QQ2vQ1NQ!#4|^2TQ1L!uJ$!#48$LO2Q2uQ1MQ2UQ!#4-KWQ1f!sZ$!sk%M!#3n-XO<Q2Y!uA$x!#3_&x!#3_;Q!#3Z-Q2[Q!#3I%Q2]!|~9hQ!~$&Q!}{9Q!}vVQ!}q0L!}q+!uO$!}q1Q2mO7Q!}9%Q2oQ2q!|6%!|&%!{y%!{q%!{i0!{_/1N!{_KL!{_'!{T'Q!{O&!zQ$2tQ26!{J18Q2;f8!s1$9Q2:f4f3O4!s$3i2>3Hlo!tn$>i2?2WM!s2$?i2@2MU!s2$@i2A5INACT!s5$Ai2B3LEN!s3$B!#;5$n20!#C/$1012!#C8%i2C1H!sK$Ci2D3PFX!s3$D!sX=!sS'E3BUF!s3$E!sS'11!sS;F2FL!s2$F!t#+!sR<G2FC!s2$G!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2H2hi!s2$Hi2I2!x%&Ii2J2s!s2%Ji2K2m'!s2$K!s+$6o").
Qed.

Theorem emit_printf_proof : forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
  emit_printf_stmt get_so set_so.
Proof.
  intros St get_so set_so. unfold emit_printf_stmt. intros until canary. intros GS SS FWX SF Ha1 ST LO GLO QHI SSP MI FRM.
  unfold EMIT_DEPTH, GLOBALS_TOP in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.

  unfold stdout_vprintf.
  change (out_pieces get_so set_so pieces_emit_0) with (outsk (OUT_stdout get_so set_so) pieces_emit_0 (mret tt)).
  ienter.
  carve_frame 80%nat ST.
  do 15 zs.

  do 7 zs.
  apply (proj1 (rw_cells_app usegs _ _ [_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
  replace (bv_unsigned sp + -80 + Z.of_nat 24)%Z with (bv_unsigned sp + -56)%Z in VAC by lia.
  pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
  change (le8 a1 ++ le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a1; a2; a3; a4; a5; a6; a7]) in VAA.
  ileave.
  pose proof (vfprintf_stdout_proof get_so set_so GS SS FWX) as VF. unfold vfprintf_stdout_stmt in VF. cbv zeta in VF.
  eapply implM_post_evt.
  { eapply VF with (A := A_FMT_emit) (VA := bv_unsigned sp + -56) (fmt := FMT_emit) (slots := [a1; a2; a3; a4; a5; a6; a7]) (args := [PA_i 0])
                   (r := 2) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
    all: try reflexivity. all: try lia. all: try (unfold fmt_ok; left; lia).
    - eapply stdout_file_stk; [exact SF | exact MU1 | exact WM | lia].
    - apply fmt_bytes_at; [exact MI | vm_compute; reflexivity | unfold A_FMT_emit; lia | vm_compute; discriminate].
    - unfold FMT_emit. forall_range.
    - exact VAA.
    - cbn [args_ok arg_ok]. split; [|exact I]. split; [lia|]. rewrite Ha1. reflexivity.
    - exact ST.
    - split; [exact SSP1 | exact SSP2].
    - exact MI.
    - exact FRM.
    - unfold A_FMT_emit, FMT_emit. cbn [length]. lia.
    - unfold A_FMT_emit, FMT_emit. cbn [length]. lia. }
  cbv beta. intros [] st' ms' P. clear MU1.
  unfold vfprintf_stdout_post in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  zs. zs. zs.
  lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
    assert (FALL : rw_cells usegs mm (bv_unsigned sp + -80) (hd ++ rest));
    [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
    | clear FR VAC ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold emit_printf_post. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|]. split; [exact SF3|]. exact SSP3.
Qed.
