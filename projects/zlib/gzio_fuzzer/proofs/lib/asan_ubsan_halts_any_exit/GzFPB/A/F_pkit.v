(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/F_pkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 5 of its 136 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Spec Require Import PrintfModel Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import FX_lib F_fwritex F_printf_iface Printf_stdio_iface R_m2s F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_pkit () := KReplay.lz_vm "##J-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!sK+4Init5Logic8eq_ind_rI!tT=Z00C56Stdlib6ZArith6BinInt1Z6moduloC!u]@8bv_swrap!sMA;bv_unsigned!t?<3pow!vP>Z02I!u^72eq!u<>3sub!sC=add!u/AD!u/-_in_range!tU83and!tV>2le!uR@1!s`>t!trA:bv_!wr$us!xw86!xw%!t/<7di!sg$!sc83not!v^=mul!sC=div!sC<=mod_pos_bou!ti>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!uc19Datatypes4list02I4!sl&9micr!sp$:ZM!s1';!tv%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!z6@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B1I!sFA!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!sI8!st13Op2!y9?!us$!sF=6option!xW8!tZ23!sIE!#>[G!umF5!sIE4!v8I5!wyF5!sqI3!z?<8B!sq&!sH6!~4-CZ!sT$Checker_soundK!#?#:!~4>bool!#CQ-!sF81!tZA=!tZ0!sR6!}~&4f!|i5!ts%5False00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPB1A6F_pkit=mod_128_of_32!t,oX_lib:swrap32_eq!#@T@7Z_to_bv!tPe4GzFP3Lib6MStateA!#CG'lit_wrap!t2n3Mem4sx32".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition VF_FRAME : Z := 368.

Ltac chkr_tr C MU := apply (chkr_munch _ _ _ _ _ C MU); intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.
Ltac ictx_tr C MU WM := apply (ictx_munch _ _ _ C MU WM); intros ?x ?Hx; cbn [in_rl ICR outside] in *; unfold kHighShadowEnd in *; lia.

Lemma vf_chkr : forall lo sp Fp m m' p n, chkr m p n -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) -> chkr m' p n.
Proof.
  intros lo sp Fp m m' p n H MU HSH HF. apply (chkr_munch _ m m' p n H MU).
  intros x Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *. lia.
Qed.
Lemma vf_ictx : forall lo sp Fp m m', ictx m -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono bsegs m m' ->
  kHighShadowEnd + 8 <= lo -> 839160 <= Fp -> Fp + 232 <= 846656 -> ictx m'.
Proof.
  intros lo sp Fp m m' H MU WM HSH HF1 HF2. apply (ictx_munch _ m m' H MU WM).
  intros x Hx. cbn [in_rl ICR outside] in *. unfold kHighShadowEnd in *. lia.
Qed.

Lemma zb_length_k : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.

Lemma arg_ok_vf : forall Fp B BS m m' lo sp sp' ap w a,
  arg_ok Fp B BS m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) ->
  arg_ok Fp B BS m' lo sp' ap w a.
Proof.
  intros Fp B BS m m' lo sp sp' ap w a H Hsp MU HSH HF. destruct a as [s| |i|u|u|d|v]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HFs & PAD & NZ & D1 & D2 & D3 & D4 & CK). exists slack.
  split; [|repeat (split; [first [assumption | lia]|]); exact (vf_chkr lo sp Fp m m' _ _ CK MU HSH HF)].
  eapply bytes_at_transport; [exact BY | exact MU |].
  cbn [disjoint_from]. rewrite length_app, zb_length_k. cbn [length]. unfold zlength in *. lia.
Qed.
Lemma args_ok_vf : forall Fp B BS m m' lo sp sp' ap ws args,
  args_ok Fp B BS m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) ->
  args_ok Fp B BS m' lo sp' ap ws args.
Proof.
  intros Fp B BS m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU HSH HF; [destruct ws; exact I|].
  cbn [args_ok] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok_vf; eassumption | apply IH; assumption].
Qed.

Lemma Forall_disjoint_from : forall (W : list (Z * Z)) A N a n,
  Forall (fun iv => snd iv <= A \/ A + N <= fst iv) W -> A <= a -> a + n <= A + N -> 0 <= n -> disjoint_from W a n.
Proof.
  intros W A N a n H Ha Hn Hn0. induction H as [|[lo hi] W' Hiv _ IH]; cbn; [exact I|]. cbn in Hiv. split; [lia | exact IH].
Qed.

Lemma rw_cells_unmerge : forall m A pre mid post,
  rw_cells bsegs m A (pre ++ CB (cells_size mid) (cells_bytes mid) :: post) -> cells_wf mid ->
  rw_cells bsegs m A (pre ++ mid ++ post).
Proof.
  intros m A pre mid post [[Hwf Hb] Hw] WF.
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. apply cells_wf_app. split; [exact WF | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb. rewrite ?app_assoc in Hb |- *. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw. rewrite ?Nat.add_assoc in Hw |- *. exact Hw.
Qed.

Lemma rwc_eq : forall m A A' cs, rw_cells bsegs m A cs -> A = A' -> rw_cells bsegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma rw_cells_CB0 : forall m B, 0 <= B -> B <= 2^64 -> rw_cells bsegs m B [CB 0 []].
Proof.
  intros m B H0 H1. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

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
  ltac2:(KReplay.run1z (kr_t_F_pkit ()) [] "##y+p%1p%2p%3p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1S14!s2%5O1S16O1S17O1g002;S18g002YS19g0037S1:g003WQ10Q15!sK$4>S1;Q17f0O2S1<O2S1=g004hS1>g005ES1?!tG$!t?&@Q1?Q16O1O2S1AO2Q!t%$5cS1BQ19Q1:f0Q!sX&!tY$CO1S1DO2Q1:Q!t7%!s`$EQ1DO2S1FO3i201zpB0120Q18!sv%6=S1GQ!t|$6ZS1HQ1<!s|'!s%hCO1!s$QS1IO1S1JO2!tV'!s6$KO1S1LO2Q!s@%9Q!u|'!v#&!v?$!ut$FO3!uZ%g0077!w7&g007jS1Mg008ES1Ng008aS1OQ1<!sC$9?S1PQ1<g009[Q17O1O2!s?$:D!t5+Q1EQ1>Q!w_&5!sI%!tC&!t^0Q!vp$Q1H!wN&2!u,+!u7,!w%n!s%;K!w3E!s$CS1QO2S1R!yZ&Sf0!v{-:`S1T!ue1E!u^4Q!vA&g00;AS1U!vF'DQ1OO3S1VO1S1W!s<'RQ1Hg00;ZS1XQ1Dg00<7S1YQ!tP&O2Q1SO2O3pB1!}v%<TS1Z!sE'Q1PQ1O!tz&[Q1MQ1N!s7$!w[73!w[6!uc$\!sg&]!sw&]!tI&!tB+=;S1^Q!sN&!sI$!uC$2S1_!tB$!s7%!tB74!tB;`!tB&aO2!u&$a!sw$!tB/bS1bQ!sN&Q1V!vO'Y!t465!t4;c!sd&O!v_->HS1dQ!sA+V!{-?6!t#;e!sd&e!t#'!tg$e!|&,!st77!st9!s[,!yr%!sR$8!sM+!sC$W!tt-!sF$9!sF&S1f!t/$X!wI$YQ1f!yN+:!s3,!tt,Z!s;'Q!yF6!t$$:!t$+g!wj&hO!xc%h!y-0Q1^Q!sI&Q!xv6!sr$;!sr+i!sr&jO!x^%j!x^0Q1bQ!sI&!xY4!so$<!so+k!xA3Q1dQ!s<+!x<2!sb$=!sb+l!sL&l!w|0l!w|3!s\$>O!wG0!wd%!s@$?!s@+!~:+L!~:&mO1S1n!s<'!sT$@O2S1o!wj'L!t@$o!sf$O!wj%!s3'!wj0!s;%!~='!u3$p!wu1!t'$AO2S1q!sG&r!sW&r!sw&!wm-q!su,L!}p&s!wx'L!su,BO2S1t!su&uO!wp%u!wp5!sI%Q1m!wp-!sg$CO2S1v!sD&!wh1v!sZ3!tC'!y,$w!sD&w!w`0!s<'!sT-E!wC+!wX%!|p1FO!|p:!wp+Q!wp&xO1!s9'!si1G!si4S1y!x,'Q!te$y!s{$O!x,%!s3'!x,0!s;%!x,'!s1$!x&/!t@1H!t@6z!#3n%{!sl&{!t4&!xB-z!t2,!uK$2!x?'Q!t26I!t26|!t2&}O!xW%}!xW5!sI%Q1x!xW-!t#1J!t#6~!s\&!xo1~!sr3!ts4K!sr520!s\%20!y//!s<'!sl8LO!xr:!yG%!sM'M!sM1!}k+!sF'N!tQ+1!}s021!sX$O!xl$!s3+!xl/!s;&Q!}h3!t$'O!t$+!#4F%23O!x6$23!st&!xT,!sI&Q!}e3!sr'P!sr+4!sr&5O!x<$25!x<4!sI&!}m1!so'Q!so+6!sL&!x+0!s<+!}u/!sb'R!sb+7!sL%27!wt0!s<&!s\2SO!wG09!s%Dg00>nS28g00?NS29g00@:S2:g00@fS2;!sI%AOS2<!s1%B!#Ih%BY!#K%$2S2=g00C7S2>!s@%C`S2?Q!s%:g00D?S2@O1O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO2S2IO3S2JQ!t]$Q!tX$Q2=Q!t?$Q2GO2S2KO3S2L!sH'!s?%FO2S2M!s:1CO2S2N!sp:?Q!tg$2S2OO3!s;'@O2S2PO3!s$'g00D^S2QQ!v;'EJ!s-%F3!vq$DO2Q2PO3S2R!tI1?Q2H!t+%S!s?'I!s/'!u0+M!ti:DO2S2TO3!sy1BO2!s1'AO2S2U!tu,!ty&F\S2V!|h$28Q29Q2:!tJ4K!tA4M!t6,!s:+N!s:,OQ!v-/Q!v%'Q!ug,!s\+S!s\,J!t>4!u/%EO2!s7'T!s/'N!si-!uJ2O3Q!uG%g00GHQ29O1!ua&Gh!s4$g00HHS2W!sf$!s+,g00HfS2XQ19f8O2f4g00IDS2YQ19O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!sD0;O2f7!sj/O!tC$b!s6$g00J@S2Zg00JdS2[!s;'KOS2\g00KnS2]Q2]g00LNS2^Q2ZQ!sL&Q2\Q!sB$Q2^g00LnS2_!sB:MRS2`!sB:N6S2a!v8%NaS2bQ19!#5E%cg00ODS2dQ!s<&OO2S2e!u5$OkS2fO7O6S2gg00PKS2hQ2]O1Q!t79Q!t2'PmS2i!s1%QPS2j!s1%R3S2k!#3P'l!t?'JO2S2mO3Q2dQ!s\'RXS2n!v|$cQ!se$Q2kQ2kQ1!#X;'2oO1O2O3!sE,13!t#%pO3O4Q!u/$8Q!u#+!vp8!s=<!w&8!ul@!uD'QO2S2q!uB$e!tU'6Q!vVJS!{y%pQ!v-0Q!v%&q!ub&11Q!ut213O2S2r!uofg!tyHQ2l!tl4!wo'14!tg/1Q!xa'!wb$s!tqf!tf@eg00S^S2t!wV'DO2S2u!tC&S2v!tD'g00TES2w!t2ZTiS2x!u[,!{;'y!t7&!shByQ2tQ!td+!zg~!zg8u!z\2S2z!xdJs!xd4u!}U1!xW&O3Q2y!xYf!wt+Q!woYQ!wj,2O2S2{!weI{!wel!vwKr!vw=o!vm%{!vm8!u=CdQ!zQ+O8!s$/g00UP!sc,^O2g00V2f0f!s/$dg00W>S2|g00W^S2}O2Q1BQ!s6$X>f0f2O2Q2}O3dg00X!w$%Of1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#av$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>Q1!#G{Cmg00YIS2~!#H}$S30!#Lv'f3!#Hm%!#Lk%f;O2f9!#LY-xQ!s^'!#SQ'f:!s[0Q!s[$5!s[-!t/'f5!t#,:O2f8!t#/!#]0+!#`i$Pf5!#\i1V!tI+S3!#Tw%f:!sx'Df;O2S32f6!s{:6!s{%6!s{1!so132f7!se/!s@$7f8!s8'!s+J124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$!zi$f9f1f@fGf?fNf8!#MT%UO2fFfMf7f>fEfKfLfRfSOBi2?7__arith!z^$?i2@2r3!s2$@i2A2q!s2%Ai2B3H2!s3%Bi2C3H22!s3$Ci2D3H21!s3$Di2E3H20!s3$Ei2F3H19!s3$Fi2G2r!sY%Gi2H2q!s2%Hi2I3H18!s3$Ii2J3H17!s3$Ji2K3H16!s3$Ki2L3H15!s3$Li2M3H14!s3$Mi2N2r!tM%Ni2O2q!s2%Oi2P3H1!u$%Pi2Q3H1!tA%Qi2R3H1!sM%Ri2S3H1!u$%Si2T2H!u#%Ti2U2r!s>%Ui2V2q!s2%Vi2W2H!t~%Wi2X2H!t}%Xi2Y2H!t|%Yi2Z2H!t{%Zi2[2H!tz%[i2\1r!s1$\i2]1q!s1$]i2^2H!tw%^i2_2H!tv%_i2`2H!tu%`i2a2H!tP%ai2b1H!s1$bQ1Fg00YfQ1EO1O6i2c1R!s@$cQ1=g00[EQ1<O1O6!xu%g00\aQ17Q1=!#K-%]GQ1=!sG%!#_M/g00^kf0O1O!#cX&:Q1<!{g%3ei2d1wpB012do").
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

Lemma rw_cells_recast : forall m A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma file_cells_flags_byte : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  rw_cells bsegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
  rw_cells bsegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until tail. intros FC. unfold file_cells in FC.
  apply (proj1 (rw_cells_app bsegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app bsegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Lemma topok_none : topok_stmt TOPOK_none.
Proof. unfold topok_stmt, TOPOK_none. intros. exact I. Qed.

Lemma implM_upd_l {St B} : forall (f : St -> St) (k : unit -> M St B) s Q ms,
  Monad.implM bsegs (k tt) (f s) Q ms -> Monad.implM bsegs (mbind (mupd f) k) s Q ms.
Proof. intros. exact H. Qed.
