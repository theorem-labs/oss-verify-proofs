(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fw_model.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 23 of its 139 lines of code are new or changed and 10 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_fw_model Z_fw_slide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_fw_model () := KReplay.lz_vm "##qgC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1P;Zg_fw_model3ONE;!s3$re_eqgI47Corelib4Init5Logic3and00!sA82eq!s@/7Numbers7BinNums1Z00C9!u-iZ<FillWinModel7!u'&!t+kP:Z!v3+8!t&&0C56Stdlib6ZArith6BinInt1Z2leK!uk?1!sD@2!sD=8positive!sKI3I!v{x5fw_wf!x%m!v{/3fwA!y%mDeflateState7ds_wrapI!t+x5cstrm!{5o!u23strm!t+y=ds_high_water!xDw5moreA!|><3sub!uQy>ds_window_size!t3y<ds_lookahead!t1y;!xo%start!#3}=!sB=3pow!#39F1C!#817not!uOzcs_avail_in!u3=add!#8vx6wf_wsz!tH=mul!tHy5wf_s!t&z7wf!zO$!vR}ins!x~y9ds_inse!{M>8leb_spec!#?Y19Datatypes8BoolSpec0!#=:<3leb!sg<4bool00!#8yx=d!s3%_state!#A8z8fw_slide!t,y;!t,'_wfK!ve<list01I4!wJ&9micromega:ZM!s1';!w_%!th$!#Du3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!t3E!tVF4!wi<8B!v7&C!zZ@CZ!sT$Checker_soundK!#LW:!uL=!#3U$1!t:A=!t:0C!{0<4find!#=<78eq_ind_r!}GB!v{7!}G;2!y'D5Psatz06!sOK4!w~>3Pol!#M4A3!t6K!zC=3nat!sEC1!vBN1!#4C?3!|eI!}WF5!#8x|cons!#Chl6ZIface3arr!#>dx8cs_input!#?k|!#JO~<ds_hash!t1%!#@0<t!#M+y?set_block_!#Jp$!u\yset!#K{+!u?}match!u?~e:set!#PT%!|1s8arr_bli!{/~!u/y6wrap32!u,y>ds!xD~!xD&>ds!{j~!{j&8set_prev!t,~!#Vt|!{_$!#NL%!t/k9!t/&Lz?!#J^$hash_loop!#5_;6to_na!whz7ds!v`~7ds!xm$!#Dc73and01!vxv:!vx,!#DW76!#DW$!#@E?1!wU<>pow_pos_nonne!#m&84True!#T+=:pow!sf9!#Bf+:comparison!sp>7!sL%eK!#Ia;!#ME'5!#BhH5!#BhD7!#Ey=N!#GZ7!tZ33".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ins_clamp (s : deflate_state) : Z :=
  if ds_strstart s - 32768 <? ds_insert s then ds_strstart s - 32768 else ds_insert s.

Lemma fw_slide_eqg : forall s more, 32768 <= ds_strstart s -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
  0 <= more <= 32768 ->
  fw_slide s 32768 more
  = set_prev (set_head (set_insert (fw_slide4 s more) (ins_clamp s)) (slide_hash_loop (Z.to_nat 32768) (ds_head s) 32768 32768))
             (slide_hash_loop (Z.to_nat 32768) (ds_prev s) 32768 32768).
Proof.
  intros s more SS WS HS HM. unfold fw_slide, fw_slide4, ins_clamp. cbv zeta. dsred.
  destruct (ds_strstart s - 32768 <? ds_insert s); unfold slide_hash; dsred; rewrite WS, HS, (wrap32_id (32768 - more)) by lia; [reflexivity|].
  destruct s; reflexivity.
Qed.

Section ONE.
  Variable d : deflate_state.
  Hypothesis FW : fw_wf 32768 32768 d.

  Lemma fw_more_eqg : fw_more d = fw_more0 d /\ 0 <= fw_more0 d <= 65536.
  Proof.
    pose proof (wf_wsz _ _ _ FW) as W2. pose proof (wf_sl _ _ _ FW) as SL. pose proof (wf_look _ _ _ FW) as LK. pose proof (wf_ins _ _ _ FW) as IN.
    unfold fw_more, fw_more0. rewrite W2 in *. split; [apply wrap32_id; lia| lia].
  Qed.

  Lemma fwA_factsg : fw_wf 32768 32768 (fwA d) /\ ds_wrap (fwA d) = ds_wrap d /\ ds_strm (fwA d) = ds_strm d
    /\ ds_high_water (fwA d) = ds_high_water d
    /\ moreA d = ds_window_size (fwA d) - ds_lookahead (fwA d) - ds_strstart (fwA d) /\ 0 <= moreA d < 2 ^ 32
    /\ (moreA d = 0 -> 262 < ds_lookahead (fwA d))
    /\ (cs_avail_in (ds_strm (fwA d)) <> 0 -> 262 <= ds_lookahead (fwA d) + moreA d).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Zg_fw_model ()) [] "#$@ip%1p%2p%3p'2g0000g001US10g0020S11g002JS12g002hS13p,1dO1g004FS14!s4%O3S15Q!sZ$5cS16g006?S17Q!sG+2S18Q16!s7+g006]S19g007;S1:Q!s%Og007`S1;O1!s$'S1<!s3,!s=/=!s,%>O2O2S1?O2Q10Q15Q1?!t}%8ES1@Q19Q1=O1S1AQ1Ag009cS1B!uQ'!sX$1Q!ux$;;S1CQ!sB+1Q1C!sM1g00<YS1Dg00>7S1E!sR-S1FQ1E!s|7?US1G!s|0G!sM7A9S1H!v]+BSS1IQ1Ig00C0S1J!sf-g00DUS1K!tK0LO2g00F8S1M!s>-O2!t2&0!wd$7Q!t0'!sT$GZS1NQ!tC-H6!vJ$:Q!wC%S1O!s6$<O1S1PO2S1QO2!w&&1Q12!sa+Q17O3Q1N!sd%g00HSS1RQ1RQ!x#,S1SQ1LO2pB1!zE%I8S1T!ut+IQS1UQ1F!ss&O1!u#$Sg00K3S1VQ1L!u2-!sl'O2!s$/S1Wf!xl&g00KPS1XQ!xa$p,1dp,2FWO4!u/'J!uj+LmQ1OQ1AO2S1YO3g00MJ!s]66Q1VQ1M!uf'K!tY'Q1Y!vj$Nf!s[97!sR-g00PD!sM6!wc&g00QaS1Z!t%,6Q!s4'!tI+O2!sn$SA!wp'R!s+'!s%/!s85RQ!|_/!s$9S1[!t6-g00ScS1\!tU$!s?/S1]!xZ$!v'+[O2S1^g00TG!sP3_O3Q1_g00TdS1`Q1\Q1]Q1^!uj$@!v%%Q1`g00UDS1af1g00Vjp,1d!s?$!#4<%O3S1bp,1dn010!s#$20000S1c!|P-Q1CQ1c!}j6Q1DQ1E!sB$S1d!}Z7Q1G!sa&!}O5Q1`Q12f1!xm$!#54%!yD&e!s7+!tf3fQ!}r$Q1J!s~&K!s-$O2Q1M!s0&!}N3fO2!vs$fQ!|s4f!|m,S!sq$`Q1af2Q!v27O1S1g!|,'Q!|n'Q1UQ1d!|i2!uH$g!uV&2Q!uE<!|};f1Q1]g00XI!{9,!wy+!{B$!~8%YkS1hg00ZKS1i!}%$[7S1jQ!s3'WS1k!w%$!z1$\5S1lQ12!sB$\SS1mg00]7S1n!s;']bS1og00^AS1pQ1pg00^aS1qg00_AS1rQ!sQ&Q1oQ!sG$Q!sB%eS1s!t`%`PS1t!v5$!zx$ug00a3S1vg00aZS1w!sA$;O2S1xO4g00b=S1yO7g00b]S1zQ1pO1Q!t79Q!t2'c?S1{!so$!t8%!yH$|g00cbS1}!s9$|!sB'SO2S1~O3O3Q1vQ1xO4Q1yO7O8g00dE!t5,qO2S20g00dgf0f2g00eYS21!|O%f3S2!yN$!s6'Sf0f2O2Q22O3dg00g?!t;$7f1O3O4S23i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$6Q1[f0!#4X%V!xu$!x{%S!y7%!yO'pB1123f0!~y+f1O2i247__arith!t/$4g00g^S24!t%$!|y+!uH%2f0!|b'Y!#6P,S25!#3u-26O3i251z!tr$5!sc$2!wV%h<S27Q1ig00h\S28g00iHS29!sD%j!#9|%jZ!s-%k;!#6,$!s2$YS2:!s=%lBS2;g00laS2<!t@%=O3Q!sE$Q2<O2S2>O3g00m@S2?O2Q1h!{M$O3Q!{W,mlS2@!tf$!{]$2O2S2Af1!s5&3O2O4Q!{i&Q1m!y{9!z:>Q1xg00nJS2Bg00o1!zB-OO2S2CQ1|O3S2D!y|&Q!{7GQ!zq&!s+%xQ!|2&!#>g%2S2EO3!s;'R!s;+FO3Q2B!sb02DQ!sR$2FO3!{M+Q20Q23!zE%!z9%!z0%!z$%i264__x!s4%6i274__x3!s4$7!xP+!y;,YO3!#5K&IQ1If1f2O!vu$!yV+!s7'S2GO3!z_/!s+$6!s+$7!zk-!z-+!#>u'f8O4!zr%!t9'!zm'26O3e!#5\'f9O6O7!#;30bO3S2H!#Eu$oT!#63$bO2S2I!#8A,KQ1bO1S2J!{R,3S2K!sE'M!sE&L!uG$!tu+AO2S2MO3S2NO2S2!x]$P!#9A$2HQ2P!s/&!#;x/bO!#;x-S2Q!#;{0!t5$R!#;{,S2S!#;~0!sg$!#;~'S2T!sE-e!#;N,!sp$UQ2JO2Q2L!#;G4e!#;G%e!#;G%S2V!sp17O3S2W!#;M%2J!#;'72RO!#;'&S2X!#;-+2J!t/$!#:g-S2YO2S2ZO2S2[O2S2\O2S2]O2S2^f!vO/IQ2OQ!s:%!wi&g0113g012GS2_!tB%2_!vB,!u}$`!sb$!vl+2g013fS2a!vO%2a!vO,b!sG+5FS2c!sG&c!sG,dO2S2eO2S2f!tY%!u;%S2gf0Q2`Q2f!t:&2eQ!s:%!s1$10Q2bQ2d!s:&!s1%O!s=$KQ2N!uI&!s1$!#GO&Q1bfE!#GK'2U!|\$g016iQ1Mg017Fg018lg01:Og01<5p,1dg01=V!u7%>oS2h!zL'7Q!s2,Ag01@OS2i!#8o&!#C`&2O1O6O2S2jQ!sC$g01AfQ2j!{5&!#3N$k!{M%Q2k!s='2S2l!sT%CKQ2l!s=-mO1S2nQ1ZQ2m!sd%oQ1`!s%$!{>,g01E0S2pg01FOS2q!#B1%0g01GnQ2mQ2nO2S2rQ2m!#AB,101S2sg01IOS2tg01K2S2uQ2cQ2sO1S2vO1g01KRS2w!s8$Q2vQ2a!sC&xO4O2S2yQ2tQ2uQ2x!sS$M0S2zQ2yO1Q2xQ!sK'{O1!#E}/!|z'!s?%!|z+O2!u$$NNS2|!uQ+!w8'!}g-}!sh+!sC'!}e-~Q2!s`0O2S30!s:$!sW,O2S31O4S32!~{02pQ2qQ2r!uI'cQ2rO1S33O1Q2w!s3$Q33!uy$!s>$4!uT$35!sV&34O1Q2zQ35O1Q34Q!sF'6!ut:!s?%!ut-eQ!t_9m!t_-mO1S37!t_&mO1Q37!t_$!s>$8!t?%9!t_'8!t_&9O1Q38Q!sF':!t_;:!t_3i281bn0112801!yH%pB2128!z;2Ni!z0%Q2oQ!y|6O1S3;!tC;;!tC2S3<eQ3<!~N%SQ2TO2S3=eQ3=!s8+!~I&!s1%|Q2HQ2]fK!s1$QQ2\f@!s1$SQ2[f1!s1$TQ2Zf0Q!#Bi%Y!s+$!#7{2f0!#7r/2YO!#=8$5!s]'!#;{'!sc6Q1Yf0O2S3>!#8Z,!#8?$!#81&!#Dl+Q!#7p,f1!#7o3!tF22M!t@625f0!t59!#D{-3?!t?5!u>-!#9723@!ui3!vH2V!vH+!#V--!#F,+3A!#=J$3B!tr%Q2MO2S3C!#;a13B!#;a$3B!#P&33B!#P&$!u0B!tW'1!tW;D!#6>%!vv7g01PGS3E!uI$J!xC1!tn%!u:$FQ16Q3AQ!#_s$!sa%S3GfWQ1YfVO6!sV,26O2S3HQ16Q26!sV$S3IO2S3JQ!t46!s+%!#8~%Q3AO3!t&'KfYQ1YfWO6!sL326O3S3LQ!#5n%!wQ$26!w3&MQ!w$5M!w$&M!#?c&3N!w'-M!#?c$3O!w-+S3P!w193M!vc,S3QO2S3RO!#Ez'!#J+$!#J&&Q!#I}$2Af1g01PcS3SQ12O1O4S3T!#Iy+!#He?!#Pq$!#H/01xO3S3UQ2EO3S3V!#If$3W!#HY+3U!sS'E!sC$!#HY'!#HW@!#HO$!uB'!{I-3>f!y\$X!w$&Y!s;%!z0&!yo%3!#H1-!#H'6O2S3Z!#G{%2|Q3NQ3Rg01QAQ1OQ1PO2S3[!}i$7!#L7$3\!#Dh&P!#Dh%7!x'$!wB']!s/'^!sN'!s\$_g01QiS3`g01RE!t&%f1!yk$000i292Ha!u_$9S3aQ3_Q3`!sf'Q!#R,/9S3bf1Q21g01Rig01SO!t4'O2Q3\eO1S3cQ3]!xk:!xQ/!#OL7g01T0S3d!#OhU!#OU$7O2S3eQ1vQ3V!xO&S3f!saA3VQ1v!sg'>!#QB$yO7O7S3g!#P8'!tbW!tW&W!#Q+'!sS@Wg01TTS3hg01U;!zi$Cg01U^!#gw$3S3i!th+!#PNB!zu1!~Q+X!#W]$3X!#4`%S3j!sD,!#60&Q1Yf1O!#TS$3k!{E&l!#33%l!#33%!#PQ4!{F7f5O3S3m!{H%i2:6__sat6!s6$:i2;!s6%5!s6$;!s<%!{n$PQ3QQ3Op-0p-0Q!#3O>!#3E%f1Q2AO4S3n!#VE`!#3a,3UQ2FO3S3oQ1|!#U'$3e!#V>3!t39!yC^o!t1&g01V<S3p!sX7f4!#Si$!zY'!sK95O6O8!y?Ii2<4__p!#]}$<i2=4__p!sH%=!wK1!#8k$Y!#et%!yo+kO2S3qf3O2f5!y1+!#Vb6<!s+$=f0Q3?Q3I!yI61f3O!y8%4!#4N$Q2X!tL&27Q1iQ28Q29!s5$!#\q$;!s%$!#q&$2!sA'=Q2>O3O3Q!#]%0S3r!#4;L!wvG!#c?'!y%C!z6F2EQ1x!#d>$!#]@R~!tZ$!z|%xQ3W!#\W,!#31P6Q17!#cd+f2f!#rM&!#>6'f!#?@$G!#At1!~oJXfY!#\5&!xL%O4O4O4i2>2EM!s>$>i2?2R!s2%?!#\l+!#B+&!#F_&3CO3Q3@O2eQ2Lf6O6Q2Jf7O6Q2U!{`$4!t#'@2EH!uZ$@i2A2EZ!s2$Af1f0O2n20!#KK$1012!s/$0!v@%Ai2B3W2'!s3$Bi2C2ES!s_$Ci2D2EL!s2$D!sk+1!sk3i2E1!tD%Ei2F2C4!s2$Fi2G2C!w8%G!tP?!s^%H2C!wj%H!t7=!sR'I2C!}t%I!sRC!srEJ2W'!s2$J!sR'1!uW6K1a!v<$Ki2L1C!sV$Lf0O1Q1^Q2|!#a3'!x,$!#t`/!y%'!#_g+3sQ10Q2}!s+$~!sR-!#j/'!#_8%!#Au3!#xq-!#F]'8Q1N!sb-!#sa2!s?+!#Jc/!#s=/!#]l'!#_>&3t!#Fv5!$+8+!#Ja0S3uO2S3vO2S3wO2!#ru$2|Q3sQ3w!#Ve&!ut'2Q2|Q2}Q3vQ30!s2$~Q3uQ31!#Mv83AQ3A!ua+3FQ1NQ3A!#M:4A!uU2!u783DO!#Pd8!#KY13Gf8Q1Y!|m$!#Kw43Kf:Q1Yf8O6Q!#KF-26Q26!ty,HQ1NQ26!#K3'x!t|,26!#K3%y!#K3,z!u&926!#K3-{O2S3|!#K3;!#JqJ3VQ2B!#D`+!#J1S3XQ3X!#Ie0Q!#IO/xQ3|Q3[Q3^Q3aQ3bQ!#GL_Q!#EnD!#FrE3hQ!#E$Z!#De$3q!z<$k!#DA;Q!#D%+M!#Cq$!#8I$Mi2N!s6%!t=%N!s<%!vH$zQ3{Q3y!t7'!#=E,!#Ca`3o!#CHO!sr@2FQ3hQ1u!#=:R3h!#{/-!#=/P!y~'!$%M%f!#}_$!#[}%!#<tR1f4!#<t0!|z$!zKZ!vIAE!vIY!#@]/V!#v6K!vR1Nf!$0w$!#@J+1Q3k!#L,M4O3!vD/!#?9$!s8$>!s+$!#@-,7O6Q3ue!#?^&!#;V+n2002128!#</$21100!#<i$i2O2b!u:%O!s+$8Q1Wei2P2I!{w%Pi2Q2LK!s2$Qi2R2SL!s2$Ri2S2W2!s2$!#?|$?!s+$>!#@cAKo").
Qed.

  Theorem fill_window_eqg : fill_window d = fill_window_high (fwB (fwA d) (moreA d)).
  Proof.
    destruct fw_more_eqg as [EM RM]. destruct fwA_factsg as (W' & _ & EZ & _ & EMA & RMA & ZLA & FULL).
    pose proof (wf_ws _ _ _ FW) as W1. pose proof (wf_ai _ _ _ W') as RA. pose proof (wf_sl _ _ _ W') as SL'. pose proof (wf_wsz _ _ _ W') as W2'.
    unfold fill_window. rewrite W1. change 263%nat with (S 262). rewrite fill_window_loop_step, fill_window_body_eq.
    rewrite W1. change (32768 + (32768 - MIN_LOOKAHEAD)) with 65274.
    assert (E1 : (if 65274 <=? ds_strstart d then (fw_slide d 32768 (fw_more d), wrap32 (fw_more d + 32768)) else (d, fw_more d)) = (fwA d, moreA d)).
    { unfold fwA, moreA, slide_cond. destruct (65274 <=? ds_strstart d); rewrite EM; [| reflexivity].
      f_equal. apply wrap32_id. pose proof (wf_sl _ _ _ FW). pose proof (wf_wsz _ _ _ FW). unfold fw_more0 in *. lia. }
    rewrite E1. unfold fwB. f_equal.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm (fwA d))) 0) as [A0|A1]; [reflexivity|].
    pose proof (proj1 (read_buf_wf 32768 32768 (fwA d) (ds_strstart (fwA d) + ds_lookahead (fwA d)) (moreA d) W' eq_refl ltac:(lia) ltac:(lia))) as W2.
    cbv zeta in W2.
    destruct (read_buf_small (fwA d) (ds_strstart (fwA d) + ds_lookahead (fwA d)) (moreA d)) as (R1 & R2 & R3 & R4 & R5 & _).
    revert W2 R1 R2 R3 R4 R5.
    generalize (read_buf (fwA d) (RB_window (ds_strstart (fwA d) + ds_lookahead (fwA d))) (moreA d)). intros [s2 n]. cbn [fst snd]. intros.
    destruct (fw_insert_wf 32768 32768 (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(unfold rb_len in R1; destruct W2; constructor; dsred; try assumption; destruct (Z.ltb_spec (moreA d) (cs_avail_in (ds_strm (fwA d)))); lia)) as (_ & _ & EL3 & _ & EA3).
    rewrite EL3, EA3. dsred. rewrite R3, R2.
    destruct (Z.eq_dec (cs_avail_in (ds_strm (fwA d)) - rb_len (fwA d) (moreA d)) 0) as [Z0|Z1].
    - rewrite Z0. cbn [Z.eqb negb]. rewrite andb_false_r. reflexivity.
    -
      assert (En : n = moreA d) by (unfold rb_len in R1, Z1; destruct (Z.ltb_spec (moreA d) (cs_avail_in (ds_strm (fwA d)))); lia).
      specialize (FULL A1).
      replace (ds_lookahead (fwA d) + n <? MIN_LOOKAHEAD) with false by (symmetry; apply Z.ltb_ge; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
      reflexivity.
  Qed.
End ONE.

Definition rbn_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := ds_strm s in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  let st2 := if ds_wrap s =? 1 then cset_adler st1 (adler32_upd (cs_adler st) l)
             else if ds_wrap s =? 2 then cset_adler st1 (crc32_upd (cs_adler st) l) else st1 in
  cset_total_in (cset_next_in st2 (cs_next_in st + n)) (wrap64 (cs_total_in st + n)).

Lemma read_buf_eqn_any : forall s off more n, n = rb_len s more -> 0 < n ->
  read_buf s (RB_window off) more
  = (set_strm (set_window s (arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)))
              (rbn_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof.
  intros s off more n En Pn. unfold read_buf, rbn_strm. unfold rb_len in En. cbv zeta. rewrite <- En.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  dsred. destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity.
Qed.

Lemma read_buf_eqn : forall s off more n, n = rb_len s more -> 0 < n -> ds_wrap s <> 2 ->
  read_buf s (RB_window off) more
  = (set_strm (set_window s (arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)))
              (rbn_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof. intros s off more n En Pn _. apply read_buf_eqn_any; assumption. Qed.

Lemma rb_len_range : forall s more, 0 <= cs_avail_in (ds_strm s) -> 0 <= more ->
  0 <= rb_len s more <= more /\ rb_len s more <= cs_avail_in (ds_strm s) /\ (rb_len s more = 0 <-> (more = 0 \/ cs_avail_in (ds_strm s) = 0)).
Proof. intros s more Ha Hm. unfold rb_len. destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia. Qed.

Lemma fwB_pos : forall s1 more, cs_avail_in (ds_strm s1) <> 0 ->
  fwB s1 more = fw_insert (set_lookahead (fst (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))
                                        (ds_lookahead (fst (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))
                                         + snd (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))).
Proof. intros s1 more A. unfold fwB. replace (cs_avail_in (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. Qed.

Lemma fwB_g0 : forall s1 more, cs_avail_in (ds_strm s1) <> 0 -> rb_len s1 more = 0 ->
  fwB s1 more = fw_insert (set_lookahead s1 (ds_lookahead s1 + 0)).
Proof.
  intros s1 more A Z0. rewrite (fwB_pos s1 more A). unfold read_buf. cbv zeta. unfold rb_len in Z0. rewrite Z0. cbn [Z.eqb fst snd]. reflexivity.
Qed.

Lemma fwB_gn_any : forall s1 more n, cs_avail_in (ds_strm s1) <> 0 -> n = rb_len s1 more -> 0 < n ->
  fwB s1 more
  = fw_insert (set_lookahead
      (set_strm (set_window s1 (arr_upd (ds_window s1) (ds_strstart s1 + ds_lookahead s1) (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n)))
                (rbn_strm s1 (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n) n))
      (ds_lookahead s1 + n)).
Proof.
  intros s1 more n A En Pn. rewrite (fwB_pos s1 more A). rewrite (read_buf_eqn_any s1 _ more n En Pn). cbn [fst snd]. dsred. reflexivity.
Qed.

Lemma fwB_gn : forall s1 more n, cs_avail_in (ds_strm s1) <> 0 -> n = rb_len s1 more -> 0 < n -> ds_wrap s1 <> 2 ->
  fwB s1 more
  = fw_insert (set_lookahead
      (set_strm (set_window s1 (arr_upd (ds_window s1) (ds_strstart s1 + ds_lookahead s1) (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n)))
                (rbn_strm s1 (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n) n))
      (ds_lookahead s1 + n)).
Proof. intros s1 more n A En Pn _. apply fwB_gn_any; assumption. Qed.

Definition rbn_adler (s : deflate_state) (l : list Z) : Z :=
  if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) l
  else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) l else cs_adler (ds_strm s).

Lemma rbn_cells : forall L s l n p1 p2 p3 resv,
  zs_call_cells L (rbn_strm s l n) p1 p2 p3 resv =
  [C8 (Z_to_bv 64 (dl_NI L + (cs_next_in (ds_strm s) + n))); C4 (Z_to_bv 64 (cs_avail_in (ds_strm s) - n)); CB 4 p1;
   C8 (Z_to_bv 64 (wrap64 (cs_total_in (ds_strm s) + n)));
   C8 (Z_to_bv 64 (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm s))))); C4 (Z_to_bv 64 (cs_avail_out (ds_strm s))); CB 4 p2;
   C8 (Z_to_bv 64 (cs_total_out (ds_strm s)));
   C8 (Z_to_bv 64 (msg_ptr (cs_msg (ds_strm s)))); C8 (Z_to_bv 64 (dl_As L)); C8 (Z_to_bv 64 Z_ZCALLOC); C8 (Z_to_bv 64 Z_ZCFREE); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (cs_data_type (ds_strm s))); CB 4 p3; C8 (Z_to_bv 64 (rbn_adler s l)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, rbn_strm, rbn_adler. destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)]; reflexivity.
Qed.

Lemma rbn_avail_in : forall s l n, cs_avail_in (rbn_strm s l n) = cs_avail_in (ds_strm s) - n.
Proof. intros. unfold rbn_strm. destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)]; reflexivity. Qed.

