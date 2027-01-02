(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_bt16.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* reloc-zl14g5 a867b3eee01dcc969f9a900e12d647b8 *)
                                               
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_scan1 Z_tr_cb3 Z_tr_bt1 Z_tr_bt2 Z_tr_bt10 Z_tr_bt12 Z_tr_bt13 Z_tr_bt14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_bt16 () := KReplay.lz_vm "#$?wI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vX<6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem7mem_inv!t&s5Image5psegs!uP25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!xX>Z02!tC83and!tD>2le!s{@1!s`>t!v`o1P9Z_tr_bt166res_ok!wgs4Exec3ev!u-|;gc_brl_pos!t2qZ=GenCodesModel3brl!v;s6MState2MS!v<{3gcRC!#4|?7Z_to_bv!{j=addK!#3;B2!u7o6Common8PropExec7seg_romK!#8C?1C4!u8&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!~578iff_refl!siEappK!#4=:1!u><4list02I!t,5:ZM!t8,!wf$!w&$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!ua/!#5>53!t6K2!xhA2!u{N!wCC!#;f<!sF%!w776VarMap1!x%9!sD,!sb75Tauto8GFormula08I!v2C7!sQ'0C!su;5eK!#@r/!u@3uni!t\?4kind01!t|F4K!t|L1!yB>5PExpr!sI8!st13Op2!spG4!sIE!yj=!v=%!uuG5!u#I3!sqF3!x;<8B!sJ&!sH6!{L-CZ!sT$Checker_sou!xp?bool!#FC-!sF81!t@A=!t@0!sR6!{`&4find!#6O8eq_ind_r!#;Ez:!#@c$_lor!}n@!#BP<3lor!#Dm<modulo!sc=pow!uQ{<!uQ&bound!wC69SatDivModCZ_mod_nonneg!s,&!u%<>pow_pos!sN&!#F]74True!#F^=:pow!sf9!yx,:comparison!sp>7!sL%e!#?D~6v_andi!#A\@9bv_signedK!#P&C1!sqAD!#BO%_obligation_!#9l=prod!}`?!sF$!z~=4land!t_A;bv_un!uT%!#F`r7ZBridgeBinr64!t5+_lit!t9{6zr_lit!#7AH5!#8wD7!#T1@3Sem5alu64K!sN@5Instr5aluop0:!#U,H4sext!{b~c8alu!{d%!wSr8StepFast;sf_evt_step!#USsFrame3mkR!wAHinstr08K!wAItree02!sSO1!#M<C1!xe;?!s<2>!t,$!sE+:fetch_word!#=IA2!t0Z8is_ecallI!vhM0!{'BDecodeC:d!s-$_any!y||8sf_congTK!uuY>machine_result01I!snY=!sn'state!#bf=3s!#AI3!sC-fs!~T~ec7v_srliw!#8e@8bv_swrap!#A5<shiftr!#V^Abv_!sl$!#6DG32!#6DM!#7@Flow32!#6lIz!#6l~xec7w!w>%!#4\M<!#E2<div!t{~c4v_or!#=:z;zr_land!#=?$!x_L9!#D6~6alu_or!wcN:!}[~c7v_add!yCJ!v=%1!z{~c7w!t^N!v>%;!#I,~6v_slli!#4KAl!#E<~l!yDJ!wd%3!#CO~8alu!v-$!weN9!sRN5!sRG;branch_cond05!#6sH6bv_ltu!#>X~_cong!#NSA6b!|}$!tU|<sf_!v<&pc!#XZ76!#XZ$!#W/=tb!tms!#n>%<!#NU-!#Xv?!#]`F:!#b6A2!sjF!#R-<6ltb_lt!va89False_!#d%4!sE%5!sE$!#x\>ltb_ge!w+s4!}W$evt_done!#m,9x!#hH3!s@,0!#MOx5munch!t&y3ivl!u+zwmono!vd83and!#;Kp!tE,:!vK$!#r\$!t/y!uN$!t/t!#ze28brl_las!$%&<8lor_comm!tU~l9land1_mo!#6qo!$$^/srliw!#3O34Znat5Nat2Z8inj_succ!sJ>9i!#d8&!tv{;!#fF%step!#\{D3!#8n<mu!yO~!yO&step!#h:Bdiv!#h:I9add_assoc!#g#<add_0_rC3!#=T$7tactics<f_equal_help!#7W|mon!#lL<7div!{$$!#4:7no!|q==mod_pos!#l'%!sM@neg!sM25!w:$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#dKC!#|g%5!sOK7K!#s1?!#|q/!#?'F7!{qE5!vV<?!#Iq$_mul_pow!$,ro1P6Z_dkit=!#Xm&32_id!t}E6!}p=opp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma gc2_model : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = (if arr_get DL n =? 0 then gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc (n + 1)
       else gen_codes_loop2 f (bt_upd s t (arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
              (arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1)).
Proof.
  intros until R. intros ER Hn.
  rewrite <- (bt_set_tree_fc s t FC DL HP HL HM DP BC OL SL MC FC) in ER. rewrite loop2_S in ER.
  rewrite (proj2 (Z.leb_le n mc) Hn) in ER. cbv zeta in ER. rewrite !bt_Len in ER. rewrite !bt_set_tree_fc in ER. exact ER.
Qed.

Lemma gc2_out : forall f X t nc mc n, mc < n -> gen_codes_loop2 f X t nc mc n = X.
Proof. intros. apply loop2_out. assumption. Qed.

Definition res_ok (r l : Z) : Prop := 0 <= r < 2 ^ (16 - l).
Lemma res_ok_0 : forall l, 1 <= l <= 15 -> res_ok 0 l.
Proof. intros l H. unfold res_ok. split; [lia|]. apply Z.pow_pos_nonneg; lia. Qed.
Lemma res_ok_lor : forall c r l, 1 <= l <= 15 -> res_ok r l -> 0 <= Z.lor (c mod 2 ^ 1) r < 2 ^ 31.
Proof.
  intros c r l Hl H. unfold res_ok in H.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  assert (2 ^ (16 - l) <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia). lia.
Qed.
Lemma res_ok_step : forall c r l, 2 <= l <= 15 -> res_ok r l -> res_ok (Z.lor (c mod 2 ^ 1) r * 2 ^ 1) (l - 1).
Proof.
  intros c r l Hl H. unfold res_ok in *.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  replace (16 - (l - 1)) with (16 - l + 1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma res_ok_bound : forall r l, 1 <= l <= 15 -> res_ok r l -> 0 <= r < 65536.
Proof. intros r l Hl H. unfold res_ok in H. assert (2 ^ (16 - l) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). lia. Qed.
Lemma srliw1 : forall c, 0 <= c < 65536 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1) = c / 2 ^ 1.
Proof.
  intros c Hc. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply bv_swrap32_id. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
Qed.

Definition gcR (T n mc1 : Z) (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (wz n) (wz (bv_unsigned sp + 8)) (wz mc1) (wz 1) a4 a5 a6 a7
      (wz T) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition gc_brl_post (T n mc1 v : Z) (a4 : word)
    (ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a5 a6 a7 m',
    ms' = MS (gcR T n mc1 ra sp gp tp (wz v) t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ed0c) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma gc_brl : forall (d : nat) (T n mc1 c r l : Z) (a4 t0 : word)
    (ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m -> Z.of_nat d = l - 1 -> 1 <= l <= 15 -> 0 <= c < 65536 -> res_ok r l ->
  evt psegs (gc_brl_post T n mc1 (brl c r l) a4 ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (gcR T n mc1 ra sp gp tp t0 t1 t2 s0 s1 a4 (wz c) (wz r) (wz (l + 1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ecf4) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_bt16 ()) [] "#,Hdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11Q!s%1g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%dg003YQ!t\$4ES1=!tS$!tK&>O1S1?Q1<O2S1@Q12Q13Q!tR%AO1S1B!sf%4jS1C!sD'7O1O1O1pB1!v3$Dg005LS1Eg006hS1Ff0O2S1Gg008DS1H!v6%8^S1IfQO1g009>S1JfKg009[S1K!t[%2S1LO3g00:9S1Mg00:TS1NQ!sE&fLO2Q1NfL!s7$=!s%'!u<&OO1S1PO1S1QO2O2S1RQ1MQ1Ng00;0S1SfOO2g00;NS1TfO!si$4!s%@:!uY%!s$3S1U!t-%Vg00;jS1WfOfNO2S1Xg00=IS1YQ1Fg00>bS1ZfTfSfRg00@FS1[fQfPfOO3fNfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OMg00AfS1\g00C@S1]!t$%!sn+M!sp+Ng00D\S1^Q1;fQO2Q!s0%P!s0'g00EBS1_!u{&!w>$O2!tO=OMf7!s`%!vS-=!s+'!s%+4!s8-4Q1P!vN,`!v[/a!s3/bO2S1cf6g00E_S1dQ1<O1S1ef5g00FAS1fQ1FO1O7O3!z$%!s+;i201mpB1120i212fc!s2$1i221F!s1$2i232t6!s2$3i242t5!s2$4i252t4!s2$5i262t3!s2$6i273s11!s3$7i283s10!s3$8i292s9!s2$9i2:2s8!s2$:i2;2s7!s2$;i2<2s!t<%<i2=2s!t<%=i2>2s!t<%>i2?2s!t<%?i2@2s!t;%@i2A2s!t:%Ai2B2t2!s2$Bi2C2t!sJ%Ci2D2tp!s2$Di2E2g!s2%Ei2F2s!s2%Fi2G2ra!s2$Gi2H2t!sz%Hi2I2a!tR%Ii2J1l!s1$Ji2K1r!s1$Ki2L1!v`%Li2M3mc!tD%Mi2N1n!s1$Ni2O1T!s1$OS1gi2P1dpB012PQ!#5g3!#4\U!s%7@Q1BQ1DQ1GQ1H!s}$Ig00GeS1hO1Q1LO3Q1RQ1VQ!}>$HDS1i!sO+Q!sJ%J!{Y/S1jO3!sH'SQ1jO3S1kg00HkS1l!u1'HQ11O1Q11f0i2Q1x!u[$Q!s>-!#50$IP!s9%f1f0O3O1i2R1y!sR$R!sX%S1m!tV,1f0!sn'SO1S1ng00InS1oQ10!vU-I!s%$!sS-!s1-0g00JSS1p!sP%f0O1O2!t9'qQ1h!uJ$!sD%SO2O<S1rQ1j!s%$!s<%jO2S1sO<f3O4Q1kp-0!uA%JmS1tg00KMS1ug00L9S1vg00LeS1w!sI%MNS1x!s1%N7!s-&XS1y!vx+zg00O6S1{!sC%O_S1|Q1|!uu$O1S1}O2S1~O3Q!sH$Q1hO2S20O3g00P>S21O2g00PjS22Q1uO1O3S23g00QJS24!s8$g00QjS25!w9$O2S26g00RHS27!w^$g00RfS28g00SJS29!s;'T5S2:g00TTS2;Q2;g00U4S2<g00UTS2=Q!sQ&Q2:Q!sG$Q!sB$V8S2>!uA%VcS2?!vt'S2@g00WFS2Ag00WmS2B!sL%XPS2C!sL$5O2S2DQ!sZ&!z:+2EO3S2FO4g00Y3S2GO7Q1dQ2;O1Q28!tU:YSS2H!sB7Q!u09Q!u'$Q2Eg00Z7S2IQ2DO4Q2GO7S2Jg00Z^S2K!s`7f3O6S2L!tc/!t0@DQ2AQ2E!t'&O8O8g00[B!sY,<O2S2Mg00[df0f2Q1pg00\VS2Ng00]6S2OO2Q1HQ!s6%Vf0f2O2Q2OO3dg00^B!w8%f1O3O4S2Pi2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x1!|-$Vi2W4__p!s4%W!{^%!~f-Jf0!wo/QO3!#?-$!#?l'!s=$R!to$!~R%2!sV+!#:D212V!s+$Wf0Q1NfQQ1QO2fQf1f4O4i2X7__arith!tu$Xi2Y3Ed0!s3$Y!t&&!#4_+3g00^aS2S!y`-!u0-!#3b%!t~'2RQ1Nf1!t?$S2TO2S2UQ1WfT!u-%YQ1FQ1ZfYfXfWQ1[fVfUf3O3fS!#@1$fNfM!#@1HOMQ1\Q1]!sq%!sd+R!sf+S!#?f%VO2S2V!s3&UO2S2W!#?<&_f3!w9/XO2!tD=OMf<Q1cf;Q1ef:Q!#>`,i2Z2RO!w6$Zi2[2R!#:w$[i2\2Ed!s2$\!xb$J!#8f3!vn,!tT,YO3S2Z!xj1!sF/[!s>0!#EJ$2\Q1WfS!sM,g00_?S2]fUfT!sS,iQ2Z!z0,!t8%^Q!#9k7!#9f2!#9<,nQ1rQ2YQ2Y!#7y%2Y!zQ'!s=%O3eO<S2_f2O4Q2^Q!#6L%Q!#6B+`bS2`!}Y&!#68$Q!#3hXQ2I!~^,!sSH!#5g$!z\$a!#3>&7Q2MQ2P!~4%!~$%!}w%Q2\f!{~%XS2b!|/%f0O5!wd'Sg00a@S2cg00a]S2dfUg00b=S2e!#F2&!#JD$2f!x1/gO2f!|%$hO2Q1TQ2hQ2eQ!sJ&=Q1PO1S2iO1S2jO2S2kO2!x@$bZS2lfU!x>22^Q2_f3!w1$g00d?S2mfWQ2gO2S2n!tu%fWO2!s0%!s>&o!s4'dfY!s9$O2!#3I-S2pg00e0S2qQ!u11rQ1T!s_$fO2S2s!sm&!sG-t!sG'!t6$u!sv'v!s/'w!tH'!sg$xg00eXS2yg00f4S2z!t=-f1O3pB0000i2]2Ha!zQ$]S2{Q2xQ2yQ2o!#5F,]S2|Q!t|%!vS%}Q!tl+2j!w,%1SQ2k!u_'S2~!s/&30!sw'!tL$2j!tG,!tA&31!sH&!sv&k!vL-!sF$2f1!#9Q$fXS33g00g>S34!u]'O2Q2seS35O1S36Q2~f4Q!s3%7Q2vQ2bi2^7__sat15!yz$^i2_!s7&3!s7$_i2`!s7&2!s7$`!s='a!s=&4!s7$a!se'b!s=&6!s7$!zx'1O4!zx+fUO2S38Q1TfUQ!#Pi$Q2S!#Sx$g_S39!#60%WO2S3:g00iBS3;Q13!#N0,!{B%3<!s,%=g00ijS3>Q3=!x2'g00jMS3?!s9-O2O3S3@O2S3AO2Q1<Q1Hg00k@S3B!#HB$O2S3Cg00k`S3D!s9%f0!#7Z'!#5j4O2S3EO4Q!sS'!#P}'l@S3FfX!z]-3GO2S3H!ss&!zB$3IO4S3JO3i2c1b!x`$c!v$$1fW!#5l%3C!t&2Q3F!#=D-O2S3KQ3IO4Q!so%d1z!so$dQ1p!sd9W!tc/LO2S3M!sg$S3N!~J$l^S3O!sR$:O2S3Pg00mHS3QfWg00o3S3RfW!~_04!#6j%mfX!}2%3S!xW&XO2Q!~O/Z!~O73TQ!~J,:O1S3!y6$V!|T,3U!|T,eQ2f!s7$S3W!|_+3X!s/'Y!|_03U!|_5Z!|_0!sk,!|_'[Q2rQ2wQ2{Q2|Q2}Q30Q31Q32Q!|O$Q!|H$f7!|U&\Q3XQ11!#9_2Q26!#9U+!#F[7!#9lX@Q!#FQ/3]!#E|Bg010RS3^!#9t&!vW$_!#9t'S3`!#Fn+!t_9!t2EQ3^g0119S3a!s7$!t8$!{G%bQ1;O3S3c!t@-dO8!#;;:!#F+$S3e!tz$!#35&0O2S3fQ1Tf0!#35%S3g!sE,!{-$hQ1Tf1!x=$O2S3i!#Ef-S3jf0fcfCO2S3k!#<B$i2e!#4V%7!s7$e!#4m$!#52$!#5>-!#53-!#5$,ei2f!sg&8!s7$!#Hg$YO2O2O6!}p;Q3P!}q/!}n&NO3eg011\S3lg012DS3mQ3:g0130S3nQ3=!sd$@O3S3oO3S3pg013[S3qQ3:Q3=!sA$!tC53pQ!#4J$NQ3CeO3g015@S3r!#G-%[fZfYQ1[!#G5$!tc&3fUfSfR!#G8NOMg016eS3s!s`+T!sb'!#7o%ZO2S3t!#6E+3OQ1;fRO!#Jd$7O1S3u!w~%v!sX&YO2S3w!#_i,!#4]%xfU!sH&XO2S3y!uw$E!s9&[O2S3z!t~=OOf>Q1cf=Q1ef<!#Gn&Q3>Q1A!t3$!#`d1!#a,14!#a63!s%%>O1S3{!#:#$|O1S3}O!#dl03~!s71O1S40Q3?Q1AQ40O2O3S41g018?Q3m!t]$?!t]$>O1S42!sO$!s7$!sn$2O3!sI'Q!sA-|!#:|%43Q3@O4S44!si$6O1S45Q1\g018kS46Q1<Q!s+@g019X!#bs$47g01:ES48Q1<f?O2Q47O4S49Q!s8$Q3yO2S4:!s<$!s9%fNO2S4;!sv'7!s<&G!sa+<!sP+QO2S4=!tN1!sV'KO2S4>!sY&?!t<'vO2!sO3C!t#+!uj$A!t++SO2S4B!uZ7!sa&Q3I!sb+C!s[&LO2S4D!t23E!sN+E!t,'Q3HO2S4F!u49!t#,G!sU'xO2S4H!sO3A!sO+IO4S4JO4O4Q1e!wf=!u2+:O2S4K!w?/MO2S4L!t03F!t0+M!sP+PO2S4N!u19JO2S4O!sY&P!t<'wO2S4Q!sR3B!t&+R!u/$!s<%RO2S4S!u3@zO2S4T!sb&U!s<'tO2S4V!t33D!t3+W!t1+OO2S4X!u79H!sV+Y!s8&UO2S4Z!sN3@!sN+[O4O4O4S4\O4f>!#3x,4!~P-aO1S4]!}v+2S4^!#3L1O7Q1pQ1CQ1BO1S4_!t6$BQ4!sS$`!#Q[$4_g01:gS4aQ1FQ1cO2Q4`O3dS4bQ1pQ2Ng01;iS4cO2S4d!#[b&1<IS4eQ41O1Q4c!sU$f!t:&3Bg01=IS4gQ1!t7$hO1S4iQ48Q4hQ3DQ!s?$Q44Q45O4O2S4j!tX&ig01>5S4k!s~&j!s~$lg01>fS4mQ3CQ3Cg01@HS4ng01APS4oQ1\!zZ=!s+%[Q4Q!zU&XQ4YO4Q!x{37Q4D!wA&p!xj&!#8f1SO2Q!#8^$O2Q4WO4S4qO4S4r!x&&TO2S4s!yy>g01BWQ!#I3%O3O2S4t!tA&uQ4LQ!{s,g01C4!sP1v!ss'PQ4HQ4RO4S4w!}PG!#5^&;Q4<O4S4xQ!#55+?Q4VQ4@!|6%!#4E?!#:h$\O2S4yO2S4z!u/&{Q4TQ!#40$!}r+!#3e%fVO2S4|Q4I!{1'}O4f?Q4^f>Q1ef=!#[x,2i2g1tpB012g!#>h,lQ3mQ3yQ3oO3!#>s%Jf0O5!#NU&1CQS4~!sH$OQ1?!#:B,5O1!#9|+!#Mz'50O2S51!#Mz&Q!#M\+g01E5S52Q1Ag01E\S53g01F<S54Q1AfYO2!#LJ/55O2S56O3!#M3/X!#[y&!yR'!sv$Q53Q!sl%0!sl1O2S57Q!sl+d!|L$!sa:X!sa58O2!zX%!#;7$59Q3QfXQ3RfX!#Lu/5!#Lu'!#W~$S5:!#Ex%Y!#Lu1[!#Lu65;Q3VQ3YQ3ZQ!#KKHQ!#KD$3eQ3jf0fdfDO!#TQ$XS5<!#FTX!#FI8!vK:Q59!vL3Q58O3eQ3nQ1A!x\%FbS5=g01GJS5>g01H6S5?Q3yO1g01H^S5@!yS$AQ50O3S5AO3O3S5Bg01IIS5CQ3yQ50!tW-5BQ58Q1<eO3Q!#FJ'\f[fZQ1[fY!#Sy,3fV!#~o%!#FLKOM!}L1rQ!#3o2C!#3G0!#S\+Y!#E},5DO2S5EO2Q4wO4S5F!#3D%!}N:!#EX6=!#EI9!#Ea&!#E;35G!#E;35H!#E;%5H!}L%Ig01JmQ5>!#Dp5!sf$2O3Q43Q50O4S5JQ45!#8AH!v$$56!#<B%!#8I/qO4Q4sQ!uy2!#<T2=Q!#<L/5K!#4h3Q1pQ!#<D'5IO2S5L!#<D&Q!#<?$4^O2Q5LO3dS5MQ!#</&Q4eQ5I!#<&'5N!sp$!#;j3!ud$O4O2S5!#qN%4iQ4k!sa%5O!sa$PQ4m!xb$<Q4nQ!#;VGI!#7I%0O2S5!#;`&NQ4G!#8W57!yq$7O4S5R!#;`8T!#;`/EO4S5SO4Q!#@m+!zb+!#9{%5T!ze3Z!ze/UO2S5V!#G}+?Q4HQ4@O4S5WO4S5X!#;<D!uJ%S5Y!xd'S5Z!#>2,pQ4T!#=Z$5[!xx%!sm9!#;B,]!#6t$\!vK&z!||&!#<:'!#Em%fWO2S5]Q!#ET$S5^O4S5_O4f@Q5Kf?Q1ef>!#;?-!#;:&!#4H%Q5=Q5>Q5?Q3wO1Q!#3~$Q56!#;<'1g01KYS5`!#7t'aQ11!#sM+]f\f[Q1!#SL%!#3y'WfU!#3{POMS5b!y`M!vC&!yf$cO2S5d!yk4!y&'!x,'!v4>!#;W&!#=}&L6S5eQ3yQ5E!#=R'!#VQ,!#d9'5`!#`Y'S5f!#d-3Q2cfYQ!yu%!vY$h!s^0f!s^%iO4S5j!#=q9!#Y442cf0!#<v%5V!#9d&iO4Q!sj+!u>%1Q5D!sk?Yf0!sb8!#d]72cfXQ!#7u$kO2S5l!u?,Y!u?+mO4S5n!#>d'5EO2S5oQ3QQ5Dg01MWS5p!y;,!#>r/6O4S5q!#>u%!vq%S5r!#>u%Z!#>u1\!#>u7s!#>uY!#c83!#ulf@!#ul/S5t!#uoC3^Q!#aT,!#ud;1MQ!#r>%!#EK&!#`x$5u!#u|'5v!#A&XS5w!#A,/3O2O6Q!#Cm/!wi%5rQ!w4\!#C'+>!#C'&!t|Y!ty0!#bK=2cQ59Q5o!{R$!zs&aO2S5xO4Q5nO3eQ3lg01O;S5y!~Q&3S5zg01OgS5{!~d'!t-55zQ!sk&!#b6$!#Be%5b!#4qJ5f!#>h'!#4dT!#`=<=!#`=6!#B%1!s%$!#`;$!#AY$|!#Al4}!s95~!#B#&~O2O3S60g01QJQ5y!#B#%!#`4-!sf$!#`4,KQ18O1S6!#M>,5|!sI0!sd+42O2O3O4S62!#BZH!vp+i!vp:S63!#>]+!#>L'5hO2S64Q5W!#R7&!w4&!#Bv2!s%5=Q!$Er/65O1S66!s8+2S67!#9]3!#CB/60O2S68!#CB15KO2Q68O3dS69!#CB/60!#CB'6:!#CB8!vL$O4O2S6;!#CB-!sa$6;!sa$<Q!#W|&!#CBKRQ!#V5%Q4=Q4P!#@M57Q4;!#A6$6=!#C88U!#C8/MO4S6>O4Q4|!so1C!#At'6?Q!#W%+pQ4H!#At$6@!#W%FV!t[&A!#E:45RQ4z!#Db$6B!#Db5!sj+!#?K,^O2O2S6C!u{%5\Q!#f=$!#Cc'!#ep%fXO2S6D!#X-%S6!t2$FO4fAQ67f@Q1ef?!#Bh6!#V|,5yQ3wQ5VO3Q5fO4Q5j!#V|/R6S6GQ3IQ3;Q3=Q!#}}+!#kS4=Q2i!zZ'H!ze,IO1S6JQ!#~L$6J!}|%KO2S6L!#WK03x!#?w'!#U|$3x!yi%!s1$!sE$e!#Ds-g01SZS6MQ5?Q3IO1Q!#qf%AQ6KO3S6NO3O3S6Og01TFS6PQ3IQ6K!#R-,6OQ3x!#R-2^f]f\Q1[!#R5$!#E3'XfV!#E5P!#R-2!s+5!#K005`f[!#@e%!#3W'!{b,6>O4S6Q!z|,6?!sd02cfZQ3Ff[!#K&,6RO2S6SO2S6TO2S6UQ!{1,!y;;!#RnE4!s2E6I!#4V-V!s3,!s9'W!s95X!#86%6X!y8%Yg01Uj!#7p,=!$Ze%S6Z!#7u+!sp$!#7u+!sA0V!sA&!x|%[!#7}5!vo/!}C3H!~/&\!#SZ'!v_7!#7\2=Q!#780]!};4!#780YO2S6^!#78167O2Q6^O3dS6_!#780Y!#78+`!#789[!#78'a!#78/YO1Q6a!sa$b!#STT@!zk3\!zk3SQ4?!#5457!v^$!vi$c!#7O8V!#7O/<!#4x$dQ5]!w`9!#Tz%S6e!#6i+!{p1[Q3Ff\!{p,O2S6fO2S6gO2S6h!sq&5R!xS$EO4S6i!#81=U!#9z46=Q5\!#9J%j!#9J5!up+!#7x,_O2S6kO2S6l!u6&mQ6C!#ZL%!#W5'!#k^%f!y-$nQ4W!v+%oO4S6pO4fBQ6]fAQ1ef@!#7~56OQ3x!#7e/VVS6qQ6T!w1$3Q3<O1S6rQ3>Q6r!#IF+?!s4-!}4%sO2S6t!#gk8X9S6uQ6f!w#1v!#P\0Q6S!#gP26u!$5T16wQ!s]+!#g@06u!sf$!sR/x!#OK'!#4|$yQ3QQ6Sg01XYS6zfZQ6RQ3RfZ!#OK/8O4S6{!#OK%!#O'$S6|!#OK%\!#OK1^!sF&}!#ON16~!#K@aff@!#K@nQ5p!#87+Q!uU%6|Q6~Q!#Me34!#gn36uQ6y!vy070Q6x!#K['Z8S71Q6TQ5@!y+$;Q6sO3S72O3S73g01ZdS74Q6TQ6s!t'-73Q6!#<:3_f^f]Q1[!#ZN$!#<:'YfW!#<<POMS75!|k0!~~56\!~m+6hQ!~0%S76Q1eQ!|H;!$,UB!#HK1!sG2=Q1!#89%S77!#:n378!s959!#;%%79!|s$7:g01\IQ71!#:\&!#Kn,!sf$!#Kn51KQ!t<$2O3Q6sO4S7;!#:w/!uh%!#4<5!#4B06v!#?K6!#4z%6o!v[%<fB!#K]6=Q65O1S7=!uP,>O2S7?!#4G3!#;2/7:O2S7@!#;22]O2Q7@O3dS7A!#;2/7:!#;2'7B!#;28!ur$O4O2S7C!#;2-!sa$7C!sa$D!#;2TW!#;22]!#;22BQ4p!#8F57!zA$7O4S7E!#;28W!#;2/YO4O4Q6D!{/4!wZ'!#:v0\Q3Ff]!}r1F!sp%!s`%=Q4HQ4M!#z&%7G!xy96e!#=C46cQ6C!#i/$7HO4!#<k;!#:p-`O2S7IO2S7J!uk&KQ6l!#=$%!#;q&!#jn&fZO2S7LQ4E!tj%!ts$fCQ7?fBQ1efA!#Km6lQ71Q6gQ7!{T$vf0O5!#3c%75Q!z]$!z34!~2:!}x+!#FQ7!s>5!s_-6HO1S7N!{Q'O!~0/P!~C3!s$3S7Q!~S'Q!~S%Rg01]5g01]a!#F[/3<O1S7S!#}j-!t,$!#F[8!tU$!sA'3Q7SO1S7T!}^-!u@$!u+'!tX%UQ3?Q7TQ7U!tX%VO4S7W!#3D%!vl$2N!#>t$^SS7XQ1;!#N5&S7YQ1c!#Fk5!~b/!xO$[n010!s#$20000S7\!~sBRO2S7]!~s27?O2Q7]!}v$^!~s1R!~s,_!~s:W!~s+`!~s0RO1Q7`!sa$ag01_@S7bQ!~u5!|E;!{j7Q6uQ7F!}H/!#G55!|_'!{Z'f0!{Y;R!wH%Q7Yg01`bS7cQ1;Q7?Q3nQ7T!s2$VO3O3S7dQ!sB+!tW%45!xC%e!wG-101Q7\g01aGS7fQ7YQ7>Q1bQ7ZQ45!xx$VQ!$pm%bO2S7g!s4&!x9%hO9O4Q7Y!tb$pQ2Nf0O2S7i!wS&7Yf0O3S7j!s3$j!#qT+cfbfaQ1[f`f_!#>3,]!$F4$fX!#>;J!$f%$!wN<!s+%<!#7Q2`!#7Q2|Q6cO4Q6n!x54B!#4d%k!#7Q8Z!#7Q/?O!$;o+[O2S7l!sv06\Q4sQ5R!#7[4_Q3Ff`!#7[0m!#7[,!t^,=!t^&nQ4HQ4G!#7l$!zJRm!zJ8ZQ6=!#9_447!zd$!tB$o!#8$/a!tu%pQ4P!tR$7L!tLDfcO2S7qO2S7r!tD&!sC-b!sw%s!#;}$!#9S'!#;l&f]O2S7t!#;W%!|4$F!{q%f1Q1cQ!#3]4ufEQ1efD!#vO-i2h1KpB112hf1!zd+Q2OO3g01bmS7vQ11!$2n&xO2S7w!#Kj%2Ng01cIS7xf0!{M%y!s^$S7!$Z0%!#L$+g01cfS7{!s6'!#K5/<O4S7|!#K5%`!#Jm$7}!#K5%`O2S7~!#K8/b!sI%80!#K8181!#K8X!$r}%!$jY31eJS82Q11Q!s+%26f!#s|'O4!s2/!$XIAg01eh!s?6!#sp4g01fLS83!#su&!$yW$6O2S84Q3^Q84!#t$%g01fl!sy583O5O6!$X0+L!$VyB!s+$!$uw&7zf!$[b-!$u-+5uQ7wf<O!$dP$!#rgh6!z''x!y',!}<'S85!y`$Q!$p;%M!sR+f1!z$$86!sF&Tf2f1!$^U'87Q1T!sI%!sX,!sG$S88!zZ%89!sR%Q89Q1Tf3f!#z>'g01gP!sc%f1n20!|K'1!|L$!$_7&!s+%NS8:!tk&8!%2,$!vQ%NS8;!{\,!s-'f1O3S8<!#x\-!ua-=g01h0S8>!#8\+efdfcQ1[!#8c$!#8\&S8?f_!$'N$!#8cLOMS8@!#8bEG!#8b2b!$]h$8AO2S8!$Lj&Q6DQ7nO4Q!#7p147Q4Z!#5l$8C!#8h8\!#8h'S8DO2Q5!$/-$8EQ7t!sr06\!#9v&S8F!#8g2aQ3Ffb!v]/GO2S8H!#8j,7kQ4HQ4?O4S8I!#8\T8H!#8\65]Q7E!#7{57Q4s!un&JQ7rQ4pO4S8K!#;<'\O2S8!#8WEeO2S8MO2S8N!#8W4dO2S8OO2S8P!#:2%!#=-&!#9y&f_O2S8Q!#9q%S8!vz$fHQ1cfGQ1efF!#8A-!#6{/!vE$S!#6{%c!#6X%T!#6{%cO2S8U!#6{/e!$'Z68V!#6lFp-0!$'KD8!$z9W3^!$z9,!#5T'!%-v82O6!#5lAWp-0Q8=f1!#5c,Wf0g01hOS8Wf9!#]-/!#5YLY!s^&hi2i1H!s1$i!s7%!tE$h!#<m+4cO3Q!#<h$!#<],Q7y!s@$!#<L2Q!#<G,!#<7$7}Q81!#]o2!#6r+85!t0%!#6]186!s=&Nf1!#5n+S8XQ1Nf0f1!#6T'88!sO$S8Y!#6K&YQ1Nf2f3!#6K,hl!#6KC!%;?&8Z!#6K&X!w3$R!s+$QS8[Q8<Q2[!#dL%8!%1=$!#5|&ffefdQ1[fc!~p-3S8\f`!#t?$!#5~LOMS8]!#5|EP!#5|2c!#5|%^O2S8_!#5|'nQ7oO4Q8!#344|!#34%`!#5|8]!#5|,aO2!~M$O4S8b!~F&!t6$c!s|06\!#4L&S8d!#6-2b!#;u$e!#5v,8JQ4H!#4W%f!#5vUe!#5v6!#8f38CQ8PQ5RO4S8gO4!#832!t+7f!vh$hO2S8i!s|%8N!#KN$!#6t'!#K=&f`O2S8j!#K$%S8kO4O4fIQ7[fHQ1efG!$>291Q2cQ80faO2S8l!yd,!xk58bQ!w-+8dQ5dQ!vKN6w!v66!u}'!t{GS8m!~]&8?Q8mg01iL!tv$!#=a3!#<--!#;u18?O2S8nO2Q!#;NW!$X0-2S8o!#;Q58K!{K%!#9f'7[!#9f3S8pg01jjS8q!t-$<g01kDS8r!s4%Q!s/0D!s%$MQ1H!#bSG5!#~L3f!}F&s!zY,8LQ8CO4Q8Q!uh36n!#<Z3!}@,`!}@-tO2!x5$!#=m'!yV$u!sv06\Q7LQ7k!sv3[fffe!#4M-vO2S8w!#R%45]!~y&xQ4H!{^$!w{Vv!}S77lQ8JO4Q!#3?147Q6!$by%8y!}?0gO2S8zO2S8{!xZ$O4Q8j!tODfiO2S8|!#SG'!s@-!~3$}O2S8~!#5p$!zr,!#5_%fc!#5D'!yb$LQ7[fKQ1efJ!#^D-\Q3sfaf`f_f^Q8w!#84&Q8}Q8tQ8zQ3xfcf3f2f1Q8|!#8K<OO!t0-0!#AT0Mg01k^S90Q22g01m:S91O1fJf0!sD'nTS92Q1F!s:'G!w4%i2j2m'!}x$jO2i2k2a7!s4$kO2i2l2a6!s4$lO2i2m2a5!s4$mQ8BQ!|&'!{t`!$h-15`fe!$I%&93!xz<!xi1!{f,_!{f,94O2!xv:6\!#;3'!{\2efd!{\-95O2S96!#9{+`!{K$=!{KW95!{K8!}3&!yp,xQ8i!|V&!~[4!t%'8~!#3'%{!#7N$!#=H'!#L5&fb!#Kr'!zV$KQ7[fJQ1efI!zV4`!#wb%96!#?b&Q8zQ94Q8hQ3xfbQ9!zW&}!#?z<OO!t1-!zW3Q!zR$Q!zM$I!zM&Q!zH%I!zH0!zB'!z<'!z6%Q8o!z$1!ywS?!yw3d!#6m$97O2S98!wQ?!yz8^!yz-9O2!ws:6\!#<5'!yz2dfc!yz/:O2S9;!yz,CQ4H!x&+!yzR:!#;D/9<!#Ca;8`Q8N!{0&!#6`3!t+'8{!y}&i!#<&%!#A]'JQ8uQ4p!yv+JQ7[fIQ1efH!yv4_!$;n%9;!#FX&Q8hQ99Q8MQ3xfaQ98Q9<f1Q8z!#Fq<OO!t2-!yw?H!yw1H!yw>Q3x!yo$!yf@!#B01!w7/8\O2S9=O2Q!#EhW!$3|09>!#B[Y!w+&!#JY%Q9=!#J\&Q8MQ8aQ8OQ3xf`Q8_Q9>!ui$h!#Jv<OO!t3-!w,?G!w,1G!w,6fFg0200S9?!vx&8p!tz&!#;E'n!#;1&Q8OQ8DQ7qQ3xf_Q8BQ8o!tz$M!#Lp<OO!#CA99@!t}4FfFO3S9A!u$,!s8&BQ1E!s5$O2S9CO2S9DO2Q1pQ4oQ9@O2Q9?Q9AQ9Dg020K!sv,!s@&BQ9Cg021l!sj&fE!{y'!}u'!#^U&!#^DVQ8pONeO4Q8lg023MfbfaQ!#XE$8TQ!#WeL!%@Gn3]Q!%^}/3]!#f'HS9E!%]#&MQ3ff1O2Q3h!#f64S9Ff0Q1TfkQ1UO2fkfK!#f?/!#W^M!vISQ9EQ!tL'j!tL%jfD!tL~!tL0!wos2L!%CWEQ!%CR$3bQ13!$NQ$3S9G!$aN&9H!xW-9H!xWKI!xW+f1!%CU$!%V_$!%CB$!%R:1!xe+Jf0!#`>&cQ2dfk!#`d$9KfjO2S9LO2Q9LfE!wU[O5O6!#ea$80O2g0252S9M!s5&O6Q8Gg025TS9NfbO1O!%R5$!%cE$!#^+/n0112c01!#|b$f0O1!sP-cOBOBi2n3sfE!s7$nOB!s-1Q55g027:S9OfY!$c7/!z_G!y6X!%Ir,3`!%HcC9P!y#$g!}]$!%H=%!%H\$!w{/S9Qf0fbfB!#b2\O6!v:4!#^b'!#>d$1[fWfV!#Aa+fT!%F1Pf;!%fA'!#6q$!sd'S!sf+TQ3:Q2VQ3E!$rY>f=Q1cf<Q1ef;!#;Z-ei2o2Rr!u4$oi2p2R!u@%p!vj$Z!s+$[!s+$\fPf0f4f3f1O9!sJ$i!sJ%i2q2Rc!s2$q!sV/i2r2MI!s2$r!s+$!#bY$!%lI$!#<O$!#Yk$4!s+$!#NS$!#Ng$!#N{$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!tp%J!s+$K!s+$L!s+$M!s+$N!s+$OQ10Q1g!#dZ%!s%0<!s%g!%|,5Q1|fRO1O!%|+1Q2]!xp%Q!%|0/|fVO1O1S9RQ!%|$-_Q1IfV!#uL-!%|9$9S!%iGJ9R!%{'0Q1_!$LE-S9T!sA%S9U!t:&O1S9!tA$!%{wMq!u8&Q9V!s^'!sa+|!sa&9Ug028YS9!|_$!uM&!%|P&!$XK$<O<!%|5&!%|&&9Sg029=S9XfWO1!#7D%1IfW!v'%!#:KnJ!%w-DIQ!%jn'S9YO7S9Z!#:;+Z!#5/D[!ue$!%uG/0O2Q1Nf0!%oL&9\Q2U!#5>0]f0fRf5!#5>&i2s4cst!~R%s!#4z$!%kv/!#:\%QQ2gO2fPO2S9^O2Q1TQ9^!#;N&2lfQfP!zC3W!xm%_Q1Jf!%V>,S9`!zR2W!zR09`O3S9a!zRL_!s?/!z7%!tH&b!z7WWO1Q9b!z7>Q9WfW!u,+!z2'W!z2+9`Q9`!s?&9`O2O<f4O4Q9aQ9XfX!z5/X!uf$2mfT!v{$!#x<%T!$TH1V!#x95!#D+H[Q!x\$Zf=!#:tY!x~'!%i|/Q!#A/$Q!#<4%g029b!#Ik$!xo3X!wM%cQ1JfQ!xo/d!xo2X!xo1dO3S9e!xoLc!xo5!tH&f!xoWXO1Q9f!xoBX!u,+!xo'X!xo,dQ9d!xo'd!xo$5O4Q9eQ9XfY!xo/Y!xo'U!xo%38!xh0W!xhZp-0!#F0&!s%%tQ1uQ1vQ1!#zc${!uG'|Q1}O1S9gO1S9hO2S9i!sJ09gO2S9jQ20O3O3Q2!t|$!&1_&!#5{'!$6U%5Q11f2O2S9kf!s;13O2S9lf3!$6h+S9mO4S9n!$#W`!%'|$!$6[$>O2S9o!#6M'p!&0rA!t$@g02;FS9q!uy$oQ2EO3Q2AQ2F!t,+r!t,DH!uFb4!|;+s!$&/&!$&#95O6S9tO7S9u!td[!t#96O6S9vQ9Y!$'S-!uNV3b!%ll09w!sz$O8!s$%!#;,@i2t4__x!#DP$ti2u4__x!#DX$u!s+$Wi2v4__p!sH%!{b5NQ1S!zU%x!#3z%2XQ1Jf!$7c-9yO3S9z!#5:+!zp${f5O2S9|Q1Mf7Q1Nf3!#<E%!sN&2ff4!#<^$4!s?&!}_/!s+2!#P#&t!s+$u!#P3$!s+$v!#P6%!#=Y%[!#6]$]!%oZ$9}Q1IfbO1f]f[f8f9f=f>!#H@%!#7tZ2O5Q1Wg02;iS9~!#=v%!&#e$fRO2!#49$9dO2g02<F!#Zp$!#8%2YO1O1S:0Q1JfR!vh-:1!#8%1Y!#8%/:1O3S:2!#8%J:0!#8%4!tH&3!#8%VYO1Q:3!#8%AY!u,+!#8%&Y!#8%':1Q:!s?':!s;$f6O4S:4Q:2Q9XfZ!#8+-Z!v0%5Q2m!#=[%S:6!yw&V!#={1X!$766:7!#Y^M1!#8969j!#7v&~!#7kA!#72D!#6RD!#5mD!#4Q,9w!~]G!~U%!~M/!ue09xQ9zQ9|!}E&3!}9:!}38!#^V$^!|v%:8Q1IfcO1f^f\!|v$>O7!|t_Q!y&0:5Q:6Q!x>I!#`D':8f^f>!#[fY!tUm9}f]f;!tU~!tUBIQ!#_106}f]O2S:9O2Q:9!$L=1!thTO7!#4]&[!#5@$O3Q1[Q5`!#Hc&!#5x'!s6%fS!#5x&:1!|^%SQ1<Q39Q2WQ!&0m+!%K<-3F!#[;,2O2S::!%J\1UQ!#5a%<Q3KQ!sE+!$xf03F!&:#+!sm%;!$xe'2WO2S:<Q3QfUQ3RfU!#7V2Z!#64$=Q1J!&@C-S:>!#7V1Z!#7V0>O3S:?!#7VK=!#7V4!tH&@!#7VV!yC$@!#7VAZ!u,+!#7V&Z!#7V+>Q:>!#7V&>O2O<f7O4Q:?Q9Xf[!#7S-[!#HY$nQ2p!$V}G2mf^!#|d$:A!#7z%^O2Q2x!#7z+!$_u&!#7z0Bg02=kS:Cf_!sf&D!sf&_O2S:E!si,5`fa!sI&F!sl3Gf3!&1@$:HQ2~f6!s3&IQ2vf9!s3&JQ3XQ5<i2w!&'x%!#>u$!$D|$!$UN-!$UHLwi2x!ss%2!%L,$x!|Z02!$|`33FQ:<!zt/Q:;!$|]$Q3m!|A$oO3S:KQ3q!s4$!&+C-1<Q:KQ:;!$|H2!&L8/T!&L8Y3s!s[+!&L/'Q3y!$%Q2P!$%Q+:LQ3:Q3xfSQ2VQ!&LA-T!}M1MQ3w!%f&=O!&LD6Q4!%uF%!$+,E!#|n/f=!$7O02VO2S:!$Q4&D!%q2%!%ym'!$Uv&:LO2!%q0%Q!&$]2!#}v0:M!t/+OQ4@!t7+::!$;B+<Q4HQ49!$'hM2W!s|+>Q!%{k$!&&]'YQ4KQ!%{#$Q!%~015YQ4:Q4RO4Q!%~t+M!%2b,!v4'!$#c&S:O!$'Z'<Q4^!&P[3Q4bQ4fQ4l!${qS:OQ!&$Z'!%jz&!t|+P!$088Q!$jv/RO4S:PO4S:QQ!&#c@!z%+!#8P/!va2S:RQ5Q!vd-H!vd$S:S!w]F!yI@:!yA:6AQ4Q!y'&!x,+<Q4s!x{+S:TO4f=Q4^!#n,4!${1,3mQ2V!%wm$::!%7'+Q4~Q2VQ!%w87!%uX2WO!%w%0:UO2S:V!#<X1V!#<X+57Q!sE+!%vZ?VO!%vZ2:W!#<h+!|~$XQ3QfVQ3RfV!#<h2[!#;F$YQ1J!#3/-S:Z!#<h1[!#<h0ZO3S:[!#<hKY!#<h4!tH&\!#<hV[O1Q:\!#<hA[!u,+!#<h&[!#<h+ZQ:Z!#<h&ZO2O<f8O4Q:[Q9Xf\!#<h-\!uf$3SQ3T!#<hJ!#<$$Q!#;s-2d!#;s']!#^p1:C!#<y%Q7~!sW,8A!sM3HQ2~Q:IQ2vQ!#<&$!%9y&efE!#do/!#<0_!#;}G!%zO1:!%}u3Q:W!%O81!%m,%2V!%m,'S:^Q5C!|O$!%z$-:^Q:W!#<B2!#z?-fU!#z9Y!#5t/!#5%,:!$OF&3MO2Q:SO4S:_!#4@$!~};Q5IQ!%wpI:O!#:0&V!#5g'!#76+:PO4Q4SQ!t?25K!#4>3Q5MQ5NQ!%v,V9!%H#&!%tp&Q4=Q!&=,$!&/\DQ1_!#J>-S:`O2S:a!uB+!#77$S:bQ4FQ4JO4S:c!#7u%!&7b$5K!&7;3O!%s>=:!%s>+:V!%s>+Q5`!&]Z&:d!~,$!$$K&!&GX-fV!&GRXS:e!vfId!vf<!ulF!%rv/Q5eQ2V!z2%1!%rq>!#Yr&S:!%rq8WQ3G!sF%g!s[0!$NR$:hO4S:i!#9^9!%rn?3H!~''hO4Q!sj+!$]z&3L!sk?W!%rn%!sb3!%rn:VQ3L!sW$!u9+W!%+]&4S:j!#:o'3MO2S:kQ3QQ3LQ5p!&M<+!#:x2\!#9V$lQ1J!#?~-S:m!#:x1\!#:x0mO3S:n!#:xKl!#:x4!tH&o!#:xV\O1Q:o!#:xA\!u,+!#:x&\!#:x+mQ:m!#:x&mO2O<f9O4S:pQ:nQ9Xf]!#:{-]!v0%qQ5:Q!&5@I!%%t$fO2S:r!#:P/!%%j$!s?$s!#Ov2tQ:C!#;G'u!#P_%aO2S:v!#;9,^!s]3w!#;<5!%t>%!#;'/S:x!#;-e!%tP$!#Ac/!vT0!vEP:rQ:tQ:uQ!u;8!#=Q+C!#=Q~!#=Q+!%tx7:XQ:k!}'-:dO2S:yO4Q:j!#Rd%5y!#4S%3S:zQ5{!#4a&!s|5:zQ!sa&!%tn/:e!#6TD!#;f%!%tn+!#6\TQ60Q!%r=J!t?+h!t?>!sR%:!$ox%Q:gO2Q!&Or,!tU%67!&K6469Q6:Q!%p$V[!%p$+!&7Q4!sV6!#==3!&gi-:{O2S:|!#?Y1S:}Q4vQ!&Ga,!&8H$67!&Ek5!#=:&!%mh1:Q3HO3Q:fO4Q:i!#L|,6GQ:aQ!%li2!#D`-1_Q:{Q!'0m+:~O2S;0O2S;1!#:@0Q:`!#6z&!#EK0!$79$y!#EB-!sb+!#M=61_!sq$!sW/S;2!#9E':aO2S;3Q3QQ:`Q3R!sS$!#9>0]O1O1S;4Q1J!#A?/;5!#9>1]!#9>/;5O3S;6!#9>J;4!#9>4!tH&7!#9>V]O1Q;7!#9>A]!u,+!#9>&]!#9>';5Q;5!s?&;5O2O<f:O4Q;6Q9Xf^!#9;-^!uf$!&'ML2m!#8Y&;8Q!#8O-2d!${0&;9!#8Y1;:Q:C!#9V&;;!#98%b!#cY-97!sZ3<!#6x5!$;LW!$:X,!$%p\!$'7$2DQ2EO3S;=O!'$2F;=!&1A1!#t@BQ11Q9\!$:}+1_!$#1/;>!$:{$;>!&1a%!vP+12Vf0fefH!#PZ~!#PZ;1_Q;3!~632!#PR2!%x_$:aO1Q!%xQ%;?Q6PQ:a!%xL0;?Q;2!&KT>fW!&KNf!#7i78Q1<Q5m!#6w'!#7q0S;@!#7t+:}!sU'lO2S;A!#7>EQ6YQ!%uF7!s~/!#8t7;1!#Q52!t?8]!&IZ46_Q6`Q!%s`C!&/:-!s8&e!#<H'!&/=66]!&D?H!xd&|!xd+Q;1!#P#,:~Q1!&D09fX!&D&Y;B!uTE!v~+!#O{%S;C!ueT!#Ox06qQ5lQ!%qR,!#Ox61_Q1_!'$Q-!#<>,;DO2S;!'%04Q6uQ5g!~e/FO2S;GQ3yO4S;H!#<j&g02>\!#Mh-!t$&!#;-+fWQ1SO2Q:~!%8I'!t\%SO2S;I!s6$!#DF070Q5c!t`/6xQ3wO4S;J!uu'S;K!#QN%XQ!s1'!t~$!ss46w!sb$Q!sb,!#P_%;H!#=i'5hO2S;LQ3QQ5gQ6zfYQ5UQ3RfY!#=p2_!#<N$MQ1J!'+B/;N!#=p1_!#=p0NO3S;O!#=pKM!#=p4!tH&P!#=pV_O1Q;P!#=pA!u,,!#=p&_!#=p+NQ;N!#=p&NO2O<f<O4S;QQ;OQ9Xf`!#=s-`!v0%R!%t4%!#=vI!#=]&SQ8U!#=v/!$~j$S;T!#=B2UQ:C!$x7&;V!#=v%dO2S;W!#P0,!#Pg2;X!#Ms=hfF!#:j~!%wS$!&2g'Q!v^0!vOP;SQ;UQ;VQ;XQ!#R$i4!#O_<6uQ;L!#f,-!~d$Q;HO3eQ;Ig02??fXO1O6Q;Df0!$e1%i!%ky%5lQ72O3S;YQ74Q5l!%xy,!t9/;Y!#Pb&~O2!#4>8k!tR1:O4!#PG/;B!#6~J!#:~%E!#O42!#7'GQ7:Q!%vf1!t?6x!ss,S;Z!#y9G;G!#>A5!&Ye&5^O4!t^$7?!&Bv47AQ7BQ!%u4$!#PP=!&4P5u!&4?8!tz?v!tr&!&@$+!&?o&6E!tr$AQ7?!&>mH71Q5h!%r/$;E!yh$!#=<,9~Q5g!$U^%!#=D,!&<A-fY!&<;Y!v7>5Z!v%,S;[!v+9;C!uvT!#9t&!zj2!y2J!{k%!v1&!%iJ0!yB;S;\!yE7Q7RQ!%rG'!sI$!%m}%!%rB'yO3S;]!%eA7;^!z;6^Q7_Q7aQ!%pO7!v`;!uV;6S!uV3!w-=f0!y};!%pJ&;]Q7dQ!%on3;^Q7f!sC$!%oi37gQ!%oS%;]Q2NQ!%oI+!v>+wO3f0O3!t1$!sA2z!sA&!zl+a!%o_$[!zu%O3f[!%o\NfCfB!%o`G!&#G05`!$71%!vd-!%nN%!%k4+n!#[R1!$'W%X!$'W/G!~o$!%p=2{!%u#+!si-2cf]Q3Ff^!#7L-S;_!sp%!s`$6cQ4H!&=+%O4!y/Q;_!uI3!&&V27EQ6l!&%~9!s|+7p!sd%7J!&&4%!&%''=Q7l!&%f'O4fDQ7ufCQ1efB!}}1!%mj0!xj+tO3S;`!%f>$!%X15x!#p4'4yO2S;aO2S;b!sU$!~x%f!%XF7!#EW1b!#D5$cQ1J!&Hm/;!$ax2b!#EW0dO3S;!$axK;!$ax5!tH&!$axWbO1Q;!$axBb!u,+!#EW&b!#EW+dQ;!$ax&;!$ax$?O4Q;eQ9Xfc!#ET-cO!$ax%_!$Ek%E!$Pe/a!#x_$;g!#DE0!#E|J!%NE$!#EB%f!$@m1h!#Eb%hO!$'53g!s^/!tO$i!$@e/i!{B&!s^1!#C_f2S;j!%nR6!#ur%z!}[%k!zu/;a!zu/!sX'f0O2S;l!zo0f\Q7{f\!zc3c!yA%mQ1J!&G`-S;n!zc2c!zc1nO3S;o!zcLm!zc5!tH&p!zcWcO1Q;p!zcBc!u,+!zc'c!zc,nQ;n!zc'n!zc$@O4Q;oQ9Xfd!zc/d!uf$!%cS$!z8J!yX&!yN/2d!yN:C!zI&!z-&hO2S;q!z-0j!s^8!#d%s!'OIDQ!#b[$!'Nf0f0fkfN!#NH~O2S;r!{}6f\O2S;s!{t%8:Q!%uL-f^f1O3S;!&n|-!$LQ$S!x`$!#V|$!%uA6f`O3S;u!%u;W;v!#>=2!%s`47K!%s`';w!#=&2a!}o%xO2!%^oV9~Q;x!#<g1!%^g>!%qO7!#Fx%2!%c/&:]f`!#IL-!uZA;wQ5d!u0Wf0!u/ig02?!#sb$!t&&O1S;yQ;yQ1_Q1J!&4G,2S;z!s3/{f_!#3/&<!|s&;yO2!#6-2f!#4d$|Q;z!#5w1f!#5w0zO3S;}!#5wK|!#5w4!t9&~!#5wVfO1Q;~!#5wAf!u,+!#5w&f!#5w+zQ;z!#5w&zO2O<fCO4S<0Q;}Q9Xfg!#5z-g!va$<1!%AVA2m!#<f&<2Q!#5<-2d!#5<7S<3Q:C!#67%S<4!#5z%iO2S<5!#5z/k!sd86!#5}/!#5wA!#q^>!#r;%F!$vL+!$rn&!#60D!y9+2!%#+,f0!#Es%Vf0fk!%?\%X!#5d,!#66R!#6&&8!t>$!|f';{O2Q6k!#>l%!#J^,1J!&:8-S<7!s3,O2S<!}Q%!%u:6faO3!%u1V!#3;3b!%WN26e!~R+!#5l0Q;9fbO2S<9!tk%:!%TOT9~Q<9!y\&;!#3j+!%TJ9S<<O4fIQ1c!%p&:!$$U&1[Q8A!$e;%:sfaO2S<=!t6&>Q<7O3S<!'fA$!vj0f0!vay!ur8!x\%a!x\/@!x\/!#6o2!v~0!v$Ddg02@=!#<6/<!&2@X<AQ<A!#<-D!uZ2<!%a#'!&Cv&!ur/<=O2S<B!#<;V<>!#:&[!xS&cQ8AQ!xu$f_Q<B!v1SfE!#9q2gO1O1S<C!yo$!#9q/g!#9q/!z6%D!#9qJ<C!#9q4!t9&E!#9qVgO1Q<E!#9qAg!u,+!#9q&g!#9q'<7Q<!'Z8$1Q<7O2O<fDO4S<FQ<DQ9Xfh!#9q-h!{9%GQ2mfd!#P?$<HQ;W!#PX/f!$z?6<I!#:G>!#9k&JQ!#9a-!%R$$!#9a5KQ:C!#:b%S<L!#:G%j!#Q'-5`fl!sa8M!#:D-!$xo/2!%3m29kf1Q9l!&C3C!$,LC2AQ2B!sx$s!$-/$<N!&4$3!%2:y=!#45'O!%/z&<PQ9tO!+<sP!u4$<N!u4$!$/e&!$}#b!|a%9TQ9yO!%bR${!%/K$HQ!+;E$JQ1J!+7j-!#6F,!+;Y:!$}L5n!%\|$nflQ1IfsO1f;fN!#q?%!#>BeQ!|70<GQ<HQ!{R><JQ<KQ<LQ!zG8!%J2U!&;,ED!z'bL!%7>d!+7E%F!$6fG2F!%Kw/!z%L!yu+!#Q;+0O2Q1Mf2Q2TO2!%L/0Q1J!+BB,2S<Q!#Um$<Q!%6`8!+BT0!t0+lO2flf=fOO4!yikg02A[S<R!$<Q%g02B<S<S!|?&2fQ1SO3S<TO!|R&fcQ1_Q9~Q2fQ8^O2Q;9!|1,g02BUS<U!$#,%Q2s!%N,,d!#~d&<V!$:%$<V!#63/g02C<S<W!sM&Q1T!tM&!vj%!s4$;!vx$NQ;T!+Oz$!sa-cS<X!$$4%Q<T!u6&8s!u6$!sL+DIS<Y!#au&!sL+2d!#Zv%fg!sR'Q5`!#ad'1Q;hQ11Q<Rfi!#cT$!v>,g!v>&Z!v>+j!v>'g!#[$%gO2O2!#Lv%!s2$!t2+<U!s:&Q2u!vG,9K!us%9K!#:y/Q<W!%eA%!v&$g!v80gQ2dfl!#;j%[!yr&[!vB0Q<X!sH&Q<!+CA&5`fm!sy&!vD+Q<Y!s;'!sN+2dfn!s9$fn!v?/n!#xe'2dfo!s3'f5Q1pQ33Q!+:U%!uv&ueO!%mi%!%h9%!s>$f=Q3!|-$!%@0&8!uV$f8!y1&!#A_2w!#@L$\Q1Jfp!|_/]!#An1w!#An0]O3S<!+EwK<\!#An4!tH&_!#AnVwO1Q<_!#AnAw!u,+!#An&w!#An+]Q<]!#An&]O2O<fTO4Q<^Q9Xfx!#Ak-x!uf$!%4/F!u6,!%M]99h!#;O$!s<%x!s+$zQ9jO3!%N/3!#C1%`g02Do!%K0$E!#c>$!~e$0O3!s$%!%=<$!t?$g02FA!%=e&i!%=n,~!sO$!t]+20Q<`!s`&!%=x-!%Ng3!#A~%m!%NN-f1Q9k!#B2E!#A0b7O2S<a!#9gG<aQ3^Q3b!#9g'!#;pC!s=8g02Fm!u+U3bQ2AQ2@!tL'6!#BxH<OQ2A!#Xz$g02GQ!sq'DO3Q<a!#C,,!#>5Y<P!tND3^Q!+;/,!#iR+`!%BMRQ!{_,MQ9xQ1Tf2!#3t&<TQ8W!#57%!#7u$3!#;5'f2O2f4!#7e,1MQ9{Q1Tf3!+:e&<bQ<b!#=a1!#Db7f0fBf{fCf9fHf[!#DO/^!#=X,!#=d:!#=R%i2y2H!%4^$yi2z2H!+Ij$zi2{2r!#\g${i2|2q!sJ%|i2}2H!+:}$}i2~2H!%D8$~i302H!tR$3!sP%zi312H4!s8$1i322r!s>$32i331q!s1$3i342H3!s2$4i352H2!s2$5i362H!tK$3!uM%y!s+$if>OUQ4o!#\d-Q8^Q<;Q<@!#\gVf0ON!#6e%ii373ms'pB0137O6Q;uf=O6Q7I!$:d,2cf`Q:]O2Q9M!s0&O6Q3F!#Y60cQ9Nfa!%yN:!&XZ3;`!&XZ:;b!&XZ8!#xU,;k!sc/!#x=-;l!sc0f\Q!#p5,;s!s]%8ZQ8[Q;tQ1N!$'s-Q!&f$-d!&V{$[!$/#$O3f^!#WPR!$-vGY!#YV/:!'->%7!&bw68J!$-o8[!$-o/pO4O!&WF36m!&uL'!#pk1`Q<cO2S<dO!$-c+7oQ4H!&bP%!#b0S!#EY$!u=,!&yh37kQ7s!&y8&!&h<2!s|'8P!$-c%r!$1l$!$/3'7nQ8c!&x]'O4fGQ7[fFQ1efE!#_n-Q!#kZ/!#kKC<2Q<3Q<4Q!#j=0!%deA!%SR-<`!%d?D!%d5-!#<V$f3Q9l!v$$!%c}kOO2S<e!#PZJ!#lOD<e!%cu4!s}`!%u?%E!srJ!%Uw-v!%aXH!#:R-!#Q%%B!%a@6!%V&$1N!#Po-!#Gv+4O2f6O2f8!#:57!#Ww=!s+$vf0Q8WQ1TfmQ1UO2Q1IfrO1fmfkf:f;f<fM!%`C/!#oH`!&hM%!s+$!#6r5!&1HBQ;Fg02H4!$X@,!$NZ9!$NN;8Q;:Q;;Q!$gh1!&m,B5t!'p7;2tf!'ow%!um-!v?[3!&0Z+Q;0g02H]Q:~!#M:2^!#Kp$fQ1J!$rx/<g!#M:1^!#M:0gO3S<h!#M:Kf!#M:4!tH&i!#M:V^O1Q<i!#M:A^!u,+!#M:&^!#M:+gQ<!'4\&<gO2O<f;O4Q<hQ9X!$X`$!#M:&_!#M:$m!+7_%!|8&[O!%cA0]!#T,/!#Cz%!#gq/!y\-!$~42v!yP$~Q1!$n4~!$n48g02J@!~w$GO2!$n>+;=!+[z&!$k2'3S<j!#KzHjQ3^Q!&>n'!$nKPg02JcQ2kO!z5$;>!$c=,<k!#Wt$<k!&&P%!#4A-f0fc!$Zg1!#3ea!&:$5:UQ9OfW!%'v9!%'j;AQ:BQ:DQ:G!#3-/9PQ9QQ!+]&&!u%z!#Cc'!&Mg$1[!#CK$O3fR!%V+Pf9!&;}'!#D;$!sd'Q!sf+R!%Uf'fTO!%+\&1_!%_Q-O2!%;f>f;Q1cf:Q1ef9!#@h-ei382E!yP$38i393RO'!s3$!#9D$o!s+$!&<M-!&;{/!s+$!&;u~!&;u~!&;u'i3:2I!sV$3!tX%Pf0O!u-%Po").
Qed.

Definition ncl (w0 : word) (nc : arr) : list word := upd (av16 nc 16) 0 w0.
Lemma ncl_length : forall w0 nc, length (ncl w0 nc) = 16%nat.
Proof. intros. unfold ncl. rewrite upd_length, av16_length. reflexivity. Qed.
Lemma ncl_zlength : forall w0 nc, Z.of_nat (length (u16s (ncl w0 nc))) = 32.
Proof. intros. rewrite u16s_length, ncl_length. reflexivity. Qed.
Lemma ncl_nth : forall w0 nc i, 1 <= i < 16 -> nth_error (ncl w0 nc) (Z.to_nat i) = Some (wz (arr_get nc i)).
Proof. intros w0 nc i Hi. unfold ncl. rewrite nth_error_upd_other by lia. apply av16_nth. lia. Qed.
Lemma upd_comm : forall {X} (l : list X) i j (x y : X), i <> j -> upd (upd l i x) j y = upd (upd l j y) i x.
Proof. intros X l. induction l as [|h l IH]; intros [|i] [|j] x y H; cbn [upd]; try reflexivity; [lia|]. f_equal. apply IH. lia. Qed.
Lemma ncl_write : forall m A w0 nc i (w : word) v,
  u8arr psegs m A (u16s (ncl w0 nc)) -> 1 <= i < 16 -> arr_len nc = 16 -> le2 w = le2 (wz v) ->
  u8arr psegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (u16s (ncl w0 (arr_set nc i v))).
Proof.
  intros m A w0 nc i w v ARR Hi Hn E.
  assert (EQ : u16s (ncl w0 (arr_set nc i v)) = u16s (upd (ncl w0 nc) (Z.to_nat i) w)).
  { unfold ncl. rewrite <- av16_upd by lia. rewrite (upd_comm (av16 nc 16) (Z.to_nat i) 0%nat) by lia. apply u16s_upd_le2. symmetry. exact E. }
  rewrite EQ. apply (u16arr_write psegs); [exact ARR|]. rewrite ncl_length. lia.
Qed.

Ltac nc_store ARR w0 nc A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (ncl w0 nc) idx (wa (A + 2 * idx)) ARR ltac:(rewrite ncl_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (ncl_write m0 A w0 nc idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "LNC" in pose proof (ncl_zlength w0 (arr_set nc idx v)) as LN;
      let LA := fresh "LNB" in pose proof (arr_len_set nc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Notation Wgc T N sp := [(T%Z, (T + 4 * N)%Z); (bv_unsigned sp + 8, bv_unsigned sp + 40)] (only parsing).

Definition gc_iter_post (T N n mc : Z) (w0 : word) (FC' DL nc' : arr)
    (ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a4 a5 a6 a7 pcx m',
    ms' = MS (gcR T (n + 1) (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wgc T N sp) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC' DL N)) /\ u8arr psegs m' (bv_unsigned sp + 8) (u16s (ncl w0 nc'))
    /\ ((pcx = 0x1ecc8 /\ n + 1 <= mc) \/ (pcx = 0x1ed14 /\ n = mc)).

Ltac gc_latch MU WM ARR NCA :=
  let K3 := fresh "K3" in
  zs2; zstep; br_cases K3;
  [ apply evt_done; unfold gc_iter_post, gcR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; right; split; [reflexivity| lia]
  | apply evt_done; unfold gc_iter_post, gcR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; left; split; [reflexivity| lia] ].

Lemma gc_iter : forall (T N n mc : Z) (w0 : word) (FC DL nc : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m T (u16s (avct FC DL N)) -> u8arr psegs m (bv_unsigned sp + 8) (u16s (ncl w0 nc)) -> mem_inv psegs m ->
  0 < T -> T + 4 * N <= bv_unsigned sp -> bv_unsigned sp + 40 < 2^63 ->
  0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 <= n <= mc -> mc < N -> 0 <= arr_get DL n <= 15 -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  evt psegs (gc_iter_post T N n mc w0
               (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL
               (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1)))
               ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (gcR T n (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ecc8) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ARR NCA MI RT0 SEP RSP RN LFC LDL LNC Rn Rmc Rl RNC.
  pose proof (munch_refl (Wgc T N sp) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  pose proof (u16arr_read psegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  unfold gcR. zs2. shl_norm. zs2. zs2. rewrite zx16_small by lia. zstep. br_cases K.
  -
    rewrite (proj2 (Z.eqb_eq _ 0) K).
    gc_latch MU WM ARR NCA.
  - rewrite (proj2 (Z.eqb_neq _ 0) K).
    set (len := arr_get DL n) in *.
    pose proof (RNC len ltac:(lia)) as Rc.
    pose proof (u16arr_read psegs m _ (ncl w0 nc) len _ (wa (bv_unsigned sp + 8 + len * 2)) NCA (ncl_nth w0 nc len ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDc.
    zs2. zs2. shl_norm. zs2. zs2. rewrite zx16_small by lia. zs2.
    nc_store NCA w0 nc (bv_unsigned sp + 8) len (wrap16 (arr_get nc len + 1)) ltac:(apply le2_wrap16; reflexivity).
    zs2.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (gc_brl (Z.to_nat (len - 1)) T n (mc + 1) (arr_get nc len) 0 len) end.
    1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ exact Rc. } 1:{ apply res_ok_0. lia. }
    rewrite <- bi_reverse_brl by lia.
    unfold gcR.
    ct_store_fc ARR FC DL N T n (wrap16 (bi_reverse (arr_get nc len) len)) ltac:(apply le2_wrap16; reflexivity).
    zs2.
    gc_latch MU WM ARR NCA.
Qed.

Lemma gc2_model' : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = gen_codes_loop2 f (bt_upd s t (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
        (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1).
Proof. intros until R. intros ER Hn. pose proof (gc2_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER Hn) as E. destruct (arr_get DL n =? 0); exact E. Qed.

Definition gc_loop_post (s : deflate_state) (t : tree_id) (T N mc : Z) (w0 : word) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a4 a5 a6 a7 FC' nc' m',
    ms' = MS (gcR T (mc + 1) (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ed14) fc None m' (seg_rom psegs)
    /\ munch (Wgc T N sp) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC' DL N)) /\ u8arr psegs m' (bv_unsigned sp + 8) (u16s (ncl w0 nc'))
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N.

Lemma gc_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N n mc : Z) (w0 : word) (FC DL nc HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (m0 : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m T (u16s (avct FC DL N)) -> u8arr psegs m (bv_unsigned sp + 8) (u16s (ncl w0 nc)) -> mem_inv psegs m ->
  munch (Wgc T N sp) m0 m -> wmono psegs m0 m ->
  0 < T -> T + 4 * N <= bv_unsigned sp -> bv_unsigned sp + 40 < 2^63 ->
  0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  Z.of_nat f = mc + 1 - n -> 0 <= n <= mc -> mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  R = gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n ->
  evt psegs (gc_loop_post s t T N mc w0 DL HP HL HM DP BC OL SL MC R ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (gcR T n (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ecc8) fc None m (seg_rom psegs)).
Proof.
  induction f as [|f IH]; intros until m; intros ARR NCA MI MU WM RT0 SEP RSP RN LFC LDL LNC Ef Rn Rmc RDL RNC ER.
  { exfalso. lia. }
  pose proof (gc2_model' s t FC DL HP HL HM DP BC OL SL MC f nc mc n R ER ltac:(lia)) as ER'. clear ER.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  set (FC' := if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) in *.
  set (nc' := if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) in *.
  assert (LFC' : arr_len FC' = N) by (subst FC'; destruct (arr_get DL n =? 0); [exact LFC| rewrite arr_len_set; exact LFC]).
  assert (LNC' : arr_len nc' = 16) by (subst nc'; destruct (arr_get DL n =? 0); [exact LNC| rewrite arr_len_set; exact LNC]).
  assert (RNC' : forall k, 1 <= k <= 15 -> 0 <= arr_get nc' k < 65536).
  { intros k Hk. subst nc'. destruct (arr_get DL n =? 0); [apply RNC; exact Hk|].
    destruct (Z.eq_dec (arr_get DL n) k) as [<-|NE]; [rewrite arr_get_set_same by (pose proof (RDL n ltac:(lia)); lia); apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RNC; exact Hk]. }
  pose proof (avct_zlength FC' DL N ltac:(lia)) as LCT'. pose proof (ncl_zlength w0 nc') as LNCZ'.
  call (gc_iter T N n mc w0 FC DL nc).
  1:{ exact ARR. } 1:{ exact NCA. } 1:{ exact MI. } 1:{ exact RT0. } 1:{ exact SEP. } 1:{ exact RSP. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
  1:{ exact Rn. } 1:{ exact Rmc. } 1:{ apply RDL. lia. } 1:{ exact RNC. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - eapply (IH s t T N (n + 1) mc w0 FC' DL nc' HP HL HM DP BC OL SL MC R m0);
      [eassumption| eassumption| eassumption| exact MU| exact WM| exact RT0| exact SEP| exact RSP| exact RN| exact LFC'| exact LDL| exact LNC'| lia| lia| exact Rmc| exact RDL| exact RNC'| exact ER'].
  - rewrite gc2_out in ER' by lia. subst n.
    apply evt_done. unfold gc_loop_post. do 6 eexists. exists FC', nc'. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER'| exact LFC'].
Qed.
