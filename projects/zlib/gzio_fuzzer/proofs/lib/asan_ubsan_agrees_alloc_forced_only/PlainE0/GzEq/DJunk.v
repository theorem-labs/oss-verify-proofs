(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Br_pat Br_qzd Br_qz Br_dpq DA_ParamsBr E_Inst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import DJFlush DJReset GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DJunk () := KReplay.lz_vm "#$TmI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C:!t9m7PlainE04GzEq5DJunk3DJRI47Corelib4Init5Logic3and00C!u_p@!u_&TaintCall2DQ!viq?!t0/Rel3INV!u<q4GzDA6Br_qzd5dinvqC!v]19Datatypes3fst!vz,7Numbers7BinNums1Z!v}s7!us&<!yY&ResetC!xK75proj1!xf82eq00I!uI;4bool!u-{Ad!{n-CheckK!tVA2C56Stdlib6ZArith6BinInt1Z2leK!w@?3!sD=8positive02!sKG3C!~j}7ds_wrap!uA@2!sD@1!tm~8ds_level!vFG!tW~e9ds_w_size!t3~<ds_hash!t6t!#3X'dpq8dinvq_ok!}R:x00!#6/~el3REL00!|f>tC!tN~el3WHI!#4a73not!xL~;ds_strstar!t5~e>ds_pending_out!w-<3add!tU~:!tU,!x=~Blk4SYMB!yH~Rel3HWI!t0~Rel5iv_ss!t2~Rel7iv_look!#4o~ds!t1$aheadK!#Cz;1K!#4%:!#>o85Fals!#F#~7DJReset9reset_REL!#3#78eq_ind_r!#@K<prod00K!sFA!#:Gq6ZIface>Z_STREAM_ERROR!t2q5Trees7tr_ini!#4m~>set_last_flush!#?B~set_strm!#5\~!t2%atus!#7/<ltb!tQ~?set!#8_/!#;$}!t9-!y9~>cset_data_typ!#Bo~8!t8$ms!uD~!uD&total!we~tate=!t8-in!t7~7!#@x$m!#5=w8MSG_NULL!t+x9Z_UNKNOWN!#4$~set_wrap!~r=op!sC>eq!#37~:GZIP_STATE!t4~:INIT!t4~!t4&!{Y$adler!t4q9!t4&Lz:crc32!#;]u!t1,<!u7$!t3x!{]&4Z_OK!u5{7lm!u0$!#C|9q!#D>3!#Y{21!#Bl76!#Bl$!u+{Cconfiguration_table!~r~!~r$hea!#NR~?set_windo!#Wq~!#>I+matches!t5~<set_sym_nex!#El~>!#CN&ic_len!vW~!vW$opt!t5~!t5+tree_fc!vV~!vV$bl!t8~!t8'@set_dyn_d!t:~!t:3l!t:~!t:&!{H$bi_vali!#ZN~:!t6&buf!#9Xw8arr_fill!#56~ds!w]~!w]07L_CODES!uD~!uD'!{7~!{7'7D!uD~!uD%=ds!~g~!~g-8B!wa&K!vN~!u=$i!#Zhz7arr_se!#:o~7!wO~!wO&9END_BLOCK!vCx6wrap16!#M<<mu!#3r~7ds!#C5$!tN<su!#Nd~3NIL!x'~9set_ins_!#_h~C!#DS'_avail!#H1~!#=M&!t=%lengt!uQ~!#_\%rev!t9~!t9&:!wq&e!#s]~e=set!#lJ+!vX~!vX$block_!#v%~t!#J\'!#w9~!#w9$D!z7%x_chain!y$~!y$&>set_nice!{T%!t8~!t8$good!t8~!t8%B!vb'lazy!t<~!t<%9MIN_MATCH!#9V=ax!|~~=ds_high_wat!#]Sr!x11ds_lit_buf!#Ujt!#yz24HWI4!vq<8max_spec!$,q8or!#vX>list02I4!t&&9micromega:ZM!s1';!t?%!uM$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!sp8!u|;1!wDB1I!sFA!w876VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u|=uni!t\?4ki!$%T$!t|D6!sJF5!sJF4K!ulL1!y`>5PExpr!|4F3Op2!tg8!sp23!sIE!zK>!w,$1!t[I!w4G3!t9<6option!upK3!yP<8B!t;&!sH6!}E-CZ!sT$Checker_sound!sXA=!sX0!sR6!|5&4fin!$1%82or!$FE=3min!s]<!$B0~;ds!#fx+!$27~eset9INV_re!#TBq!$B5-=!$B5$!$3G$q".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition DJR (x1 x2 : deflate_state) : Prop :=
  DQ x1 x2 /\ INV x1 /\ INV x2 /\ Br_qzd.dinvq x1 /\ Br_qzd.dinvq x2.

Lemma DJR_strm x1 x2 : DJR x1 x2 -> ds_strm x1 = ds_strm x2 /\ ds_status x1 = ds_status x2.
Proof.
  intros (D & _). pose proof (DQ_clean _ _ D) as EC.
  split; [apply (clean_eq_fieldT ds_strm _ _ EC) | apply (clean_eq_fieldT ds_status _ _ EC)]; reflexivity.
Qed.

Lemma cs0_avail : 0 <= cs_avail_in OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 /\ 0 <= cs_avail_out OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0.
Proof. split; cbn; lia. Qed.

Lemma DJR_init G1 G2 lv sg : 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  DJR (dinitG2_of G1 OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 lv sg) (dinitG2_of G2 OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 lv sg).
Proof.
  intros Hlv Hsg. unfold Z_FIXED in Hsg. unfold dinitG2_of. destruct cs0_avail as [Ai Ao].
  split; [apply dFg_DQg|].
  split; [apply dFg_INVg; first [assumption | lia]|].
  split; [apply dFg_INVg; first [assumption | lia]|].
  split; apply Br_qz.dinvq_init; assumption.
Qed.

(** deflate at any avail_out, 0 included (deflateParams' own deflate(Z_BLOCK) may meet a full [out]). *)
Lemma DJR_deflate_ge x1 x2 inb ao flush : DJR x1 x2 -> zlen inb < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (d_call x1 inb ao) flush) = snd (deflate_core (d_call x2 inb ao) flush)
  /\ ds_strm (fst (deflate_core (d_call x1 inb ao) flush)) = ds_strm (fst (deflate_core (d_call x2 inb ao) flush))
  /\ DJR (fst (deflate_core (d_call x1 inb ao) flush)) (fst (deflate_core (d_call x2 inb ao) flush)).
Proof.
  intros R HL HA Hfl. pose proof R as (D & I1 & I2 & Q1 & Q2).
  destruct (DJR_strm x1 x2 R) as [Es _].
  unfold d_call, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm. rewrite <- Es.
  set (zc := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x1) inb ao).
  change (Z.of_nat (length inb) < 2 ^ 31) in HL.
  assert (Hzc : dcall_wf zc) by (apply E_Inst.dcall_ok; [exact (Br_dpq.dinvq_zok _ Q1)|lia|lia]).
  assert (HL' : zlength (zc_input zc) < 2 ^ 31) by (apply E_Inst.dcall_len; lia).
  assert (HA' : zc_avail_out zc < 2 ^ 31) by (cbn; lia).
  pose proof (Br_dpq.dinvq_core x1 zc flush Q1 Hzc Hfl HL' HA') as (Q1' & _).
  pose proof (Br_dpq.dinvq_core x2 zc flush Q2 Hzc Hfl HL' HA') as (Q2' & _).
  set (c0 := cstrm_of_call zc) in *.
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (proj1 (proj1 Q1)) as DD1. pose proof (proj1 (proj1 Q2)) as DD2.
  assert (G1 : DC c0 (set_strm x1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm x2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm x1 c0) (set_strm x1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm x2 c0) (set_strm x2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm x1 x2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0) by (subst c0; rewrite cstrm_of_call_avail_out; cbn; lia).
  pose proof (INV_set_strm x1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm x2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel5 c0 (set_strm x1 c0) (set_strm x2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2))
                flush HS1 HS2 Du Iu1 Iu2 ltac:(unfold Z_BLOCK in Hfl; lia)) as (E & Dq & J1 & J2).
  split; [exact E|].
  split; [apply (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact Q1'|exact Q2'].
Qed.

Lemma DJR_deflate x1 x2 inb ao flush : DJR x1 x2 -> call_ok inb ao -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (d_call x1 inb ao) flush) = snd (deflate_core (d_call x2 inb ao) flush)
  /\ ds_strm (fst (deflate_core (d_call x1 inb ao) flush)) = ds_strm (fst (deflate_core (d_call x2 inb ao) flush))
  /\ DJR (fst (deflate_core (d_call x1 inb ao) flush)) (fst (deflate_core (d_call x2 inb ao) flush)).
Proof. intros R [HL HA] Hfl. apply DJR_deflate_ge; [exact R | exact HL | lia | exact Hfl]. Qed.

Lemma DJR_reset x1 x2 : DJR x1 x2 -> DJR (fst (deflateReset x1)) (fst (deflateReset x2)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DJunk ()) [] "#&DNp%1p%2p%3p%4p%5p%6p'2g0000S10Q10g001[S11f1f0O2g003>S1!s-$YS13f2f1O2Q!s7$5;S14f2O1Q12Q14f1!s0$g006_S15!s?%5f1O1O2O2O2Q11g008=S16!t5%8ZS17g0098S18f3O1O3Q!sB$Q17Q18f2O1O3O2f0Q13f4f3!tF$Q14f5!tA+4!s0&5!s:%5f4!t<,!sG$6!sQ+!s['5!s:%!sX$!te&!tD07!tV46!tV,4f8!sw+!s0'5f9!sw%8!sw'!sE$9!sE+:!sE%9O1!t<5;!t<4:!t</;!sk+=!sk%<!sk%!s9$>!s9%!s@$!s|1?!s|4>!s|,5f@!s_%@O1g00:[g00;6S19g00;PS1:g00<0S1;fB!sG$=XS1<O3S1=!tF$2g00>8S1>g00>TS1?g00?2S1@g00?WS1AO1O1S1Bg00@<S1CfB!u%%>Q!s2%g00A_S1DQ1@Q!sS'E!vV+2Q!t#$B=S1Fg00B[S1G!sh-!s2$Q1Dg00D?S1H!sk$!sn,IO1!wJ-9Q!yu$DdS1J!s^&!sV'!s%D!sp%!s{$K!s1'!s$,S1LO1S1MO3!t4+FIS1N!t4%MO3!zB%g00H1fBf1O2O3S1OQ1=Q!s+$f?Q13fDfC!sJ$IRS1PQ17p-0pB1000!s21!sA]!s%$PQ1:!s%$!s/+!tB$lS1Qf5f4f!~1$f0fKfJO8!vV$7g00KPS1Rf0g00KlS1SfLO1O2f7f1O1!t0%i201ipB1120!sx%MNS1T!v,%Q1GfKO1Q1FO3O1Q1>f3g00MgS1U!so%!ts'2!sS$!xb&ONS1VfLO1f0O2Q!tL&Q8S1WQ!s>%g00QUS1X!sj%O2O2f5!t_,!tZ/S;S1Yf3fK!v~$T^S1ZfK!s['O2O2i212pmpB0121O2i222ms!s4$!sB$33bnd!s5$3O2i241B!s3$4O2i251C!s3$5O2i261W!s3$6!}73F!}74E!}7,!xK~!vk$!xF1MfL!xF'!vs$Q1SfN!x<3!v[+Q!x2/M!x21Q1U!s`%!x,5Q1VfN!x$-Q!w{%NO1Q1X!s[%!wv<Q!wq$MO2Q1ZfM!wl/!wf'!w`'!wY'!wT'!wO'!ve{6!ve-NfM!ve4O!ve$8!veCN!ve5O!ve=O!ve5O!ve%O!veFN!ve%N!veU!{%3J!{%4I!{%X!w#?8!w#-PfO!w#4Q!w#$:!w#CP!w#5Q!w#=Q!w#5Q!w#%Q!w#FP!w#%P!w#O!vB`9f5!vB+QfP!vB4R!vB$;!vBCQ!vB5R!vB=R!vB5R!vB%R!vBFQ!vB%Q!vBM!z;3N!z;4M!z;=!v\?;f7!v\+SfR!v\4T!v\$=!v\CS!v\5T!v\=T!v\5T!v\%T!v\FS!v\%S!v\G!uwE<!|s$!uw%TfS!uw4U!uw$>!uwCT!uw5U!uw=U!uw5U!uw%U!uw+6!uw:4fT!uw%T!uwE!yM3R!yM4Q!yM-!vB<>f:f6!vB&VfU!vB4W!vB$@!vBCV!vB5W!vB=W!vB5W!vB%W!vB+!#9Q8Yf6fV!vB%V!vB?!uf<?!{}&1f0fWfV!uf4X!uf$A!ufCW!uf04Q1U!s`%!uf9X!uf5X!uf%X!uf+9!uf:7fW!uf%W!uf=!xz3V!xz4U!xz,!v14Af=f9f5!v1$YfX!v14Z!v1$C!v1CY!v106Q1U!s`%!v19Z!v15Z!v1%Z!v1+!#8#8Yf9fY!v1%Y!v17!uU3B!{J+0fZfY!uU4[!uU$D!uUCZ!uU07Q1U!s`%!uU9[!uU5[!uU%[!uU+<!uU::fZ!uU%Z!uU5!xX3Z!xX4Y!xX0!ux$Df@!#5b%0f\f[!ux4]!ux$F!uxC\!ux09Q1U!s`%!ux9]!ux5]!ux%]!ux+!#6y8Yf<f\!ux%\!ux/!uD&E!zo-]f\!uD4^!uD$G!uDC]!uD0:Q1U!s`%!uD9^!uD5^!uD%^!uD+?!uD:=f]!uD%!uo+O!}h4^!x64]!x6,QfGfC!#4h'_f^!uj4a!uj$J!ujC`!uj0=Q1U!s`%!uj9a!uj5a!uj%a!uj+B!uj:@f`!uj%`!uj/!u&0b!u&$K!u&Ca!u&0>Q1U!s`%!u&9b!u&5b!u&%b!u&+!#4x8YfAfa!u&%!uU+!wl3b!wl4a!#<R/!uP&d!uP$M!uPCd!uP0AQ1Ufe!uP=e!uP5e!uP%e!uP+!}y9YfDfd!uP%d!uP,!tZ1e!tZ0BQ1Uff!tZ=f!tZ5f!tZ%f!tZ+!}79YfEfe!tZ%!u,&!w&3f!w&4e!w&,!u$-g!u$0DQ1Ufh!u$=i!u$5i!u$%i!u$+!|M9YfHfh!u$%h!u$'!t&1j!t&5j!t&%j!t&+!{M9YfIfi!t&%!tU$!v&3j!v&4i!z-0!tP'l!tP5l!tP%l!tP+!zM9YfLfl!tP%!sQ$!s;&Mfm!s;%mO!#9i3n!tc4m!tc,YfOfo!sa%pO1g00V@fq!v^%>Q1FQ1UfqO1O2g00Wdfr!ut%>Q1Fg00YJS1[fr!sE&[2S1\Q1!t81sO1O3S1]!s;0r!s;%^!u4&4Q1]O1S1_!s4'^O1S1`!s4$5!sB&a!s1$!s?$bO2S1cO2S1d!tF%MS1e!#YI[!#]Kd!uQ0y!uQ%f!s;0x!s;%g!#8T2!sK0z!sK%!zq$!#^+CQ1fO!#I62Q1!|]=!sB$S1i!z31iQ1X!s\&O!#OM?Q1f!y9$!tE$!sS%O!#^1M!s-$6f[Q!wn^!wS?`!wS/g!vt0w!vt%j!wA5!u@$fb!w/Dg!w/6!#6h<!sB$S1k!w/1k!w/$f!w/Gg!w/&g!w/U!#j'$[gS1lpB0!tj$e!vs]_!sC$!sp&!v},j!v}0v!v}%m!v}5!u6$fa!v}Dj!v}6g!v}>gO1S1n!v}1n!v}$g!v}Gj!v}&j!v}MfS!vf%!vK?^!vK0V!vK'm!vK0u!vK%o!vK5!t\$f`!vKDm!vK6j!vK>jO1S1p!vK1p!vK$!#;/+X!vK:VQ1!#9I$!tE$!vKCQ1F!vD$!v;7]!v;0UQ1F!v<%o!v<0t!v<%q!v<5!tM$f_!v<Do!v</!#:Z$!sc&!v=:mO1S1r!v=1r!v=$!uh+fW!v=:UQ1!#;}$!tF$!v=;fK!v4-!v'$\!v'0TQ1FfLf0Q1qQ1]!uq5!t%$f^!uqDq!uq7o!uq>oO1S1s!uq1s!uq$!uD+fV!uq:TQ1q!uq&q!uq5fGQ1\Q1Qf[!u`0SQ1FfKfGQ1]Q1!#L~3!sp&f]!u`D]!u`7q!u`>qO1S1t!u`1t!u`$!u3+fU!u`:SQ1!#Op$!tF$!u^'S1ug00\Df[fWfSfOfKfGfsfrfCfjf`O;g00]o!x`$<!xf'!#>14g00^MS1v!{g'!s/&O2S1w!s\$wf1g00^mS1x!sA%fug00_MS1yO4Q!s;'g00a1S1zg00bMS1{g00d7S1|g00e[S1}!sq$0g00gAS1~Q1Cg00g^S20g00iIS21Q1|!t#$k0S22g00lZS23g00n>S24g00ohS25g011QS26fu!wD%2!s'$g0134S27!s0$4RS28O2!sA&!s'$S29O1S2:!sS'61S2;Q29g017US2<Q2:O1O2Q29n010!s#$20000S2=!u,$7g0182S2>Q1CQ2=O1Q1E!so$8OS2?g01:5S2@!sb1O2S2Ag01;[S2BQ26Q2AO1!st%Q!so&A!so,=AS2Cg01>dS2D!so3O2Q1BO2S2EO1S2Fg01@IS2GO4S2H!sR0!t-%wQ2>f0Q2GO2!wd-1AcS2If1O1f0!w}-f!s5$!um3Ji271xi281si293retn2001127000120128129O3S2K!~vJ6!yu2Q!ys+0!tZ,tQ!yi0Q1zQ1{Q1|Q!yU'Q!yP$Q20Q!yF%tQ22Q23Q24Q25Q26ft!y,/Q27O2Q!x{5LO1S2M!sI&;Q2LQ2<Q2M!xq%L!v&3N!w{1N!w{&Q2?Q!xb7OQ!x]&O!x]3O!s`+CQ!xS>PO1S2QQ!xN%R!xN22J!wO;S!#4=5!wd%!#4=82KO1S2T!#4=/2TQ1X!s\&!#6wA2!#p~$Q2!#q#,i2:1bpB012:g01CCS2UQ1:Q2>Q2G!zM$S2VO!$3$$!sG$]S2WQ2VO3g01D!|x$2W!#4V<!#4:&!y5,2I!y8Ev!y83v!y8GXO1S2Y!y8,X!y8$Y!y8%X!y83Z!xV1Z!y8B[!y8'[!y83[!y8GO1S2\O1!y7$!v&-\!s7$!sZ-101O3S2!#ex$_!}WM!}K2Q2IQ2FO1S2^!zR&_Q!#3}/!t6&`!z>7!#fc<!sB$S2a!z>1a!z>$!#fd+!#A&<2!#a[$Q2!#a\,!z9+DYS2bQ1Gg01FES2cQ2cg01GiS2dg01ITS2eg01K;S2fg01LcS2gg01NMS2hg01P4S2ig01Q[S2jg01SES2kg01U1S2lg01V]S2mg01XES2nQ2P!yO/og01YkS2p!#6r$[IS2qQ2!#D>$g01]4S2rQ1FO5O2S2sQ!sN'^WS2tQ2s!sN'`BS2u!sN+v!sN+aeS2wQ2v!sN'cNS2x!sN+yg01e2S2zg01fWS2{!s[%h4S2|Q2yQ2zO2g01iWS2}g01k<Q1D!$=[&2~O4O3!|$-!uK,30g01lXS31Q1EQ1JQ30!w:%S32Q!t3'm5S33Q32O1g01nXS34Q1N!s6$!t3+2g01o5S35O4O2S36!uL%Q33Q36!uG$Q!s[&6!s[/!uT&!ts$3!#96$!s%%7!#@3$38!s-&9!s-$Q1vQ!s1$!#3L2!s=+0f1!s4$8!s4/!st$!s4$g020TS3:g0229S3;g023hS3<g025TS3=g027?S3>g028eS3?g02:NS3@g02<9S3Ag02=aS3Bg02?QS3Cg02A;S3Dg02BeS3EQ!zM$Q2dQ2eQ2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2n!#5,A}!#5,2}!#5,E3FO1S3G!#5,'3FQ2<Q3G!w,$3F!#5,13H!#4K/3H!#5,@3I!#5,%3I!#5,1!s7%!#5,B!tv/J!y1&2qQ3J!y1%!|E,3K!sD'tQ3!$@~$Q!|;,3L!sD'wQ3L!sD&!|1+3MQ2z!zr%Q2|Q!s5$O2Q2}Q!{f?NQ!{a,!$81%S3O!sm&33Q3OO1!zz'O!zz0!{R'P!{R-P!{R0P!{R6f0O2f1O2f2O2f4!t_4!s'%34g02DS!sc,S3QO2Q!s'$!sL+i2;2p0i2<4goodi2=4lazy!#?%%;00012112<12=i2>1pi2?4nice!sG&>!sG';12?i2@5chain!#?g/112>12@S3!$5f$!#V7D!}=-0!}=?Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ!|Yk|!|Y3|!|YGSO1S3T!sI&;Q3S!|Y$T!xd%S!|Y3U!{w1U!|YBV!|Y'V!|Y3V!|YSW!|Y-W!|Y4X!|Y-X!|Y4Y!|Y-Y!|Y4Z!|Y1Z!|YH[!|Y-!$$]%S3\!|Y-\!|Y,\!|Y8]!|Y-]!|Y0]!|Y\!|G5!|17!{|7!{s9^O!#AB43!$>6<!sB$S3_!#AB/3_Q1X!s\&O!#^]@3^O2Q1ZQ3!$#7'O2f0!|w$!|o+!#;V6!}1'2!}1~!}1?p+01@!}42!s:$!}7G`O1S3a!sI&;Q3`!}7$a!yB%`!}73b!|U1b!}7Bc!}7'c!}73c!}7Sd!}7-d!}74e!}7-e!}74f!}7-f!}74g!}71g!}7Hh!}7-!#p~%S3i!}7-i!}7,i!}78j!}7-j!}70j!}7C5O!}7tS3kO1O2fd!#9pF!#9b~!#9bG~!#9b2~!{QGlO1S3m!sI&;Q3l!{Q$m!w\%l!{Q3n!zo1n!{QBo!{Q'o!{Q3o!{QSp!{Q-p!{Q4q!{Q-q!{Q4r!{Q-r!{Q4s!{Q1s!{QHt!{Q-t!{Q'u!{Q-u!{Q,u!{Q8v!{Q-v!{Q0vO!#9b~!#9b8S3wO!#9N5k!#9N=kO1S3x!#9N0xQ1X!s\&O2O2f\!#9N9ZQ3wO!#9N$w!#9N+i2A1z!sN$Af0!|`$!|X+!#9\8!|u+3!#9N~!#9N3B!#9N5B!|{GyO1S3z!sI&;Q3y!|{$z!y-%y!|{3{!|A1{!|{B|!|{'|!|{3|!|{S}!|{-}!|{4~!|{-~!|{340!|{,40!|{341!|{0!s5$!|{D42!|{,42!|{&43!|{,43!|{+!s1$!|{444!|{,44!|{/!s4%!|{2S45!|~+4O2!$tU$!|~]S46O1O2fh!#9=E!{8+2!{8~!{85A!{86A!{8F47O1S48!sI&;Q47Q2<Q48!vk$47!{8249!zV049!{8A4:!{8&4:!{82!s7%!{8N4;!{8,4;!{834<!{8,4<!{84=!{8-=!{84>!{81>!{8H?!{8-?!{8'@!{8-@!{8,@!{88A!{8-A!{80AO!#95=3!#99$!td7!{5M!#5B%!#8y/!{J%!#8y846O1S4C!#8y/4CQ1X!s\&O2!#U5;Yf^Q4!x:$ZQ4B!#8y+!#8t$!#8z'!#8t/~Q1C!#790!$$$'!#94$g02F8S4Dg02FUS4E!{}%f1Q2;!{|0E!{|6E!{|GFQ2<!tS&E!$z^$Q4!#^A24GO1Q1W!v]$!s[$H!u}$m!#3'C!tz$0!tz3D!tz6D!tzGI!tz,D!tz%S4JQ4I!t}3KO1S4L!xf2!sh$M!xd:GO1S4N!xd1N!xd$G!xd+e!ue8!sl&g02H>S4O!sq&P!sq1!#j:$!sl9g02IhS4QQ!u$$Q1FQ4EQ4KO1O4O!#Q{+1\!y$'Q4DQ4E!vR'!wQ%S4Rfl!wTBp+01C!{t&S4SO1S4TQ!v/'S4U!v21F!u7,!t1'V!#J{4S4W!s]04O!tf&!uu1O!xP/!ss%X!ss7YQ4Q!tx0!v+%!s6&O4S4ZO2S4[O2S4\O!tF$4RfPf1g02KKS4]!sS&E!zm&U!s3+[!{F'2S4^O2g02KmS4!$Ev$R!s\-4^O!%'A%!w,,!s>'S4`Q4^O!%2#&>Q4^!sH,!s],`!s;-3!{$$!sp+F!tf/F!tf+F!yy%!sd$!u9'G!xJ&Q!ts2!s>+!ts2!s>'S4aQ4H!ts/H!sH,!s],a!s;-!ts2H!t0+7p-!#4]17Q17g02LGS4bg02LgS4cg02MSS4dg02N?S4e!sI%NhS4f!s1%OQS4gQ!s%1g02P0S4hO1O1S4iO1S4jO1S4kO1S4lO1S4mO2S4nQ!sv'PO!s-%Q!#Qr$?!#9&&!t3$Q4kO2O3S4o!sV%!s<'jO2S4p!s4'hO2S4qO3O3S4rO3g02QYS4sO2Q4bQ4cQ4d!sd'n!sm1lO2S4tQ4rO3O3Q!sXA!tP+p!sj1iO2S4u!s:1gQ!uw$2S4vQ!tg%!s$%!t19!sZ+!#RO$!s<&t!s/'uQ4v!se-g02RES4wQ4c!xQ$!s$$g02ReS4x!s;$g02SES4y!sd$y!v|%ScS4zQ17f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g02TAS4{Q17O1O4O4g02T_S4|!s7$g02U=S4}g02UaS4~!s;'VLS50g02VkS51Q51g02WKS52g02WkS53Q!sQ&Q50Q!sG$Q!sB$XOS54!sB:Y3S55!sB;WS56!uT%ZBS5!{'%@Q1H!yX%1O2S58g02ZeS59g02[LS5:!sV%[o!sS$FO2S5;Q5;O3S5<!u\$\RS5=O7Q!tD9Q!t?$Q!t:&H!%81+O2S5>g02]2S5?Q5<O4Q5=O7O7Q!uQ<]YS5@!sB7f8O6!tNB>Q5?Q58!t4+O7g02^=S5AQ51O1Q4}!sd9!wI8!tq:!tQB8Q59Q!vn$!v,-!#q]$5B!s9'IO2S5CO3S5D!tz&!vwH@!sp+E!u_$D!vmC!s|BDg02^_S5F!vR,!sXBE!w#4Q!vzC!uNFAO2S5G!vW$>!tV+!s}_;Q5FQ5C!srnB!sr3!s[A!uC%E!vF'8!s$'g02_F!s_,2O2S5Hg02_hf0f2Q!$5M%WO!$5B'2`Zf0f2O2Q2WO3dg02aF!vR$Ff1O3O4S5Ii2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1pB012Ei2F4__x!$/h$Fi2G4__x3!s4$Gi2H4__x4!s4$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__p!sz%K!#<37!#=m'f5!#=e,f4!#=R+f6!s:'f5!#=9&!sZ'6Q1Wf3f4O2S5J!sc+2Q5J!#>7,5Jf6!sB,f6!sk&1R!s3$!#Cl&6O2S5KQ5K!tZ$f6!#M-&!s+>12E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0!#?e/J!#:T$!s2'f!#A3&JO1!#AG%JO1f3f6f2f4f5fFfGO<i2L7__arith!wu$Li2M2z4!s2$Mi2N2H!s2%Ni2O2z3!s2$Oi2P2H!s2%PO2i2Q2Hi!wQ$Q!s+$0Q1\Q4UQ4\Q4TQ!#;h%Q!#;[%Q!#:l%Q!#:c%!{tH;!{t+HQ5I!z7%!z'%!yz%Q4Mf0!u6'R2_H!tV$R!tV$WQ4[!x~$V!y>&!t_4zQ17f1O2S5L!td+!}q;4!~0\G!#5HH!~$%!#:W-!~_'!#:C83O6O8!v6;!}&%!|404Vf2!z#4Kf0fef2O1f2f1O!xH%L!x@4YQ4Z!si$X!}$,!vk4!#@|+!vw&2!#@w$!#@R&f2Q5LO4!w/xB!#7,1!sS@C!#<#,BQ5;O3!w:L4!w:JF!#4N32Q1>f0!%Xq$Rf1Q1Wf0!#Qp+3!~`:!we-!#OQ%FO1f1O4!wo5g02aeQ4SQ4_!#QN&F!#QG$5M!#SK$b?Q1WQ4HQ1D!#C,&!%Qx&2!s:'L!#WN&!#P$'2S5NO2g02b\Q5MQ5NQ2U!t+%O2O3O3O4!s$%S5O!#Qf&!#SP'Q4J!#L`%O2!#SKC!#Wq2C!#Wq5C!#WqE5P!#Wq+C!#DI&QO1S5R!#W]&!#WR;JO1S5S!#Sh/5SQ1X!s@$!wr&d!#WR>Q4O!sl&!$K}05T!x[,!sg54QQ!tk$!#WH%5Q!#WH-S5UeQ!s&$!w#7I!w#N5PO1S5V!u|DIO1S5W!u61W!u|$I!u|N!sl$X!sl1X!u|CV!u|-P!u|1YeQ5Yen0112:01!$IL$!{m$:!v55!#jS~Q1C!vh&Z!zE&;Q!z2%5Z!|J$5P!#^s15[!#i,/5!$MZ+!#ig75\!#ig%5\O!#ig0!s7%!#igM5]!#ig+5!$49%!#ig+5^!#ig+5!$2o$!#ig,5_!#ig+5_O!#ig15`!#ig/!s5$!#igC5a!#ig+5!%,^%S5b!#ig+5b!#ig'!s1$!#ig35c!#ig+5cO!#ig,!s4%!#ig23!#qr%2!#io$!td7!#ig6S5d!#\>&Q5dO1S5eQ1[!s1$!z}&k!|{C!zAG45!tg$3!#k\%0!toOfO1S5gQ!#e_/5e!#E:&S5h!~53!u>%!$zt05iQ1X!uM/c!#ap35j!~83!so%!$w\05kg02c6!sq@!~?$g!vf$fO1!vy$fO1!~I$f!~I1leQ5le!~5/1S!t%&!w?9!ud%!ty&YfaQ5!$|r%5!$|r,ei2S1cpB012Si2T1n!s1$Ti2U1l!s1$Ui2V1g!s1$Vf1f0!#o_'>01!#o_$A12A!sF$>!sF9>!sFH212>!uS2!$EK,Q2bQ1G!#4MJ2E!y'/m!~M-m!~M4n!~M-n!~M4o!~M-o!~M4p!~M1p!~MHq!~M-!$mW%S5r!~M-r!~M,r!~M8s!~M-s!~M0sO!$T08!$6D~!$6DL{!$6D2{O!#@HEtO1S5u!sI&;Q5tQ2<Q5u!#9L$t!#9L2v!#8j0vO!#9L@w!#9L&wO!#9L1wO!#9LQx!y}-x!y}4y!y}-y!y}4z!y}-z!y}4{!y}1{!y}H|!y}-|!y}'}!y}-}!y},}!y}8~!y}-~!y}0~O!$I$~!$I$M60O!$o,H!#3P,!$\{$!{t~!{tJz!{t3z!{tF61O1S6!sI';Q61Q2<Q62!wO$61!{t263!{:063!{tA64!{t&64!{t2!s7%!{tN65!{t,65!{t366!{t,66!{t367!{t,67!{t368!{t0!s5$!{tD69!{t,69!{t&6:!{t,6:!{t+!s1$!{t46;!{t,6;!{t/!s4%!{t~!{tM!$0n$!$,S0!|1%!#LC860O1S6=!#@C/6=Q1X!s\&O2!$sR?6<O2Q1ZQ6<!#?6,!#=Z12^!}XI2IQ2QO1S6>!u:62!%Sm<!sB$S6?!u:1?Q1X!s\&!u:C>!u:&>!u:=!$pr'2_O3S6@!#3zI!$qP'!$qH&6>!$q@$6AO3S6!$2H6!t&%!ws:@O1S6!$2H06C!ws$@!u_G!$2H%6!$2H,S6DeQ6DeQ2Vf0O6i2W1HpB212W!ux;1!%$6$VQ6AQ!${'/!$sT$6E!v:$]!v:M!sv'!$xkOs!#692s!#69FFO1S6!$jd+6FQ2<Q6!$$5$6!$3I26!$jd06!$jdA6!$jd&6!$jd26!$jdGO1S6J!$xk36J!$xk86K!yR7E!yR>EO1S6L!yR1L!yR$E!yR+!%42<6K!yR&K!|30;fsO1f`O6Q1ue!#^1&!s$%Q1\Q1_Q1dg02d]S6Mfsfjf`O3!s?$`Q1cQ6Mfrfff_!s:&aQ1bg02fHS6NfsfbO2Q6NfrfaO2!s{'i2X3Hlk!z`$Xi2Y3Hss!s3$Yi2Z2H!#i]$Zi2[2HS!s2$[!#K7,!v`%12!s/&!sF$Wi2\2HP!s2$\!sRE]2H!%%]$]!sRE^2H!&-k$^!sRE_1R!s1$_!sQ+1!sQ9!s+$1!sL7!#8Y$!sL-2!sLH3!sLH4!sLH5!sLH6!sL?2!v,$`3Hc2!s3$`i2a3Hc!#]h$ai2b2Q!#v%$bi2c2Q!#uG$c!w#Ed2I!s^%d!sREe2I!s~%e!sREf1!#iV$f!sQEg2!#x4%gi2h2!#xN%ho").
Qed.

(* ------------------------------------------------------------------------- *)
(* deflateParams                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rel_set_level W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_level s1 v) (set_level s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_level (clean s1) v = set_level (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_max_lazy_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_max_lazy_match s1 v) (set_max_lazy_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_max_lazy_match (clean s1) v = set_max_lazy_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_good_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_good_match s1 v) (set_good_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_good_match (clean s1) v = set_good_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_nice_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_nice_match s1 v) (set_nice_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_nice_match (clean s1) v = set_nice_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_max_chain_length W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_max_chain_length s1 v) (set_max_chain_length s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_max_chain_length (clean s1) v = set_max_chain_length (clean s2) v); rewrite EC; reflexivity
  | dsr; assumption ..].
Qed.
Lemma rel_set_strategy W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_strategy s1 v) (set_strategy s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_strategy (clean s1) v = set_strategy (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.

Lemma INV_set_matches s v : INV s -> INV (set_matches s v).
Proof. intros I; destruct I; constructor; dsr; assumption. Qed.
Lemma INV_dq_cfg s L st g lz n c : 0 <= st <= Z_FIXED -> INV s -> INV (Br_dpq.dq_cfg s L st g lz n c).
Proof. intros Hst I. unfold Br_dpq.dq_cfg. destruct I; constructor; dsr; assumption. Qed.
Lemma INV_set_strategy s v : 0 <= v <= Z_FIXED -> INV s -> INV (set_strategy s v).
Proof. intros Hv I. destruct I; constructor; dsr; assumption. Qed.

(** re-bound the chain by a unary chain fact (RefDeflSafeL1's [CHAINW]) *)
Lemma rel_rechain W C B bnd ms pm s1 s2 BH WS :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> CHAINW s1 BH BH WS ->
  REL W (fun p => C p /\ WS p) B BH ms pm s1 s2.
Proof.
  intros R I1 [CH CP]. pose proof (iv_hsize s1 I1) as HS. pose proof (iv_wsize s1 I1) as WSZ. pose proof (iv_wmask s1 I1) as WM.
  rewrite HS in CH. rewrite WSZ in CP. rewrite WM in CH, CP.
  destruct R as [RC RW RH RP [RCH RCP] RB RL RD RBL RMS RPM RG1 RG2 RG3]. constructor; try assumption.
  - eapply aeq_mono; [exact RP|]. intros p [Cp _]. exact Cp.
  - split.
    + intros h Hh. destruct (RCH h Hh) as [Rr [E|[_ Cv]]]; [split; [exact Rr|left; exact E]|].
      destruct (CH h Hh) as [E|[Bv Wv]]; [split; [exact Rr|left; exact E]|].
      split; [exact Rr|right; split; [lia|split; [exact Cv|exact Wv]]].
    + intros p [Cp Wp]. destruct (RCP p Cp) as [Rp [Rr [E|[_ Cv]]]]; [split; [exact Rp|split; [exact Rr|left; exact E]]|].
      destruct (CP p Wp) as [_ [E|[Bv Wv]]]; [split; [exact Rp|split; [exact Rr|left; exact E]]|].
      split; [exact Rp|split; [exact Rr|right; split; [lia|split; [exact Cv|exact Wv]]]].
Qed.

(** the level-0 hash fix-up ([Br_dpq.dpre]) related; the new chain bound comes from [dpre_chain] *)
Lemma REL_dpre W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> Br_qzd.dinvq s1 ->
  exists C' bnd', REL W C' B bnd' ms pm (Br_dpq.dpre s1) (Br_dpq.dpre s2)
    /\ ((ds_level s1 <> 0 -> bnd <= ds_strstart s1) -> bnd' <= ds_strstart s1)
    /\ INV (Br_dpq.dpre s1) /\ INV (Br_dpq.dpre s2).
Proof.
  intros R I1 I2 Q1. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  pose proof Q1 as (((D1 & _) & _) & QZ1).
  assert (El : ds_level s2 = ds_level s1) by (symmetry; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity).
  assert (Em : ds_matches s2 = ds_matches s1) by (symmetry; apply (clean_eq_fieldT ds_matches _ _ EC); intros; reflexivity).
  pose proof (iv_ss s1 I1) as Hss.
  destruct (Z.eq_dec (ds_level s1) 0) as [L0|L0].
  2:{ exists C, bnd. unfold Br_dpq.dpre. rewrite El.
      replace (ds_level s1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0). cbn [andb].
      split; [exact R|]. split; [intros H; exact (H L0)|]. split; assumption. }
  destruct (Br_dpq.dpre_chain s1 D1 QZ1 L0) as [WS CW]. revert CW.
  unfold Br_dpq.dpre. rewrite El, Em, L0. change (0 =? 0) with true. cbn [andb].
  destruct (Z.eqb_spec (ds_matches s1) 0) as [M0|M0]; cbn [negb]; intros CW.
  - exists (fun p => C p /\ WS p), (ds_strstart s1 - 1).
    split; [exact (rel_rechain _ _ _ _ _ _ _ _ _ _ R I1 CW)|]. split; [intros _; lia|]. split; assumption.
  - destruct (Z.eqb_spec (ds_matches s1) 1) as [M1|M1].
    + pose proof (rel_set_matches _ _ _ _ _ _ _ _ 0 (slide_hash_rel _ _ _ _ _ _ _ _ R I1 I2)) as R2.
      pose proof (INV_set_matches _ 0 (INV_slide_hash _ I1)) as J1.
      exists (fun p => C p /\ WS p), (ds_strstart s1 - 1).
      split; [exact (rel_rechain _ _ _ _ _ _ _ _ _ _ R2 J1 CW)|]. split; [intros _; lia|].
      split; [exact J1|exact (INV_set_matches _ 0 (INV_slide_hash _ I2))].
    + pose proof (rel_set_matches _ _ _ _ _ _ _ _ 0 (rel_clear_hash _ _ _ _ _ _ _ _ R I1)) as R2.
      exists (fun _ => False), 0. split; [exact R2|]. split; [intros _; lia|].
      split; [exact (INV_set_matches _ 0 (INV_clear_hash _ I1))|exact (INV_set_matches _ 0 (INV_clear_hash _ I2))].
Qed.

Lemma dpre_keep s :
  ds_high_water (Br_dpq.dpre s) = ds_high_water s /\ ds_strstart (Br_dpq.dpre s) = ds_strstart s
  /\ ds_lookahead (Br_dpq.dpre s) = ds_lookahead s /\ ds_pending (Br_dpq.dpre s) = ds_pending s
  /\ ds_pending_out (Br_dpq.dpre s) = ds_pending_out s /\ ds_lit_bufsize (Br_dpq.dpre s) = ds_lit_bufsize s
  /\ ds_sym_next (Br_dpq.dpre s) = ds_sym_next s.
Proof.
  unfold Br_dpq.dpre. destruct (_ && _); [destruct (_ =? 1)|]; unfold slide_hash, clear_hash; dsr; repeat split; reflexivity.
Qed.

(** the level change's setters and the strategy, from the fix-up's relation *)
Lemma DQ_cfg_tail W C B bnd ms pm u1 u2 L st g lz n c :
  REL W C B bnd ms pm u1 u2 -> (forall i, i < WHI u1 -> W i) -> (L <> 0 -> bnd <= ds_strstart u1) ->
  (forall i, ds_pending_out u1 <= i < ds_pending_out u1 + ds_pending u1 -> B i) -> SYMB B u1 ->
  HWI4 L (ds_lookahead u1) (ds_strstart u1) (ds_high_water u1) ->
  DQ (Br_dpq.dq_cfg u1 L st g lz n c) (Br_dpq.dq_cfg u2 L st g lz n c).
Proof.
  intros R HW Hb HP HS HH. exists W, C, B, bnd, ms, pm. unfold Br_dpq.dq_cfg.
  split; [apply rel_set_strategy, rel_set_max_chain_length, rel_set_nice_match, rel_set_good_match,
                rel_set_max_lazy_match, rel_set_level; exact R|].
  unfold WHI, SYMB, HWI in *. dsr. split; [exact HW|]. split; [exact Hb|]. split; [exact HP|]. split; [exact HS|exact HH].
Qed.

Definition DQI (x1 x2 : deflate_state) : Prop := DQ x1 x2 /\ INV x1 /\ INV x2.

(** deflateParams' state change after its flush ([Br_dpq.dp_set]) *)
Lemma DQI_dp_set s1 s2 L st :
  DQ s1 s2 -> INV s1 -> INV s2 -> Br_qzd.dinvq s1 -> 0 <= L <= 9 -> 0 <= st <= Z_FIXED ->
  (ds_level s1 = 0 -> L <> 0 -> ds_lookahead s1 = 0) ->
  DQI (Br_dpq.dp_set s1 L st) (Br_dpq.dp_set s2 L st).
Proof.
  intros D I1 I2 Q1 HL Hst Hlk. pose proof (DQ_clean _ _ D) as EC.
  assert (El : ds_level s2 = ds_level s1) by (symmetry; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity).
  destruct (Z.eq_dec (ds_level s1) L) as [EL|NL].
  - unfold Br_dpq.dp_set. rewrite El. replace (ds_level s1 =? L) with true by (symmetry; apply Z.eqb_eq; exact EL).
    cbn [negb]. split; [|split; apply INV_set_strategy; assumption].
    destruct D as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
    split; [apply rel_set_strategy; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
  - destruct (configuration_table L) as [[[g lz] n] c] eqn:EC4.
    rewrite (Br_dpq.dp_set_pre s1 L st g lz n c EC4 NL), (Br_dpq.dp_set_pre s2 L st g lz n c EC4 ltac:(rewrite El; exact NL)).
    destruct D as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    destruct (REL_dpre _ _ _ _ _ _ s1 s2 R I1 I2 Q1) as (C' & bnd' & R' & Hb' & J1 & J2).
    pose proof (dpre_keep s1) as (Ehw & Ess & Elk & Epd & Epo & Elb & Esn).
    split; [|split; apply INV_dq_cfg; assumption].
    apply (DQ_cfg_tail W C' B bnd' ms pm); [exact R'| | | | |]; unfold WHI, SYMB, HWI, HWI4 in *;
      rewrite ?Ehw, ?Ess, ?Elk, ?Epd, ?Epo, ?Elb, ?Esn.
    + exact HW.
    + intros _. apply Hb'. exact Hb.
    + exact HP.
    + exact HS.
    + destruct (Z.eq_dec (ds_level s1) 0) as [L0|L0].
      * right; left. apply Hlk; [exact L0|]. intros E; apply NL; lia.
      * destruct HH as [X|[X|X]]; [contradiction|right; left; exact X|right; right; exact X].
Qed.

Lemma strm_dp_set s L st : ds_strm (Br_dpq.dp_set s L st) = ds_strm s.
Proof.
  unfold Br_dpq.dp_set. transitivity (ds_strm (if negb (ds_level s =? L) then dparams_set_level s L else s)); [reflexivity|].
  destruct (negb _); [apply DA_ParamsBr.strm_dp_set_level|reflexivity].
Qed.

Lemma DJR_params x1 x2 ao lv sg : DJR x1 x2 -> 0 <= ao < 2 ^ 31 ->
  snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
  /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
     = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
  /\ DJR (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg)).
Proof.
  intros R HA. pose proof R as (D & I1 & I2 & Q1 & Q2).
  destruct (DJR_strm x1 x2 R) as [Es _].
  pose proof (Br_dpq.dparams_dinvq x1 lv sg ao Q1 ltac:(lia)) as QO1.
  pose proof (Br_dpq.dparams_dinvq x2 lv sg ao Q2 ltac:(lia)) as QO2.
  pose proof (Br_dpq.dpq_x0 x1 ao Q1) as Qy1. pose proof (Br_dpq.dpq_x0 x2 ao Q2) as Qy2.
  change (DA_ParamsBr.dp_x0 x1 ao) with (d_call x1 [] ao) in QO1, Qy1.
  change (DA_ParamsBr.dp_x0 x2 ao) with (d_call x2 [] ao) in QO2, Qy2.
  assert (Dy : DQ (d_call x1 [] ao) (d_call x2 [] ao)) by (unfold d_call; rewrite <- Es; apply DQ_set_strm; exact D).
  assert (Iy1 : INV (d_call x1 [] ao))
    by (apply INV_set_strm; [unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I1]).
  assert (Iy2 : INV (d_call x2 [] ao))
    by (apply INV_set_strm; [unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I2]).
  enough (H : snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
              /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
                 = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
              /\ DQI (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg))).
  { destruct H as (E & Est & Dq & J1 & J2). split; [exact E|]. split; [exact Est|].
    split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact QO1|exact QO2]. }
  pose proof (DQ_clean _ _ Dy) as ECy.
  pose proof Qy1 as (((Dw1 & Xw1) & _) & QZ1). pose proof Qy2 as (((Dw2 & _) & _) & _).
  pose proof (df_status _ Dw1) as Hcy1. pose proof (df_status _ Dw2) as Hcy2.
  destruct (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_valid_dec lv sg) as [[HL HS4]|HV].
  2:{ rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_bad _ lv sg Hcy1 HV), (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_bad _ lv sg Hcy2 HV).
      cbn [fst snd]. split; [reflexivity|]. split; [apply (clean_eq_fieldT ds_strm _ _ ECy); reflexivity|].
      split; [exact Dy|]. split; assumption. }
  rewrite (DA_ParamsBr.dp_core_level (d_call x1 [] ao) lv sg), (DA_ParamsBr.dp_core_level (d_call x2 [] ao) lv sg).
  rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_eq _ (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) sg Hcy1 HL HS4).
  rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_eq _ (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) sg Hcy2 HL HS4).
  set (L := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) in *.
  assert (Ef : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x2 [] ao) L sg = OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x1 [] ao) L sg)
    by (unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes; eqc_goal ECy; reflexivity).
  rewrite Ef. destruct (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x1 [] ao) L sg) eqn:EF.
  - pose proof (DJR_deflate_ge x1 x2 [] ao Z_BLOCK R
                  ltac:(change (Z.of_nat (length (@nil Z)) < 2 ^ 31); cbn [length Z.of_nat]; lia) ltac:(lia)
                  ltac:(unfold Z_BLOCK; lia))
      as (E & Est & (Dt & It1 & It2 & Qt1 & _)).
    destruct (deflate_core (d_call x1 [] ao) Z_BLOCK) as [t1 e1].
    destruct (deflate_core (d_call x2 [] ao) Z_BLOCK) as [t2 e2]. cbn [fst snd] in *. subst e2.
    pose proof (DQ_clean _ _ Dt) as ECt.
    destruct (e1 =? Z_STREAM_ERROR).
    { cbn [fst snd]. split; [reflexivity|]. split; [exact Est|]. split; [exact Dt|]. split; assumption. }
    assert (Ec : (negb (cs_avail_in (ds_strm t2) =? 0) || negb (ds_strstart t2 - ds_block_start t2 + ds_lookahead t2 =? 0))
                 = (negb (cs_avail_in (ds_strm t1) =? 0) || negb (ds_strstart t1 - ds_block_start t1 + ds_lookahead t1 =? 0)))
      by (eqc_goal ECt; reflexivity).
    rewrite Ec. clear Ec.
    destruct (negb (cs_avail_in (ds_strm t1) =? 0) || negb (ds_strstart t1 - ds_block_start t1 + ds_lookahead t1 =? 0)) eqn:EB.
    { cbn [fst snd]. split; [reflexivity|]. split; [exact Est|]. split; [exact Dt|]. split; assumption. }
    cbn [fst snd]. split; [reflexivity|].
    change (ds_strm (Br_dpq.dp_set t1 L sg) = ds_strm (Br_dpq.dp_set t2 L sg) /\ DQI (Br_dpq.dp_set t1 L sg) (Br_dpq.dp_set t2 L sg)). rewrite !strm_dp_set.
    split; [exact Est|].
    apply DQI_dp_set; try assumption.
    intros _ _. apply orb_false_iff in EB. destruct EB as [_ EB2]. apply negb_false_iff, Z.eqb_eq in EB2.
    pose proof Qt1 as ((DDt1 & _) & QZt1). exact (proj1 (Br_dpq.SWQ_flush t1 DDt1 QZt1 EB2)).
  - cbn [fst snd]. split; [reflexivity|].
    change (ds_strm (Br_dpq.dp_set (d_call x1 [] ao) L sg) = ds_strm (Br_dpq.dp_set (d_call x2 [] ao) L sg)
            /\ DQI (Br_dpq.dp_set (d_call x1 [] ao) L sg) (Br_dpq.dp_set (d_call x2 [] ao) L sg)).
    rewrite !strm_dp_set. split; [apply (clean_eq_fieldT ds_strm _ _ ECy); reflexivity|].
    apply DQI_dp_set; try assumption.
    intros Hl0 HL0. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes in EF. apply andb_false_iff in EF. destruct EF as [EF|EF].
    + exfalso. apply orb_false_iff in EF. destruct EF as [_ EF]. apply negb_false_iff, Z.eqb_eq in EF.
      rewrite Hl0 in EF. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.cfunc_id in EF. cbn in EF.
      destruct (Z.eqb_spec L 0); [contradiction|]. destruct (L <=? 3); discriminate EF.
    + apply negb_false_iff, Z.eqb_eq in EF.
      exact (proj1 (Br_dpq.SWQ_fresh _ (conj Dw1 Xw1) QZ1 EF)).
Qed.

(* ------------------------------------------------------------------------- *)
(* THE FRESH-JUNK LEMMA                                                      *)
(* ------------------------------------------------------------------------- *)


