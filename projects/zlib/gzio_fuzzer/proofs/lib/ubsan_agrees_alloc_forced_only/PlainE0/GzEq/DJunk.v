(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Br_pat Br_qzd Br_qz Br_dpq DA_ParamsBr E_Inst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import DJFlush DJReset GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DJunk () := KReplay.lz_vm "#$O^I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C:!t4h7PlainE04GzEq5DJunk3DJRI47Corelib4Init5Logic3and00C!uUk@!uU&TaintCall2DQ!vZl?!t'/Rel3INV!u2l4GzDA6Br_qzd5dinvqC!vN19Datatypes3fst!vk,7Numbers7BinNums1Z!vnn7!ui&<!y@&ResetC!x775proj1!xR82eq00I!uD;4bool!u%vAd!{P-CheckK!tQA2C56Stdlib6ZArith6BinInt1Z2leK!w6?3!sD=8positive02!sKG3C!~Gx7ds_wrap!u<@2!sD@1!thy8ds_level!v<G!tRz9ds_w_size!t-y<ds_hash!t1o!#35'dpq8dinvq_ok!}4:x00!#5Z|REL00!|H>tC!tI|WHI!#4973not!x8y;ds_strstar!t0z>ds_pending_out!vw<3add!tPy:!tP,!x%yBlk4SYMB!y/}HWI!t'|5iv_ss!t,|7iv_look!#48|lookaheadK!#Bn;1K!#3O:!#=w85Fals!#Dny7DJReset9reset_REL!~R88eq_ind_r!#?N<prod00K!sFA!#9Yl6ZIface>Z_STREAM_ERROR!t,l5Trees7tr_ini!#4;zset_last_flush!#>@yset_strm!#4}y!t,%atus!#6K<ltb!tLy?set!#7v/!#:5x!t4-!xxzcset_data_typ!#A^y8!t3$ms!u:~t_total!wQ}=!t3-in!t2y7!#?l$m!#4Yr8MSG_NULL!t#s9Z_UNKNOWN!#3I}wrap!~@=op!sC>eq!~]z:GZIP_STATE!t/zINIT!t/~e:!{6$adler!t/l9!t/&Lz:crc32!#:`p!t+,<!u,$!t-s!{:&4Z_OK!u'v7lm!t~$!#Ba9q!#B{3!#Wm21!#AV76!#AV$!u#vCconfiguration_table!~E~hea!#Lgy?set_windo!#Uc~;set_matches!t0y<set_sym_nex!#DG~static_len!vH~opt!t0~set_tree_fc!vG~bl!t3~ate@set_dyn_d!t5~!t5-l!t5~!z}&bi_vali!#X1z!t1&buf!#8er8arr_fill!#4Ryds!wI~!wI'7L_CODES!u:~!zl~!zl%7D!u:~e=ds!~5~!~5%8B!wM&K!v?y!u3$i!#XAu7arr_se!#9ry7!w;~te9END_BLOCK!v4s6wrap16!#KL<mu!#3;y7ds!#Am$!tI<su!#Loy3NIL!wozset_ins_!#],yC!#C-'_avail!#FU|@!t8,lengt!uGz!#\y$rev!t4~!#<I%inse!#p/z=set!#i:+!vI~block_!#rI}!#Hv$!#sT~eD!yq%x_chain!xg~!#Fh%nice!{1%!t3~good!t3~eB!vS'lazy!t7~e9MIN_MATCH!#8c=ax!|Vzds_high_wat!#Zzm!wu1ds_lit_buf!#SWo!#v324HWI4!vb<8max_spec!$%U8or!#rs>list02I4!t&&9micromega:ZM!s1';!t?%!uH$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!sp8!u|;1!wDB1I!sFA!w876VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u|=uni!t\?4ki!#}j$!t|D6!sJF5!sJF4K!ulL1!y`>5PExpr!|4F3Op2!tg8!sp23!sIE!zK>!w,$1!t[I!w4G3!t9<6option!upK3!yP<8B!t;&!sH6!}E-CZ!sT$Checker_sound!sXA=!sX0!sR6!|5&4fin!$,?82or!$Ah=3min!s]<!$=]y;ds!#de+!$-H~INV_re!#S#l!$=b-=!$=b$!$/S$q".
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

Lemma cs0_avail : 0 <= cs_avail_in DInstance.cs0 /\ 0 <= cs_avail_out DInstance.cs0.
Proof. split; cbn; lia. Qed.

Lemma DJR_init G1 G2 lv sg : 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  DJR (dinitG2_of G1 DInstance.cs0 lv sg) (dinitG2_of G2 DInstance.cs0 lv sg).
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
  unfold d_call, DInstance.call_strm. rewrite <- Es.
  set (zc := DInstance.dcall (ds_strm x1) inb ao).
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
  ltac2:(KReplay.run1z (kr_t_DJunk ()) [] "#&D9p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g001VS11f1f0O2g0034S1!s-$OS13f2f1O2Q!s7$4lS14f2O1Q12Q14f1!s0$g006KS15!s?%5f1O1O2O2O2Q11g007dS16!t5%8AS17g008_S18f3O1O3Q!sB$Q17Q18f2O1O3O2f0Q13f4f3!tF$Q14f5!tA+4!s0&5!s:%5f4!t<,!sG$6!sQ+!s['5!s:%!sX$!te&!tD07!tV46!tV,4f8!sw+!s0'5f9!sw%8!sw'!sE$9!sE+:!sE%9O1!t<5;!t<4:!t</;!sk+=!sk%<!sk%!s9$>!s9%!s@$!s|1?!s|4>!s|,5f@!s_%@O1g00:=g00:XS19g00;2S1:g00;RS1;fB!sG$=5S1<O3S1=!tF$2g00=US1>g00>1S1?g00>OS1@g00?4S1AO1O1S1Bg00?YS1CfB!u%%>Q!s2%g00A7S1DQ1@Q!sS'E!vV+2Q!t#$AUS1Fg00B3S1G!sh-!s2$Q1Dg00CRS1H!sk$!sn,IO1!wJ-9Q!yu$D7S1J!s^&!sV'!s%D!sp%!s{$K!s1'!s$,S1LO1S1MO3!t4+EWS1N!t4%MO3!zB%g00G:fBf1O2O3S1OQ1=Q!s+$f?Q13fDfC!sJ$HVS1PQ17p-0pB1000!s21!sA]!s%$PQ1:!s%$!s/+2g00I0S1Qf5f4f!~1$f0fKfJO8!vV$7g00JOS1Rf0g00JkS1SfLO1O2f7f1O1!t0%i201ipB1120!sx%LHS1T!v,%Q1GfKO1Q1FO3O1Q1>f3g00LaS1U!so%!ts'2!sS$!xb&NCS1VfLO1f0O2Q!tL&OhS1WQ!s>%g00PES1X!sj%O2O2f5!t_,!tZ/QfS1Yf3fK!v~$SDS1ZfK!s['O2O2i212pmpB0121O2i222ms!s4$!sB$33bnd!s5$3O2i241B!s3$4O2i251C!s3$5O2i261W!s3$6!}73F!}74E!}7,!xK~!vk$!xF1MfL!xF'!vs$Q1SfN!x<3!v[+Q!x2/M!x21Q1U!s`%!x,5Q1VfN!x$-Q!w{%NO1Q1X!s[%!wv<Q!wq$MO2Q1ZfM!wl/!wf'!w`'!wY'!wT'!wO'!ve{6!ve-NfM!ve4O!ve$8!veCN!ve5O!ve=O!ve5O!ve%O!veFN!ve%N!veU!{%3J!{%4I!{%X!w#?8!w#-PfO!w#4Q!w#$:!w#CP!w#5Q!w#=Q!w#5Q!w#%Q!w#FP!w#%P!w#O!vB`9f5!vB+QfP!vB4R!vB$;!vBCQ!vB5R!vB=R!vB5R!vB%R!vBFQ!vB%Q!vBM!z;3N!z;4M!z;=!v\?;f7!v\+SfR!v\4T!v\$=!v\CS!v\5T!v\=T!v\5T!v\%T!v\FS!v\%S!v\G!uwE<!|s$!uw%TfS!uw4U!uw$>!uwCT!uw5U!uw=U!uw5U!uw%U!uw+6!uw:4fT!uw%T!uwE!yM3R!yM4Q!yM-!vB<>f:f6!vB&VfU!vB4W!vB$@!vBCV!vB5W!vB=W!vB5W!vB%W!vB+!#9Q8Yf6fV!vB%V!vB?!uf<?!{}&1f0fWfV!uf4X!uf$A!ufCW!uf04Q1U!s`%!uf9X!uf5X!uf%X!uf+9!uf:7fW!uf%W!uf=!xz3V!xz4U!xz,!v14Af=f9f5!v1$YfX!v14Z!v1$C!v1CY!v106Q1U!s`%!v19Z!v15Z!v1%Z!v1+!#8#8Yf9fY!v1%Y!v17!uU3B!{J+0fZfY!uU4[!uU$D!uUCZ!uU07Q1U!s`%!uU9[!uU5[!uU%[!uU+<!uU::fZ!uU%Z!uU5!xX3Z!xX4Y!xX0!ux$Df@!#5b%0f\f[!ux4]!ux$F!uxC\!ux09Q1U!s`%!ux9]!ux5]!ux%]!ux+!#6y8Yf<f\!ux%\!ux/!uD&E!zo-]f\!uD4^!uD$G!uDC]!uD0:Q1U!s`%!uD9^!uD5^!uD%^!uD+?!uD:=f]!uD%!uo+O!}h4^!x64]!x6,QfGfC!#4h'_f^!uj4a!uj$J!ujC`!uj0=Q1U!s`%!uj9a!uj5a!uj%a!uj+B!uj:@f`!uj%`!uj/!u&0b!u&$K!u&Ca!u&0>Q1U!s`%!u&9b!u&5b!u&%b!u&+!#4x8YfAfa!u&%!uU+!wl3b!wl4a!#<R/!uP&d!uP$M!uPCd!uP0AQ1Ufe!uP=e!uP5e!uP%e!uP+!}y9YfDfd!uP%d!uP,!tZ1e!tZ0BQ1Uff!tZ=f!tZ5f!tZ%f!tZ+!}79YfEfe!tZ%!u,&!w&3f!w&4e!w&,!u$-g!u$0DQ1Ufh!u$=i!u$5i!u$%i!u$+!|M9YfHfh!u$%h!u$'!t&1j!t&5j!t&%j!t&+!{M9YfIfi!t&%!tU$!v&3j!v&4i!z-0!tP'l!tP5l!tP%l!tP+!zM9YfLfl!tP%!sQ$!s;&Mfm!s;%mO!#9i3n!tc4m!tc,YfOfo!sa%pO1g00Tafq!v^%>Q1FQ1UfqO1O2g00V@fr!ut%>Q1Fg00WaS1[fr!sE&YDS1\Q1!t81sO1O3S1]!s;0r!s;%^!u4&4Q1]O1S1_!s4'^O1S1`!s4$5!sB&a!s1$!s?$bO2S1cO2S1d!tF%_S1e!#YI[!#]Kd!uQ0y!uQ%f!s;0x!s;%g!#8T2!sK0z!sK%!zq$!#^+CQ1fO!#I62Q1!|]=!sB$S1i!z31iQ1X!s\&O!#OM?Q1f!y9$!tE$!sS%O!#^1M!s-$6f[Q!wn^!wS?`!wS/g!vt0w!vt%j!wA5!u@$fb!w/Dg!w/6!#6h<!sB$S1k!w/1k!w/$f!w/Gg!w/&g!w/U!#j'$Z9S1lpB0!tj$e!vs]_!sC$!sp&!v},j!v}0v!v}%m!v}5!u6$fa!v}Dj!v}6g!v}>gO1S1n!v}1n!v}$g!v}Gj!v}&j!v}MfS!vf%!vK?^!vK0V!vK'm!vK0u!vK%o!vK5!t\$f`!vKDm!vK6j!vK>jO1S1p!vK1p!vK$!#;/+X!vK:VQ1!#9I$!tE$!vKCQ1F!vD$!v;7]!v;0UQ1F!v<%o!v<0t!v<%q!v<5!tM$f_!v<Do!v</!#:Z$!sc&!v=:mO1S1r!v=1r!v=$!uh+fW!v=:UQ1!#;}$!tF$!v=;fK!v4-!v'$\!v'0TQ1FfLf0Q1qQ1]!uq5!t%$f^!uqDq!uq7o!uq>oO1S1s!uq1s!uq$!uD+fV!uq:TQ1q!uq&q!uq5fGQ1\Q1Qf[!u`0SQ1FfKfGQ1]Q1!#L~3!sp&f]!u`D]!u`7q!u`>qO1S1t!u`1t!u`$!u3+fU!u`:SQ1!#Op$!tF$!u^'S1ug00ZVf[fWfSfOfKfGfsfrfCfjf`O;g00\<!x`$<!xf'!#>14g00\ZS1v!{g'!s/&O2S1w!s\$wf1g00]:S1x!sA%fug00]ZS1yO4Q!s;'g00_9S1zg00`PS1{g00b5S1|g00cTS1}!sq$0g00e5S1~Q1Cg00eRS20g00g8S21Q1|!t#$hZS22g00j?S23g00k^S24g00mCS25g00ngS26fu!wD%2!s'$g010ES27!s0$1^S28O2!sA&!s'$S29O1S2:!sS'38S2;Q29g014WS2<Q2:O1O2Q29n010!s#$20000S2=!u,$7g0154S2>Q1CQ2=O1Q1E!so$5QS2?g0172S2@!sb1O2S2Ag018SS2BQ26Q2AO1!st%Q!so&A!so,:4S2Cg01;RS2D!so3O2Q1BO2S2EO1S2Fg01=2S2GO4S2H!sR0!t-%wQ2>f0Q2GO2!wd-1>GS2If1O1f0!w}-f!s5$!um3Ji271xi281si293retn2001127000120128129O3S2K!~vJ6!yu2Q!ys+0!tZ,tQ!yi0Q1zQ1{Q1|Q!yU'Q!yP$Q20Q!yF%tQ22Q23Q24Q25Q26ft!y,/Q27O2Q!x{5LO1S2M!sI&;Q2LQ2<Q2M!xq%L!v&3N!w{1N!w{&Q2?Q!xb7OQ!x]&O!x]3O!s`+CQ!xS>PO1S2QQ!xN%R!xN22J!wO;S!#4=5!wd%!#4=82KO1S2T!#4=/2TQ1X!s\&!#6wA2!#p~$Q2!#q#,i2:1bpB012:g01?bS2UQ1:Q2>Q2G!zM$S2VO!$3$$:g01@<S2WQ2VO3g01@\!sQ$W!#4V<!#4:&!y5,2I!y8Ev!y83v!y8GXO1S2Y!y8,X!y8$Y!y8%X!y83Z!xV1Z!y8B[!y8'[!y83[!y8GO1S2\O1!y7$!v&-\!s7$!sZ-101O3S2!#ex$_!}WM!}K2Q2IQ2FO1S2^!zR&_Q!#3}/!t6&`!z>7!#fc<!sB$S2a!z>1a!z>$!#fd+!#A&<2!#a[$Q2!#a\,!z9+A8S2bQ1Gg01B_S2cQ2cg01D>S2dg01EdS2eg01GFS2fg01HiS2gg01JNS2hg01L0S2ig01MRS2jg01O7S2kg01P^S2lg01RES2mg01ShS2nQ2P!yO/og01UIS2p!#6r$VbS2qQ2!#D>$g01XHS2rQ1FO5O2S2sQ!sN'YfS2tQ2s!sN'[LS2u!sN+v!sN+\jS2wQ2v!sN'^NS2x!sN+yg01_mS2zg01aMS2{!s[%beS2|Q2yQ2zO2g01dCS2}g01ecQ1D!$=[&2~O4O3!|$-!uK,30g01g:S31Q1EQ1JQ30!w:%S32Q!t3'gWS33Q32O1g01i5S34Q1N!s6$!t3+2g01iRS35O4O2S36!uL%Q33Q36!uG$Q!s[&6!s[/!uT&!ts$3!#96$!s%%7!#@3$38!s-&9!s-$Q1vQ!s1$!#3L2!s=+0f1!s4$8!s4/!st$!s4$g01jlS3:g01lLS3;g01n6S3<g01o]S3=g021CS3>g022dS3?g024HS3@g025nS3Ag027QS3Bg029<S3Cg02:aS3Dg02<FS3EQ!zM$Q2dQ2eQ2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2n!#5,A}!#5,2}!#5,E3FO1S3G!#5,'3FQ2<Q3G!w,$3F!#5,13H!#4K/3H!#5,@3I!#5,%3I!#5,1!s7%!#5,B!tv/J!y1&2qQ3J!y1%!|E,3K!sD'tQ3!$@~$Q!|;,3L!sD'wQ3L!sD&!|1+3MQ2z!zr%Q2|Q!s5$O2Q2}Q!{f?NQ!{a,!$81%S3O!sm&33Q3OO1!zz'O!zz0!{R'P!{R-P!{R0P!{R6f0O2f1O2f2O2f4!t_4!s'%34g02=o!sc,S3QO2Q!s'$!sL+i2;2p0i2<4goodi2=4lazy!#?%%;00012112<12=i2>1pi2?4nice!sG&>!sG';12?i2@5chain!#?g/112>12@S3!$5f$!#V7D!}=-0!}=?Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ!|Yk|!|Y3|!|YGSO1S3T!sI&;Q3S!|Y$T!xd%S!|Y3U!{w1U!|YBV!|Y'V!|Y3V!|YSW!|Y-W!|Y4X!|Y-X!|Y4Y!|Y-Y!|Y4Z!|Y1Z!|YH[!|Y-!$$]%S3\!|Y-\!|Y,\!|Y8]!|Y-]!|Y0]!|Y\!|G5!|17!{|7!{s9^O!#AB43!$>6<!sB$S3_!#AB/3_Q1X!s\&O!#^]@3^O2Q1ZQ3!$#7'O2f0!|w$!|o+!#;V6!}1'2!}1~!}1?p+01@!}42!s:$!}7G`O1S3a!sI&;Q3`!}7$a!yB%`!}73b!|U1b!}7Bc!}7'c!}73c!}7Sd!}7-d!}74e!}7-e!}74f!}7-f!}74g!}71g!}7Hh!}7-!#p~%S3i!}7-i!}7,i!}78j!}7-j!}70j!}7C5O!}7tS3kO1O2fd!#9pF!#9b~!#9bG~!#9b2~!{QGlO1S3m!sI&;Q3l!{Q$m!w\%l!{Q3n!zo1n!{QBo!{Q'o!{Q3o!{QSp!{Q-p!{Q4q!{Q-q!{Q4r!{Q-r!{Q4s!{Q1s!{QHt!{Q-t!{Q'u!{Q-u!{Q,u!{Q8v!{Q-v!{Q0vO!#9b~!#9b8S3wO!#9N5k!#9N=kO1S3x!#9N0xQ1X!s\&O2O2f\!#9N9ZQ3wO!#9N$w!#9N+i2A1z!sN$Af0!|`$!|X+!#9\8!|u+3!#9N~!#9N3B!#9N5B!|{GyO1S3z!sI&;Q3y!|{$z!y-%y!|{3{!|A1{!|{B|!|{'|!|{3|!|{S}!|{-}!|{4~!|{-~!|{340!|{,40!|{341!|{0!s5$!|{D42!|{,42!|{&43!|{,43!|{+!s1$!|{444!|{,44!|{/!s4%!|{2S45!|~+4O2!$tU$!|~]S46O1O2fh!#9=E!{8+2!{8~!{85A!{86A!{8F47O1S48!sI&;Q47Q2<Q48!vk$47!{8249!zV049!{8A4:!{8&4:!{82!s7%!{8N4;!{8,4;!{834<!{8,4<!{84=!{8-=!{84>!{81>!{8H?!{8-?!{8'@!{8-@!{8,@!{88A!{8-A!{80AO!#95=3!#99$!td7!{5M!#5B%!#8y/!{J%!#8y846O1S4C!#8y/4CQ1X!s\&O2!#U5;Yf^Q4!x:$ZQ4B!#8y+!#8t$!#8z'!#8t/~Q1C!#790!$$$'!#94$g02?OS4Dg02?lS4E!{}%f1Q2;!{|0E!{|6E!{|GFQ2<!tS&E!$z^$Q4!#^A24GO1Q1W!v]$!s[$H!u}$m!#3'C!tz$0!tz3D!tz6D!tzGI!tz,D!tz%S4JQ4I!t}3KO1S4L!xf2!sh$M!xd:GO1S4N!xd1N!xd$G!xd+e!ue8!sl&g02APS4O!sq&P!sq1!#j:$!sl9g02C5S4QQ!u$$Q1FQ4EQ4KO1O4O!#Q{+1\!y$'Q4DQ4E!vR'!wQ%S4Rfl!wTBp+01C!{t&S4SO1S4TQ!v/'S4U!v21F!u7,!t1'V!#J{4S4W!s]04O!tf&!uu1O!xP/!ss%X!ss7YQ4Q!tx0!v+%!s6&O4S4ZO2S4[O2S4\O!tF$4RfPf1g02DSS4]!sS&E!zm&U!s3+[!{F'2S4^O2g02E5S4!$Ev$R!s\-4^O!%'A%!w,,!s>'S4`Q4^O!%2#&>Q4^!sH,!s],`!s;-3!{$$!sp+F!tf/F!tf+F!yy%!sd$!u9'G!xJ&Q!ts2!s>+!ts2!s>'S4aQ4H!ts/H!sH,!s],a!s;-!ts2H!t0+7p-!#4]17Q17g02EOS4bg02EoS4cg02F[S4dg02GGS4e!sI%H0S4f!s1&YS4gQ!s%1g02I8S4hO1O1S4iO1S4jO1S4kO1S4lO1S4mO2S4nQ!sv'IW!s-%J@!tT$?!#9&&!t3$Q4kO2O3S4o!sV%!s<'jO2S4p!s4'hO2S4qO3O3S4rO3g02JaS4sO2Q4bQ4cQ4d!sd'n!sm1lO2S4tQ4rO3O3Q!sXA!tP+p!sj1iO2S4u!s:1gQ!uw$2S4vQ!tg%!s$%!t19!sZ+!#RO$!s<&t!s/'uQ4v!se-g02KMS4wQ4c!xQ$!s$$g02KmS4x!s;$g02LMS4y!sd$y!v|%LkS4zQ17f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g02MIS4{Q17O1O4O4g02MgS4|!s7$g02NES4}g02NiS4~!s;'OTS50g02P3S51Q51g02PSS52g02Q3S53Q!sQ&Q50Q!sG$Q!sB%WS54!sB:R;S55!sB;_S56!uT%SJS5!{'%@Q1H!yX%1O2S58g02SmS59g02TTS5:!sV%U!sS%FO2S5;Q5;O3S5<!u\$UZS5=O7Q!tD9Q!t?$Q!t:&H!%81+O2S5>g02V:S5?Q5<O4Q5=O7O7Q!uQ<VaS5@!sB7f8O6!tNB>Q5?Q58!t4+O7g02WES5AQ51O1Q4}!sd9!wI8!tq:!tQB8Q59Q!vn$!v,-!#q]$5B!s9'IO2S5CO3S5D!tz&!vwH@!sp+E!u_$D!vmC!s|BDg02WgS5F!vR,!sXBE!w#4Q!vzC!uNFAO2S5G!vW$>!tV+!s}_;Q5FQ5C!srnB!sr&S5H!su+!s^A!uF%E!vI'8!s$'g02XN!s_,2O2S5Ig02Y0f0f2Q!$5P%WO!$5E'2Ybf0f2O2Q2WO3dg02ZN!vU$Ff1O3O4S5Ji2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1pB012Ei2F4__x!$/k$Fi2G4__x3!s4$Gi2H4__x4!s4$Hi2I4__x5!s4$Ii2J4__x6!s4$Ji2K4__p!sz%K!#<67!#=p'f5!#=h,f4!#=U+f6!s:'f5!#=<&!sZ'6Q1Wf3f4O2S5K!sc+2Q5K!#>:,5Kf6!sB,f6!sk&1R!s3$!#Co&6O2S5LQ5L!tZ$f6!#M1&!s+>12E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0!#?h/J!#:W$!s2'f!#A6&JO1!#AJ%JO1f3f6f2f4f5fFfGO<i2L7__arith!wu$Li2M2z4!s2$Mi2N2H!s2%Ni2O2z3!s2$Oi2P2H!s2%PO2i2Q2Hi!wQ$Q!s+$0Q1\Q4UQ4\Q4TQ!#;k%Q!#;^%Q!#:o%Q!#:f%!{wH;!|k+IQ5J!z7%!z'%!yz%Q4Mf0!u6'R2_H!tV$R!tV$WQ4[!x~$V!y>&!t_4!#<g$!te%f1!#<q%1O2S5MO4!tv+!~-;!#5b9H!uOBB!}h$!#:B-!~G'!#:-83O6O8!uv;!|j%!{t04Vf2!yg4Kf0fef2O1f2f1O!x0%L!x$4YQ4Z!si$X!|h,!vS:!#@B,2!#@b$!#@=&f2Q!v]_!vZC!#6p/!sS@C!#;j,BQ5;O3!w:L4!w:JF!#4632Q1>f0!%X\$Rf1Q1Wf0!#Q[+3!~H:!we-!#O<%FO1f1O4!wo5g02ZmQ4SQ4_!#Q9&F!#Q2$5N!#S6$[GQ1WQ4HQ1D!#Bp&!%Qc&2!s:'L!#W9&!#Ok'2S5OO2g02[dQ5NQ5OQ2U!t+%O2O3O3O4!s$%S5P!#QQ&!#S;'Q4J!#LK%O2!#S6C!#W\2C!#W\5C!#W\E5Q!#W\+C!#D4&RO1S5S!#WH&!#W=;JO1S5!$Jz05TQ1X!s@$!wr&d!#W=>Q4O!sl&U!sl1U!x[,!sg54QQ!tk$!#W3%5R!#W3-S5VeQ!s&$!w#7I!w#N5QO1S5W!u|DIO1S5X!u61X!u|$I!u|N!sl$Y!sl1Y!u|CW!u|-Q!u|1ZeQ5Zen0112:01!$I7$!{m$:!v55!#j>~Q1C!vh&[!zE&;Q!z2%5[!|J$5Q!#^^15\!#hp/5\O!#iR?5]!#iR%5]O!#iR0!s7%!#iRM5^!#iR+5!$2<$!#iR,5_!#iR+5_O!#iR15`!#iR+5!$M<$!#iR,5a!#iR/!s5$!#iRC5b!#iR+5!%,t%S5c!#iR+5c!#iR'!s1$!#iR35d!#iR+5!$-U%!sV&dO!#iR53!#q]%2!#iZ$!td7!#iR6S5e!#\%&Q5eO1S5fQ1[!s1$!z}&k!|{C!zAG45!tg$3!#kG%0!toOgO1S5hQ!#eJ/5f!#Dz&S5i!~53!u>%j!}G1jQ1X!uM/c!#a[35k!~83!so%l!so1lg02\>!sq@!~?$h!vf$gO1!vy$gO1!~I$g!~I1meQ5me!~5/1S!t%&!w?9!ud%!ty&YfaQ5!$xT%5!$xT,ei2S1cpB012Si2T1n!s1$Ti2U1l!s1$Ui2V1g!s1$Vf1f0!#oJ'>01!#oJ$A12A!sF$>!sF9>!sFH212>!uS2!$E6,Q2bQ1G!#4MJ2E!y'/n!~M-n!~M4o!~M-o!~M4p!~M-p!~M4q!~M1q!~MHr!~M-r!~M's!~M-s!~M,s!~M8t!~M-t!~M0tO!$Ss8!$6/~!$6/L{!$6/2{O!#@HEuO1S5v!sI&;Q5uQ2<Q5v!#9L$u!#9L2w!#8j0wO!#9L@x!#9L&xO!#9L1xO!#9LQy!y}-y!y}4z!y}-z!y}4{!y}-{!y}4|!y}1|!y}H}!y}-}!y}'~!y}-~!y},~!y}760!y},60!y}/!s4%!$Hk~!$HkJ61O!$npH!#3P,!$\f$!{t~!{tJz!{t3z!{tF62O1S6!xa&2;Q62Q2<Q63!wO$62!{t264!{:064!{tA65!{t&65!{t2!s7%!{tN66!{t,66!{t367!{t,67!{t368!{t,68!{t369!{t0!s5$!{tD6:!{t,6:!{t&6;!{t,6;!{t+!s1$!{t5<!{t-<!{t0<!{t~!{tQ!$0;$!$,>0!|1%!#LC861O1S6>!#@C/6>Q1X!s\&O2!$s=?6=O2Q1ZQ6=!#?6,!#=Z12^!}XI2IQ2QO1S6?!u:62!%SX<!sB$S6@!u:1@Q1X!s\&!u:C?!u:&?!u:=!$p]'2_O3S6A!#3zI!$q;'!$q3&6?!$q'$6BO3S6C!ws7A!ws>AO1S6D!u_1D!ws$A!u_GC!u_&C!u_,S6EeQ6EeQ2Vf0O6i2W1HpB212W!ux;1!%#y$VQ6BQ!$zn/!$s?$6F!v:$]!v:M!sv'!$xVOs!#692s!#69FGO1S6H!sI&;Q6GQ2<Q6H!#69$G!#692I!#5W0I!#69AJ!#69&J!#692J!#69FO1S6K!$xV36K!$xV86L!yR7F!yR>FO1S6M!yR1M!yR$F!yR+!%3u<6L!yR&L!|30;fsO1f`O6Q1ue!#^1&!s$%Q1\Q1_Q1dg02]`S6Nfsfjf`O3!s?$`Q1cQ6Nfrfff_!s:&aQ1bg02_FS6OfsfbO2Q6OfrfaO2!s{'i2X3Hlk!z`$Xi2Y3Hss!s3$Yi2Z2H!#iE$Zi2[2HS!s2$[!#K7,!v`%12!s/&!sF$Wi2\2HP!s2$\!sRE]2H!%%H$]!sRE^2H!&-V$^!sRE_1R!s1$_!sQ+1!sQ9!s+$1!sL7!#8Y$!sL-2!sLH3!sLH4!sLH5!sLH6!sL?2!v,$`3Hc2!s3$`i2a3Hc!#]h$ai2b2Q!#ui$bi2c2Q!#u/$c!w#Ed2I!s^%d!sREe2I!s~%e!sREf1!#iV$f!sQEg2!#wt%gi2h2!#x6%ho").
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
    by (apply INV_set_strm; [unfold DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I1]).
  assert (Iy2 : INV (d_call x2 [] ao))
    by (apply INV_set_strm; [unfold DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I2]).
  enough (H : snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
              /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
                 = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
              /\ DQI (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg))).
  { destruct H as (E & Est & Dq & J1 & J2). split; [exact E|]. split; [exact Est|].
    split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact QO1|exact QO2]. }
  pose proof (DQ_clean _ _ Dy) as ECy.
  pose proof Qy1 as (((Dw1 & Xw1) & _) & QZ1). pose proof Qy2 as (((Dw2 & _) & _) & _).
  pose proof (df_status _ Dw1) as Hcy1. pose proof (df_status _ Dw2) as Hcy2.
  destruct (DP_Model.dp_valid_dec lv sg) as [[HL HS4]|HV].
  2:{ rewrite (DP_Model.deflateParams_core_bad _ lv sg Hcy1 HV), (DP_Model.deflateParams_core_bad _ lv sg Hcy2 HV).
      cbn [fst snd]. split; [reflexivity|]. split; [apply (clean_eq_fieldT ds_strm _ _ ECy); reflexivity|].
      split; [exact Dy|]. split; assumption. }
  rewrite (DA_ParamsBr.dp_core_level (d_call x1 [] ao) lv sg), (DA_ParamsBr.dp_core_level (d_call x2 [] ao) lv sg).
  rewrite (DP_Model.deflateParams_core_eq _ (DP_Model.dp_level lv) sg Hcy1 HL HS4).
  rewrite (DP_Model.deflateParams_core_eq _ (DP_Model.dp_level lv) sg Hcy2 HL HS4).
  set (L := DP_Model.dp_level lv) in *.
  assert (Ef : DP_Model.dparams_flushes (d_call x2 [] ao) L sg = DP_Model.dparams_flushes (d_call x1 [] ao) L sg)
    by (unfold DP_Model.dparams_flushes; eqc_goal ECy; reflexivity).
  rewrite Ef. destruct (DP_Model.dparams_flushes (d_call x1 [] ao) L sg) eqn:EF.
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
    intros Hl0 HL0. unfold DP_Model.dparams_flushes in EF. apply andb_false_iff in EF. destruct EF as [EF|EF].
    + exfalso. apply orb_false_iff in EF. destruct EF as [_ EF]. apply negb_false_iff, Z.eqb_eq in EF.
      rewrite Hl0 in EF. unfold DP_Model.cfunc_id in EF. cbn in EF.
      destruct (Z.eqb_spec L 0); [contradiction|]. destruct (L <=? 3); discriminate EF.
    + apply negb_false_iff, Z.eqb_eq in EF.
      exact (proj1 (Br_dpq.SWQ_fresh _ (conj Dw1 Xw1) QZ1 EF)).
Qed.

(* ------------------------------------------------------------------------- *)
(* THE FRESH-JUNK LEMMA                                                      *)
(* ------------------------------------------------------------------------- *)


