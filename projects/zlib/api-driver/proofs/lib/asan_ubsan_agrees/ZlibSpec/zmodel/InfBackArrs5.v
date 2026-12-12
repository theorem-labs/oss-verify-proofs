(** * spec/zmodel/InfBackArrs5 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, V: what the helpers keep (g-residue,           ;        's ARRAYS_FREE)

    [tabs s]: the three arrays and LEN's table fields (next, the two code pointers, their root bits).  [LV s (wa s L W C)]
    reads only [tabs s] and [C] ([LV_tabs]), so LEN's relation survives every step that keeps [tabs]:
    - the record updates of LEN and STORED keep [tabs] ([put_byte_tabs], [match_copy_trip_tabs], [back_fast_tabs], ...);
    - so do the decoders and the header helpers, which change registers and scalar fields only ([back_lsym_am_tabs],
      [back_dist_am_tabs], [back_stored_am_tabs]);
    - TYPE's header ends in LEN only through the fixed tables, which are valid and not dynamic ([back_type_am_len]);
    - STORED's header answers [false] only after a [go_bad] ([back_stored_am_bad]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InfBackArrs1 InfBackArrs2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InfBackArrs5 () := KReplay.lz_vm "#$#6I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState2iw00I47Corelib4Init5Logic2eq!s@49Datatypes4prod00C!tck6ZIface3arr!tB,7Numbers7BinNums1Z00!u}y7codeptr!uHn<InfBackArrs54tabsC!u1x3w_!t$m7!u'&9back_fast!w6y=i!s3%_state!xD{5icall!t+}regs00K!}O|1!}5<6option!zmn4Prog3blkC56Stdlib6ZArith6BinInt1Z3ltb!~n=bool!v&{!yD21!x>l;!t4&Fast3ffs!#5#t5iterZ!vr=add!sC=mulK!#5c>2!sD=8positive!sKI3!sKG!w>y5fstep!#9a=3sum!w_n!#59&<fast_trip_bkK!yhzx01!yhs6wrap32!yL=subC!woxzmaskC!~`<and!tGy4f_in!t$x6x_last!vMyf_ou!t%zx_endK!|?@1!sEA2K!#C`@!se=!#9q&2!sHD1!|d{s!tm/!#5n5!tGy7fromptr02!zJyf_hold!t&x9fset!t,~!t,$bits!t,x7!t,$in!#5I;6shiftr!w]{!uO$!tJAl!sF<4land!#AMx!#F]%1!#6szob!u-{regs!#3i3!#Q,+!uHm!tF0;iset_window!t0{c_avail!#:On!#OT2c!t$y9i!}{t!t-6!#42o!#Tq0ir!t+~3w_r!u-}!w<}?icset!zS&!#?vn!t40>!t4%next!t3}<!t3%outbuf!u>~t!}y~!#R+$!vK,!t2{7ir!t/$!|y~ave!#3/{!#7K~e6ir_pu!v9~lef!t+z9ir!{i&!t-y8is_wsize!}x|!#48~!u8%c_in!xM|:ic!}o~!#?$%!#6E~!{e%!yW~s_w!~y}!t,$!#5-|:is_len!#<||;is_dist!t0}7is_sane!t+}!#CH~s!#EV~ic!#>z~!#F^%mod!#;]{c!t/$sg!{c{r!#Iw~!t/+!yV}!t/'!#4,{!t/&!#4/~!t/$!#?#~!t/$put".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the three arrays and LEN's table fields *)
Definition tabs (s : inflate_state) : arr * arr * arr * Z * codeptr * codeptr * Z * Z :=
  (is_lens s, is_work s, is_codes s, is_next s, is_lencode s, is_distcode s, is_lenbits s, is_distbits s).

(** an answer's record keeps [tabs s] *)
Definition atabs {A} (s : inflate_state) (a : ares A) : Prop :=
  match a with ARun _ w | ALeave w | ARet _ w => tabs (w_s w) = tabs s end.

Lemma LV_tabs : forall s s' L W C, tabs s' = tabs s -> LV s (wa s L W C) -> LV s' (wa s' L W C).
Proof.
  intros s s' L W C E (T1 & T2 & D). unfold tabs in E.
  injection E as El Ew Ec En Elc Edc Elb Edb.
  unfold LV, TVL, TVD, dyn, CAG in *. rewrite wa_codes in D |- *.
  rewrite ?Ec, ?En, ?Elc, ?Edc, ?Elb, ?Edb. exact (conj T1 (conj T2 D)).
Qed.

(** the arrays of [tabs] give the lengths *)
Lemma AL3_tabs : forall s s', tabs s' = tabs s -> arr_len (is_lens s') = arr_len (is_lens s) /\
  arr_len (is_work s') = arr_len (is_work s) /\ arr_len (is_codes s') = arr_len (is_codes s).
Proof.
  intros s s' E. unfold tabs in E. injection E as El Ew Ec _ _ _ _ _. rewrite El, Ew, Ec. split; [|split]; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the record updates *)
(* ------------------------------------------------------------------------ *)

Lemma put_byte_tabs : forall w v, tabs (w_s (put_byte w v)) = tabs (w_s w).
Proof. intros [s c r] v. destruct s; reflexivity. Qed.

Lemma stored_copy_tabs : forall w, tabs (w_s (stored_copy w)) = tabs (w_s w).
Proof. intros [s c r]. destruct s; reflexivity. Qed.

Lemma match_copy_trip_tabs : forall w, tabs (w_s (match_copy_trip w)) = tabs (w_s w).
Proof.
  intros [s c r]. dst s. unfold match_copy_trip. wred.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma iset_mode_tabs : forall s m, tabs (iset_mode s m) = tabs s.
Proof. intros [] m; reflexivity. Qed.

Lemma iset_whave_tabs : forall s v, tabs (iset_whave s v) = tabs s.
Proof. intros [] v; reflexivity. Qed.

Lemma back_fast_tabs : forall w, tabs (w_s (back_fast w)) = tabs (w_s w).
Proof.
  ltac2:(KReplay.run1z (kr_t_InfBackArrs5 ()) [] "#/0hp%1p%2p%3p%4p%5p'2p'3g0000S10Q10g001KS11g001eS12Q!s%4g002ES13Q13O2!s'$g003YS14!s0$47S15O2Q!s'%4!s'&S16g005WS17g0072S18g008LS19f0O1O1O1Q17Q18!s4&3f0g009gS1:g00;MS1;g00<kS1<Q1:Q11Q16!sW%Q19g00>IS1=f0f2f1O3S1>!sy/Q!s5&3f2Q14!s%I3g00?dS1?g00@FS1@O1!sJ45!s%$!se9!s%'!s8+@!s/%g00AXS1AfJfK!vM$B5S1BQ1B!uI+g00BUS1C!u]$4Q10!s/$2g00D;S1DQ1?!wM$4!s/$4O1O2S1EO1S1F!x+%EVS1GQ1D!sL$DQ1FO2S1Hg00FlS1IQ1Ig00GIS1Jg00GfS1Kg00HDS1LQ!s%$g00HiS1M!v_%S1NO1S1OQ1<Q14f~f7i201ii217ir_nexti227ir_havei236ir_puti247ir_lefti25!sF$oldi267ir_bitsi275ir_ini286ir_outi296ir_retn01120000190121122123124125126127128129S1PO2!tg+5!s\LQO2Q1KQ!ug'!uj%INS1R!s4$!up$S1S!uw%!s3%TO2Q1Dg00J3S1Ug00KP!vz$HO2S1Vg00KoS1Wg00MMS1XQ1;Q13p+01Af:i2:8ic_in!v5$;:ic!vU$!uq$<;ic_avail!s5$=9ic_outbufi2>;!sP'!v:$?<!sQ+!s6$@;ic_tota!sa%A<!s5+!sE$B8ic_adleri2C<ic_data_typei2D6ic_msg!vO,;012:12;12<12=12>12?12@12A12B12C12DS1YQ1I!w4%p+01@f8!w7Jg00NhS1Zg00P?S1[!sj/7!sjJ!wv$SO1S1\O2O1O2Q!sn16!xkL]Q1ZQ1[fN!se/!yRM^!tM'IQ!sq'Q1^!tm$R!yh/Q1N!yV,O1S1_!s_%fNfMfLfKg00P\S1`fBO1Q1`fAO1f8O;S1aQ1CfXfWfVfUfTfSfRfQfPfO!s_'fJ!u//4!v^L!sZ,3!sZJfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3OVf0O3Q1BQ!{r$R7S1bQ1Ag00RUS1cf0O1g00SoS1dQ!|+/Bf:!zBRe!zB0A!zBLS1f!ws'!sc,!z;KS1gQ!z68A!z6Nh!z6&O!se/!z6Mi!z6-!sq&Q1iQ!ym+!y6&Q1`fC!yh%BO1f9O;S1jO1S1kO2!wX%UKS1l!wX&VfS1mQ!sG%nO2O2g00XA!#5/$f0O3S1og00X`S1p!s;%g00Y?S1q!#9N$f0g00Y_Q1EO1O4S1rO3S1sn010!s#$!uN$Q!sa'Q!s\+2g00ZAQ1E!s9$!#:e'f1f0O4O2O4O3S1ti2E1xi2F2f'i2G4modei2H3!#4e&E00021112F3012F12G12Hi2I1fpB012I!t:$r!s2%S1ug00ZcS1v!#8|'!yOMw!sZ+!x[Mx!sZ+!}WKS1y!sZ+!}WKS1zg00\>S1{Q!s%$g00\\S1|Q1{O1fJO9O6Q12Q1:!}%$0!w0$E!s8+O2S1}f0!#?30Q!s9%?!s9$!s1$q!sf'Cf2f\f[fZfY!#4O6g00^;S1~g00_WS20g00a6S21g00bUS22f5!zr$cf5!z:$d2S23g00dRS24f5O1!#6B&!#<m$25O2S26O2O2S27!{W&24Q27!sd$enS28Q26Q25O2!{i%S29g00fNS2:Q1~Q29!{m$!sZ$9O1O1!sq%;O1S2<!s<$!s1$=!#6R$fIfH!#5FBOVg00flS2>!#4p+F!#4pR2?Q1c!tJ&@!uM$B!w1$AQ2@Q!#5u$2?!#5;/E!zjL!#582E!#<MM!#556E!{XM2A!#55%S!se/!#55K2B!#55+!sq'Q2B!#55+!y|&Q1`fG!#55$FO1f=O;S2CO1S2D!#5q%\!s_$DQ2@O2!uD&!s9%@Q2DO2O2!#4L,101!yb$hJS2E!wY&FQ1l!s1&G!wd1GQ1mQ!t;%H!t;&_!t$$HQ2G!t;+!s9%GQ2H!t;7!yN$!v:$F!~w/!yNHI!sc/3!scRJ!sc/2!scRK!sc/1!scRLf0O;O4!#3M/1!#3K<fN!}r$0Q21Q22f4!#39%4O1Q23Q24!s0%!~z$M!~/%N!~z-NO1Q28Q2M!~u0OQ!~p&O!~p,O!~p,PO1S2Q!s<$!s1$R!~nKf7OVQ!~k/E!~kTS!~k$!tE$T!z,1T!~k'S!~k0D!#:WL2U!~n3D!#A$L2V!~q9D!~qNW!~q&R!se/!~qMX!~q-!sq&Q2X!~q,!yH&!~j&Q1`fEO1f<O;S2YO1S2Z!~q0ZQ2T!~q2TQ2Z!}\82E!wZ&[!~l$!s1$\!we1\!~l$!t6$]!~l0]Q2\!~l2\Q2]!~lAE!~lT^!sc/!~lS_!sc/!~lS`!sc/!~lSa!sc/0!scRbO;O4i2J1on10112J!#D1&H01i2K1pn200112K00!yp%G12J!#4#/Y!#Mo>!#4#/1!#4#%1!#4#'1!#4#'c!#3>$d!#4#,d!#4#%c!#4#/e!#4#&e!#4#+e!#4#+fO1S2g!s<$!s1$h!#3yF!#N1$!#4#%eQ1c!sc&i!z^1iQ!#Ih$!{f'1kQ2i!{f2!sJ%!{f:!s{$j!{f$!s1$k!t-1kQ1n!{^/1nQ2k!{^2!sJ%!{^?B!{^R!s`/3!s`\2!s`\1!s`\!{RQ!{O%L2mm!{P%L!{P'K01Q1=f1f0g00idS2l!#6Z+C!#8iMm!s]/!#8cLn!s]/!#8WLo!s]/!#8OLp!s]/!#X7TC!#M^K!sZ/2!sZJfQ!s\/0!s\JO9O3i2M1si2N1c!#4^%E00012012M12N!s:0112I12LS2qf2i2O3w_si2P3w_ci2Q3w_r!tE,3012O12P12QS2rfUi2R7is_!#S=$S7is_lasti2T7is_wrapi2U;is_havedicti2V8is_flagsi2W7is_dmaxi2X8is_checki2Y8is!#bC$i2Z7is_headi2[8is_w!#fT$\!s2$sizei2]!s2$!#g?$^!s2$!#gV$_9is_windowi2`=!s3+_blki2a!t#$oldi2b7is!#gT%c9is_lengthi2d9is_offseti2e8is_extrai2f:!sL%c!um$g;is_dist!s5%h!sC&!sw%i!sC'!s5%j8is_!s^&k7is_nleni2l!s=$disti2m7!vN&i2n!sH$!uC$o!vz$ensi2p!vz$orki2q!vT$odesi2r7is_sanei2s!uG$acki2t6is_wasi2u;is_self!uv%v:is_req!wk%w!s4&bits!x\,V012R12S12T12U12V12W12X12Y12Z12[12\12]12^12_12`12a12b12c12d12e12f12g12h12i12j12k12l12m12n12o12p12q12r12s12t12u12v12w!#nM%2rfT!tW~!tWPS!tW~!tWPR!tW~!tWPQ!tW~!tWPP!tW~!tWPO!tW~!tWPN!tW~!tWPM!tW~!tWPL!tW~!tWPK!tW~!tWPJ!tW~!tWPI!tW~!tWH;Q13Q10Q1;Q2q!#HG-!#@w,!#F8-!#H^G:Q1?Q1@O1Q2rfG!w2~!w2PF!tW~!tWPE!tW~!tWPD!tW~!tWPC!tW~!tWPB!tW~!tWK5Q2rfA!tW~!tWP@!wa~!waP?!tW~!tWP>!tW~!tWP=!tW~!tWP<!tW~!tWP;!tW~!tWP:!tW~!tWP9!tW~!tWK3Q2r!#^s-!tW~!tWF7!tW~!tWP6!y:~!y:P5!tW~!tWP4!tW~!tWP3!tW~!tWK@Q2r!#dU-!v0~!v0F1!tW~!tWP0!tW~!tWFOV!$Qc%C!$D%>!$$eH!$Bu&f2OVS2s!$SS$Q!$Oz%HQ1I!s%$JQ!$O<'}!#mZMtO!$N1&}!#lzMuO2Q!$M[%Q1UQ1VQ1W!$D9/@!$&ZSv!u<$w!$%[&P!$%#0x!$$K%MQ1Q!$Aq,!s=&Q1Q!$#o+!$G}'`fA!$#o$@O1f7O;S2w!wVDQ1yQ1z!wXO!$GQ+Q1bQ1AQ!$GG$Q1dQ1aO1S2xO2!s=$l!s=%m!s=&y!#wE$oQ!$BA4!$S7$!$AI7!$AD&uQ!$A3'}!#soMz!sZ+!#s5L{!sZ+!$A3K2|!sZ+!$A3K2}Q!$A-&Q!$A%&IO9O6S2~!{M$!$XL%!$[q,!$YI2!sG'0!$A<%!$A^1!$ASR]!$AU<Q2<Q2=!}}M!$3`1G!|+S30Q!$?E:30!$3X/F!x|M31!$3X2F!#3?L32!$3X8F!ypM33!~3&T!se/!#43K34!~g,!sq'Q34!~g,!wt&Q1`fH!~g%GO1f>O;S35O1S36!$&p-36!$?K636!$&p8FQ!$?67!s~%7!$&h-37!$?6637!$&h@G!$&h[G!$&h[G!$&h[G!$&hQ!$?&7!$KQ=Q2QQ2R!$IPNQ2>Q2?Q!$<t4!$E04!$9=5!$E07Q2[Q!$9,4!$Dk4!$8}5!$Dk82IQ2JQ2KQ2L!vi,F!$,qU!$6=4!$68CZ!$6:>Q2gQ2h!#@&L!#531C!#53S8Q!$5F5!#53$8!#53/B!#53M!$MU3B!#53M:!#538B!#53M;!#53%P!se/!#53L<!#53,!sq&Q3<!#53+!wt&Q1`fD!#53$CO1f:O;S3=O1S3>!#53/>!$8}63>!zV9jQ!$8m5mQ!s~%?!#53/?!$8u63?!#53@C!$AUR3@!sc/!$AUQ3A!sc/!$AUQ3B!sc/!$AUQ3C!sc/!$AUQ3!~9-!$8~5Q2lQ2UQ2VQ2WQ2X!yz,D!$6YUD!$6YUD!$6YL!$JO/!$6YN!$6OK3!$Fv/!$6:-3FfU!s@,!#QI~!#QIA3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vS3E!$0vt3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vM3F!$0v~!$0vQX!$0xlOV!$0s&!$#w$!$#f$!$$F=!$$8a_f^!$$<:!%%=/6Q1[Q1cf6!%%='6!%%=&3GO2O2S3H!#n&%24Q3H!%%=$3G!%%=-3I!%%=%3I!%%='3I!%%='3JO1S3K!s<$!s1$L!veM!#sO1I!#sOSMQ1c!tE&N!#o$/3N!#sW&M!#sW/H!#sWMO!#sW2H!#sWMP!#sW8H!#sWMQ!#sW%V!se/!#sWLR!#sW,!sq&Q3R!#sW+!yH&Q1`fJ!#sW$IO1f@O;S3SO1S3T!#sW/TQ3N!#sW03NQ3T!#rW6S3UQ2E!w]&VQ1l!s1&W!wh1WQ1mQ!t9%X!#sj/XQ3W!#sj03WQ3X!t99Y!#q%+I!#smSZ!sc/!#smR[!sc/!#smR\!sc/!#smR]!$&-7!~p<fQ!$4+%!#53K!}N2H!}NT^!$4+<^!}F0G!%LK[G!%LKaG!}@N_!}@&U!se/!}@M`!}@-!sq&Q3`!}@,!#7`'!}9$!$4,%f?O;S3aO1S3b!}@0b!$3~7bO!$3~O!s~$c!},0c!$3~7c!#}q@H!$3~[H!$3~[H!$3~[H!%7h[H!$0u~!$0u+\!%M0K!wm%cf2!#=p'2!#=p'd!#=/$e!#=p,e!#=p%d!#=p/f!#=p&f!#=p+f!#=p+gO1!s9$gO1!%M&R!%LH$3gO1S3h!#8F0hQ!%Hi33h!#9Q1h!%Hi=!te$1l!t'&!$2f03iQ!%H^33i!#9C1i!%H^:2^Q2_Q2`Q2aQ!%ED$!$&m?31Q32Q33Q34!~v,F!$&mUF!$&mUF!$&mL!$Ad/!$&mbS3j!$&Y;k!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YTj!$&Yuk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YNk!$&Y~!$&YQ!#i^?!$&aP!$&Y+E!$%y2!$&^F!$&SM`!$&U<!#ka/7!#ka%7!#ka'7!#ka'l!#jx$m!#ka,m!#ka%l!#ka/n!#ka&n!#ka+n!#ka+o!#ka%oO1!vSM!#w}1J!#w}SpQ1c!tB$S3q!#k>0q!#x,&p!#x,/I!#x,[I!#x,aI!#x,Mr!#x,%W!se/!#x,Ls!#x,,!sq&Q3s!#x,+!y<&Q1`fK!#x,$JO1fAO;S3tO1S3u!#x,/uQ3q!#ot1qQ3u!#ot;o!#ot%!w\$v!w\1vQ1mQ!t3%w!#x:/wQ3v!#o|1vQ3w!#x:@J!#x:[J!#x:[J!#x:[J!%,:f!$5~>3KQ!$4ZT3MQ3NQ3UQ3VQ3WQ3YQ3ZQ3[Q3\Q3]!u3,I!#ye}!#tn+OQ3PQ3QQ3!$vo,H!#tnUH!#tnUH!#tnL!$4n/!#tndx!#tn;y!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnTx!#tnuy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnNy!#tn~!#tnQ!$jJ=!#trR!#tn+!#t6,!#t1$!$xNI!#t[53fbfa!#t_:!#t[/9!#t[%9!#t['9!#t['z!#sr${!#t[,{!#t[%z!#t[/|!#t[&|!#t[+|!#t[+}!#t[%}O1!v@M!#t[1L!#t[S~Q1c!tB$S40!#o}/40!#t[&~!#t[/K!#t[[K!#t[aK!#t[L4!%|2%fY!se/!#t[K42!#t[+!sq'Q42!#t[+!y<&Q1`fM!#t[$LO1fCO;S43O1S44!#t[-44Q40!#t[040Q44!#t[;}!#t[%!w\$5!w\15Q1mQ!t3%6!#t[-46Q45!#t[045Q46!#t[@L!#t[[L!#t[[L!#t[[L!#t[d2!~O=fT!~Q08!~Q&8!~Q+8!~Q'47!}h$48!~Q,4!sC$8Q47!~Q/49!~Q&4!'Fe+4!'Fe+4:!~Q%4:O1!#5iL!~Q2K!~QS4;Q1c!tB$S4<!ys1<!~Q&4;!~Q0J!~Q\J!~QbJ!~QN=!~Q&!%q+,J!~QN>!~Q-!sq&Q4>!~Q,!#8e'!~J$!$$5%fBO;S4?O1S4@!~Q0@Q4<!~Q2<Q4@!~Q;!xx$1l!w\&A!w\1A!~Q$!t3$B!~Q0BQ4A!~Q2AQ4B!~QAK!~Q\K!~Q\K!~Q\K!$yB[K!#~[g!#~G,!yl+L!{uN!sZ,7!sZV6!sZV5!sZV!$$[TL!$$[UL!$$[LZ!s\/!$$[c4C!$$[:4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[S4C!$$[t4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[M4D!$$[~!$$[Q!#~i=!$$cR!$$[,g00kBS4E!$$R'fc!t8m!t6$2pB012Hf0O1Q!t6/!uDlf<!t6%i2x1z!#j`&1!#j`$x01!tM$Ji2y1m!s1$yf1f0O2!$jT'1!#fQ$x12J!sF$K!tx4!$zckf6OVS4FO1O2!tv2K!tv&L!'&g$!tq9I!tq$212K!'$;FQ2~!&#&f!%h8>!%s6$!%frT!%rT4!+0U4!+<H5!%fj9!%n{6!+0=4!+<'5!%f]C!$s37!xz>!&yG%!x|N!#|8/D!#|8SGQ!+7w:4GQ1IQ2!%#h'n!#z~/2o!#zJ%QQ2p!#yn+!s='Q2p!#yn+!%mm'`fE!#yn$DO1f;O;S4HO1S4I!#yn/I!&{@64I!w09!&{@61mQ!s~%J!#ya/J!&{H64J!#ya@D!%~%R4!+?k,D!%~%R4!&|^,D!%~%R4M!sc/!%~%Q4N!sc/!%t1~!%t1'!#5d?!&~$%!&5-M!{n$Y!&}F5!':E$!~w+x!&yg62x!yu9!&yg62y!~w0y!&y_6!';J$!ym=A!$$P[A!$$P[A!$$P[A!$$P[A!ya\!%ua:9Q3:Q3;Q3<!#|N+B!#~<UB!#~<UB!#~<L!'&:/!&yPw4O!#~P;P!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PTO!#~PuP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PNP!#~P~!#~PQ!#z+c!'~l&f1OVS4QO1O3S4ReQ4ReS4SQ4Si2z1b!uf$z01!#j#$pB212z!#ywG!++9=|!$guKO!++6&|!$g@KO!++3=f~!#vcQQ1IQ2z!#un&t!#vE0!%%j%fLQ2u!#vE,!%&%'u!#vE+!w_&Q!+'~$Q1`f?O1f6O;!x8DQ2|Q2}!x:O!++&=2wO1S4!v<$!++&-!s=%U!#oq$!++&d|!$mxQf|!$mAQf|!#mLQf|!#mIM!+'v2H!,Ey:!$&'R!#~z?<Q2=!#~zR4G!$&'5!#}%4!$&'4!#}%:!$&'6!#|y4!$&'4!#|y94KQ4LQ4MQ4N!$&'7!$/}=!$&'%!#4yK!%v8%8!$%I5!'s|4!$$24!'s|:!$$26!'st4!$$&4!'st93@Q3AQ3BQ3CQ3!#|kZ!$3O?!#|k%!#8KK!$0d%v!#|k54!'&{/4T!#|k64T!#|kL4U!y_0U!#|k6!#43$!#|k<@!#|k[@!#|k[@!#|k[@!#|k[@!#|kr1fQ1gQ1hQ1i!#z}+A!#|kUA!#|kUA!#|kL!,\h/!#|kxV!#|k;W!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kTV!#|kuW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kNW!#|k~!#|kQ!#|ikf0OVS4XO1O3e!-UF0=g00k\!s1$!#|DAg00m>S4Yg00n`S4Z!sb$10:S4[g011ZS4!sm%=Q4Xf}f|O3S4]O1S4^g013:S4_g014XS4`Q!s>%aO1O2g0162S4bQ!s5%S4cg017PS4dg0196S4eg01:[S4fg01<>S4gg01=cS4hQ4Z!so$g01?GS4iQ!sw+@eS4j!s5,BCS4kQ4c!s5&CcS4l!sD,E@S4m!s5,F^S4nQ4ag01H>S4o!s^&O3S4pO1S4q!sN&I]S4rQ!s5%!#~H6g01K@S4sQ!vG$Q4[Q!v=,Qf~f}O3S4tO1Q4_Q4`Q4tO1S4u!st$4bQ!s0%S4vQ4dQ4eQ4fQ4gQ!uj&!s\$i!sJ&Q4j!s0+kQ4v!s0%l!s:+m!s0+nQ4uQ4o!sJ&O3S4wO1S4xO1Q1Ig01L_S4yQ!s6%!%qO$Y!s4&!$#t+g01N@S4z!s?$S4!$#j%g01ObS4|!u?$wO1O1Q4r!sI&}!%rP,!$$A&4}!$$A'Q4oQ18!s\$S4~!x;$Q?S50Q!s3&R^S51!s3$!uU$~O1Q1`g01T=S52!s6$!s8'U^S53!s8&g01W@S54!s5%;Q4~!,,@>XQ!wm82s!#p1$~O3S55!wp+55O1S56!wp'!s0%S57!wp6!s\%i!sJ&Q4j!s0+kQ57!wp'!s:'m!s0+nQ56Q4o!sJ&O3S58O1S59!wp$Q4yQ!s1%!wk'!s4%!$+a,4z!s:$S5:!sK'!wa$58!wa'!sD%;!wa,!sP+5;!wa3!tJ%<O1Q50Q!s-%1!s-%4k!s-%1`Q52!s1$!s3&3!s3'54!s0%;S5=O1S5>O!$+A1!s=%?!$+Ad4y!}B$Q4z!s-$g01X^S5@!yr$pO1S5A!s;$Z<S5BQ5AO1!$&_3g01[ZS5C!~2%!$&jcg01]:S5D!~X1!s2/Fp+01Dp+01CO3S5E!yx,EO1S5F!yx+!s0$S5G!yx7E!yx&F!yx+F!yx+G!yx+F!yx+F!yx+F!yx$G!yx'HO1S5IQ2<O2Q2=O2f2O2g01^Z!tD$g!tG$h!tJ$ZQ!sS%JQ2FO2Q2@O2Q2GO2!$+P2!|i+5J!zw,J!zw0J!zw6JO1S5K!zw1H!zw+!sD$L!zw-!sP'5L!zw05I!zo&I!zo&I!zo&I!zo,I!zo/I!zo+I!zo%MO1S5N!$$&-5N!$-c65N!$#26!v,3G!{T$!sz$O!$$--5O!$-g65O!sz9f0O2!$-]-!yu>!,$7B!#?-POV!zf$p+01BO3S5P!zk,PO1S5Q!zk+!s0$S5R!zk7P!zk&Q!zk+Q!zk+R!zk+Q!zk+Q!zk+Q!xB$R!zk'SO1S5TQ2QO2Q2RO2f!sN$!zf5!sN$UQ2[O2Q2TO2Q2\!w_3T!zf-U!zf,U!zf0U!zf6UO1S5V!zf1S!zf+!sD$W!zf-!sP'5W!zf1T!zf&T!zf&T!zf&T!zf,T!zf/T!zf+T!zf%XO1S5Y!zf0Y!$3B65Y!zfG\!zf$!sz$Z!zf0Z!$3F65!%:L7O2!$37T!zy%5<Q2gO2Q2h!x>559Q2jO2Q2iO2Q2k!u/3iQ5!$6?/5!,'=75>!u{GkQ5!$6;/5!,'175?!usA!$/I64`!}^6!}\lf4!}^%Bp+01AO3S5[!}^,[O1S5\!}^+!s0$S5]!}^7[!}^&\!}^+\!}^+]!}^+\!}^+\!}^+\!{:$!sJ$O3O1!$/V11!$/V=5^O1S5_Q5C!tQ$!s4$`!s~$5`g01`:g01a[g01c<g01d]g01f>g01g!uT%^!#>:$!sY&4r!s0+y!s0+Y!s0'5@Q5_!s0%B!s0&!t{$1Q17Q4!tH$a!#M>39Q4]O1!}3%aO3ei2{9f!-3T&pB012{i2|!s9%wrap!s9$|i2}:f!-4?'!s:$}i2~5f_wa!s\%~i306f_bac!sE$30i316f_sane!s6$1i327f!-5V$!s7$2i336f_wor!sW%3i346f_len!sF%4i356f_next!s6$5i366f_hav!sw%6i377f!-7/$!s7$7i386f_nlen!s6$8i397f!-7g$!s7$9i3::f!-8/'!s:$:i3;9f!-8Q&!s9$;i3<!sM&!sa+<i3=!sM%!s9+=i3>7f!-9\$!s7$>i3?8f!-9z%!s8$?i3@8f!-:A%!s8$@i3A6f_!t:+Ai3B6f_hold!s6$Bi3C<f!-;B,!s<$Ci3D8!s<'!s8$Di3E7f!-<'$!s7$Ei3F7f!-<H$!s7$Fi3G7f!-<e$!s7$Gi3H7f!-=&$!s7$Hi3I6f_hea!tJ%Ii3J7f!-=b$!s7$Ji3K7f!->#$!s7$Ki3L6f_dmax!s6$Li3M7f!->_$!s7$Mi3N:f!-?#'!s:$Ni3O6f_!yb'3Oi3P6f_la!w}&Pi3Q6f_m!vv'Q!#V+p!#XR,1!#XR~!#XR8i3R!-n0$3RpB012N!s+$M!tk&!#^z,31!$#&'i3S1!xT%So").
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the helpers, one run *)
(* ------------------------------------------------------------------------ *)

(** NEEDBITS / a decode on one run: the record keeps its state *)
Ltac nb1 :=
  match goal with |- context [NEEDBITS ?n (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (NEEDBITS_free n s s c c r eq_refl) as [_ K];
    destruct (NEEDBITS n (mkW s c r)) as [[] ?w|?w|?rc ?w]; destruct K as (?r' & -> & _)
  end.
Ltac dc1 :=
  match goal with |- context [DECODE_k ?k ?p ?ix ?nd (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (DECODE_k_par k p ix nd s s c c r eq_refl (fun h => eq_refl)) as [_ K];
    destruct (DECODE_k k p ix nd (mkW s c r)) as [?here ?w|?w|?rc ?w];
    [destruct K as (?hq & ?r' & ?Hhere & -> & _) | destruct K as (?r' & -> & _) | destruct K as (?r' & -> & _)]
  end.
(** drive one run to its answers *)
Ltac run1 := repeat (first [ progress nb1 | progress dc1
                           | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred).

Lemma go_bad_tabs : forall m s c r, atabs s (go_bad m (mkW s c r)).
Proof. intros m [] c r; reflexivity. Qed.

Lemma back_stored_am_tabs : forall s c r, atabs s (back_stored_am (mkW s c r)).
Proof. intros s c r. dst s. unfold back_stored_am. wred. run1; reflexivity. Qed.

Lemma back_lsym_am_tabs : forall s c r, atabs s (back_lsym_am (mkW s c r)).
Proof. intros s c r. dst s. unfold back_lsym_am. wred. run1; reflexivity. Qed.

Lemma back_dist_am_tabs : forall op s c r, atabs s (back_dist_am op (mkW s c r)).
Proof. intros op s c r. dst s. unfold back_dist_am, back_extra_am. wred. run1; reflexivity. Qed.

(** TYPE's header: LEN only through the fixed tables *)
Lemma back_type_am_len : forall s c r,
  match back_type_am (mkW s c r) with
  | ARun _ w' => is_mode (w_s w') = LEN -> TVL (w_s w') /\ TVD (w_s w') /\ ~ dyn (w_s w')
  | _ => True
  end.
Proof.
  intros s c r. dst s. unfold back_type_am. wred. run1; try exact I;
  first [ intros X; unfold DONE, STORED, TABLE, BAD, LEN in X; discriminate X
        | intros _; unfold TVL, TVD, TV, dyn; cbn [is_codes is_next is_lencode is_lenbits is_distcode is_distbits];
          split; [lia|]; split; [lia | intros F; exact F] ].
Qed.

(** STORED's header: [false] only after a [go_bad] *)
Lemma back_stored_am_bad : forall s c r,
  match back_stored_am (mkW s c r) with
  | ARun ok w' => ok = false -> is_mode (w_s w') = BAD
  | _ => True
  end.
Proof.
  intros s c r. dst s. unfold back_stored_am. wred. run1; try exact I;
  first [ intros _; reflexivity | intros X; discriminate X ].
Qed.
