(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_slow_model.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 ZCorollaries SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_slow_model () := KReplay.lz_vm "##cTI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG1!v982eq!v8>6modulo!sF<9bits_inj'!sI<4landC!tI78eq_ind_r!tg29Datatypes4bool00C!sF<andb!tH<7testbi!wh=8ltb_spec!tO<8BoolSpec!vB>3ltbC35stdpp7tactics<f_equal_helpK!w>;1!v586!v5%!t><Amod_pow2_!wC$low!sQ<>pow_pos_nonneg!xo84True!uU>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!wa<div_mo!y-93no!|d>ad!v9=3mul!sC=div!sC<=!vs%s_bou!wB>!sM$neg!sM25!v&$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!{J<list01I!wB5:ZM!s1';!tv%Proof!#5Z3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option02!v{<8B!uI&C!yl@CZ!sT$Checker_soundK!#7R@1!sxA=!sx0C!z$<4fi!#9'96eq_sym!tUB2!}x<6eq_d!#8@36Specif7sum!#9i%!sf<bits_!sF=?!sF$above_log!x~J3!sv<4log!uD=<log2_lt_pow2!{SF7!t]I!#>i85False!}'8!zz27!#A-=N!#@a-!#4N7!u?7!#5B:!v~E5Psatz06!sOK!tl=3nat!sEC1!u2N1!#7-?3!|++4Bool!s'$<andb_false_r!y'<9land!#@f$99OSSVerify6!tC$s4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t%_P<Z_slow_model3ILIC!txm;ds_strstart!s}n8ds_ins_h!szn<ds_hash_mask!s~n9ds_w!s{s=!t{'shif!vxb6ZIface7arr_get!uqsindow!s{n7ds_head!sybRefDeflSlow37insl_s!uqo>ds_prev_length!#G/<su!#MK<3leb!tbn?set!tc0!}Gnset!w\g!sz4prev!zPoset!#3@tset!#5<i9!s~&Lz;update!~D$!~>ms!~>p7!{K&!tnh6wrap16!sr`!#:j0A!va-_range!#?^J4!#B5=3Pol!#Ig-!#\;53!#Vd73a!#Lt9!#C713!#DjE5!sJF!#FF<3eqb!yjmin!ssi<!xo%!wp%!sxh;!#:q%_set!w>E4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma tr_flush_bits_strm' : forall s, ds_strm (tr_flush_bits s) = ds_strm s.
Proof. intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Definition fbo1 (X : deflate_state) (last : Z) : deflate_state := tr_flush_block X (fb_buf X) (fb_len X) last.
Definition fbo2 (X : deflate_state) (last : Z) : deflate_state := set_block_start (fbo1 X last) (ds_strstart (fbo1 X last)).
Definition fbo3 (X : deflate_state) (last : Z) : deflate_state := tr_flush_bits (fbo2 X last).

Lemma fbo_eq : forall X last,
  flush_block_only X last = (if fp_len (fbo3 X last) =? 0 then fbo3 X last else fp_tail (fbo3 X last) (fp_len (fbo3 X last))).
Proof. intros X last. unfold flush_block_only. cbv zeta. rewrite flush_pending_eq. unfold fbo3, fbo2, fbo1, fb_buf, fb_len. reflexivity. Qed.

Lemma tfb_keep : forall X last,
  ds_strstart (fbo1 X last) = ds_strstart X /\ ds_lookahead (fbo1 X last) = ds_lookahead X
  /\ cs_out_rev (ds_strm (fbo1 X last)) = cs_out_rev (ds_strm X)
  /\ cs_avail_out (ds_strm (fbo1 X last)) = cs_avail_out (ds_strm X).
Proof.
  intros X last. unfold fbo1.
  pose proof (tfb_lz_view X (fb_buf X) (fb_len X) last) as V. unfold lz_view in V.
  split; [congruence|]. split; [congruence|].
  rewrite tr_flush_block_strm. destruct (_ && _); [destruct (ds_strm X)|]; split; reflexivity.
Qed.

Lemma fbo3_strm : forall X last, ds_strm (fbo3 X last) = ds_strm (fbo1 X last).
Proof. intros X last. unfold fbo3, fbo2. rewrite tr_flush_bits_strm'. reflexivity. Qed.

Lemma cs_emit_out_len' : forall c l, length (cs_out_rev (cs_emit c l)) = (length (cs_out_rev c) + length l)%nat.
Proof.
  intros c l. unfold cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]. cbn [DeflateState.cs_out_rev cset_out_rev].
  rewrite rev_append_rev, length_app, length_rev. lia.
Qed.

Lemma fp_tail_out : forall s len,
  cs_out_rev (ds_strm (fp_tail s len)) = cs_out_rev (cs_emit (ds_strm s) (arr_slice (ds_pending_buf s) (ds_pending_out s) len)).
Proof. intros s len. unfold fp_tail. cbv zeta. destruct (_ - _ =? 0); reflexivity. Qed.

Lemma fbo_out_mono : forall X last,
  (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm (flush_block_only X last))))%nat.
Proof.
  intros X last. rewrite fbo_eq. destruct (tfb_keep X last) as (_ & _ & EO & _).
  pose proof (fbo3_strm X last) as ES.
  destruct (fp_len (fbo3 X last) =? 0).
  - rewrite ES, EO. lia.
  - rewrite fp_tail_out, cs_emit_out_len', ES, EO. lia.
Qed.

Lemma flush_ok_fbo : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 ->
  fb_safe X (fb_buf X) (fb_len X) last /\ SendModel.BINV 65536 X /\ 0 <= ds_strstart X - ds_block_start X < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start X /\ 0 <= ds_strstart X <= 2 * ds_w_size X /\ 0 <= ds_lookahead X <= 2 * ds_w_size X
  /\ (forall j, 0 <= j < 2 * ds_w_size X -> 0 <= arr_get (ds_window X) j < 256)
  /\ SendModel.BINV 65536 (fbo2 X last) /\ ds_pending (fbo3 X last) <= 65536
  /\ 0 <= ds_pending (fbo3 X last) < 2 ^ 31 /\ 0 <= ds_pending_out (fbo3 X last)
  /\ ds_pending_out (fbo3 X last) + fp_len (fbo3 X last) <= 65536
  /\ 0 <= cs_total_out (ds_strm (fbo3 X last)) < 2 ^ 64.
Proof. intros X last F LB. unfold flush_ok in F. rewrite LB in F. exact F. Qed.

Lemma fbo_buf_ok : forall X last, flush_ok X last -> ds_w_size X = 32768 ->
  fb_buf_okP (fb_buf X) (fb_len X) /\ fb_len X = ds_strstart X - ds_block_start X
  /\ (0 <= ds_block_start X -> fb_buf X = Some (ds_block_start X)) /\ (ds_block_start X < 0 -> fb_buf X = None).
Proof.
  intros X last F Hw. unfold flush_ok in F. cbv zeta in F. destruct F as (_ & _ & Hd & _ & Hs & _).
  apply (fb_buf_ok_core X); [exact Hd| exact Hs| lia].
Qed.

Lemma land_low_irrel : forall a b hm, 0 <= hm < 2^31 -> a mod 2^32 = b mod 2^32 -> Z.land a hm = Z.land b hm.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_model ()) [] "##~Hp%1p%2p%3p'2g0000S10Q!s%$g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q!s@$4DS1;Q!s%,!sD$!sH%<O1S1=O2S1>O2S1?O2S1@g004iS1A!t_%5CS1Bf3Q16Q!sw$Q18!s%1!su+!sy%CO2S1DO2Q1Bf2Q1DO2O3g005cg006FS1Ef4f2O2Q1Ef3!s/%0Q!uQ$6dS1Fg007BS1Gg007bS1Hg008@S1If6f1O2Q1If4f1O2S1JO2Q1GQ1AQ1Gf0Q1IQ1Ef6f5O2f2O2O3i201bpB0120Q1F!sQ$HQ1If5!sn%!se/!s@&7!t\%If5!sh$2f0O3!sg%g008af1Q1=O2g009CS1KQ15!s8&Q12Q1=f1!sB%gS1L!s?&O3Q1Lf2!sK&GQ!s[%3!s[/3O2S1M!tU0:f5O2S1NQ1If8!s2%OO2!sC&9!s7%PQ1OO2O3f1Q15f4!tg':DS1Q!sp$!ss%NO1!s-$PO1Q1O!s%$!sE+GpB1000!sF$HQ1NQ1Pg00:aS1R!sI2!sO+!t2$;;S1S!sE$IQ1Bf:!xP$S1Tf5!wW3f:f6O2S1U!ve'Q!s_/9!s_&V!uH%W!wT-!sF$;!sF$f6!wN/!x7$0Q1V!s+$!sS&f0f6!w~$Q1Tf6!xi%11z!sX$1Q!uD&WO2!sE%6!u^%;WS1Xf9Q1Cf5g00<BS1Y!{E$!z|$ZQ15Q13Q1:O2S1[!wr$3!sB$!s?'!u1$\!v>/S1]!sN'!s\$^g00<jS1_g00=FS1`!t,%f1!uC$000i222Ha!tu$2S1aQ1^Q1_!si'!t-$b!t-+!sI$cQ!tr&!}f$dQ!tg,=!tg,!}}$e!tg1f!t&'!tR%=!tR,!tL'g!tL1>O2!tI1hg00=jS1if=!tj$!sO%f!tF$b!s\'Bf?!~M%2!yN1i!s>&!s[&?!s[2A!ud&j!s^1g00>[S1kf@!sF$g00?<S1l!xe$0Q1DQ13O3S1mO1S1n!s<%fAg00?US1og00@2S1pQ1Dg00@OS1q!t6&O2Q1jO2O3!t4+@lS1r!sD&Q1\Q11!tj,B!tj&sO2S1t!w&$s!uZ0g00ASS1u!sP&!sH$!ti$2S1v!sq$!s7%BfC!sq&w!v#&w!sL$!sn-B:S1x!sM&Q1m!u_'qfD!s`&y!ui$!sV,`S1z!sC&!sV-BfE!sV&{fE!sU'Q1q!s=+|!sM&F!s6&}!s6$k!s6&Q!vk+GQ1oQ!va$Q1qfG!sT&~O2Q1B!s5'20!vi,Q1r!s=&!vd3H!sS&1!v?%21!va0Q1u!sH&Q!vQ2I!s^&!w{$2Q22!vQ0Q1x!sH&!vL0J!s[&3!vL-Q1z!s>&!vG0K!sQ&4fK!vG/!s='5!sM&L!s6&6!s6$!uN&fL!uC$fL!|<$Q15fJQ1CO2fK!sF&N!s<%O!}I%27!#<;$CFS28g00CfS29O1g00DRS2:Q!s3&E2S2;Q10f1O2S2<g00EPS2=Q10!sE%nS2>g00FRS2?!s;'G=S2@g00G\S2AQ2Ag00H<S2Bg00H\S2CQ!sQ&Q2@Q!sG$Q!sB$I@S2D!tc%IkS2E!uS$9O2S2Fg00JNS2Gg00K5S2H!sA$=O2S2IO4g00KXS2JO7S2Kg00L8S2LQ2AO1Q!t:9Q!t5$Q2FQ2GQ!ss&CO2O4Q2JO7O8g00LZ!s_,BO2S2Mg00M<f0f2!#7g$g00MnS2!vr$A!s6%NNf0f2O2Q2NO3dg00O:!t%$3f1O3O4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!xZ&5f!uo'P!#>,%C!#5p/6f0fNfIO2i277__arith!ss$7i283H1!#6^$8i292H9!s2$9f1f0O2n20010!s#$12!s/&i2:2r0!se$:i2;2q!s2%;i2<2H8!s2$<i2=2H7!s2$=i2>2H6!s2$>i2?2H5!s2$?i2@2H4!s2$@i2A1r!s1$Ai2B1q!s1$Bi2C2H3!s2$Ci2D2H2!s2$Di2E2H1!s2$Ei2F2H!tP%Fi2G1H!s1$Gi2H6__sat!sA%Hi2I!s6%!s]%Ii2J!s6%!sy%Ji2K!s6%!t=%Ki2L!s6%!to%Li2M!s6%!u3%MS2QO4O6Q1NQ1Xf:Q1Cf5Q!s:%O8!#=c&OO2O8i2N2Hl!vs$Nf0O!}M%=f4O2g00OY!sO%g00P5S2Rg00PUf8Q13!sE$Q5S2S!#5=%!s;$3S2TQ1lQ2TO1O2Q!sC+9!sC&U!sC$UO1!#?\+:f7O2Q2RO3f!#?r$0f:!sT&V!#@6&3!s+$@!s[,1f:!s[&i2O2Hm!y\$Oi2P2hm!uA$P!#67,3O2Q1e!u#%Uf9O!zX%Of;f0f:O7i2Q1e!s9$Q!uv%lQ2V!~p$R5f;f8Q1ZQ1]Q1aQ1cQ1dQ1fQ1gQ1hQ1i!#<B%!#4X%@O!#=#$t!#=M2B!sL/BO!#=M0!#:4%2W!#>,2k!#:b'!#9@&D!#9@,yO2Q2W!#9+0D!#9+5{O2S2XQ15Q1{!#8}3E!#8}5}!tx&}!#8s3F!#8H2~!#8i1G!sG221fH!#8_-!#:^&Y!sC$!#Kw$k!#9r'!u\'J!u\,2!x%$B!#:&'Z!uf1J!uf524O!#;b$4!uc4K!uc526!uc%26!uc4L!uc3qfM!s9&!uj0M!sN3BfN!s9$fN!uq/!s:%S2[!sJ&O!s6&\!#;R/OO2Q27!s3&PO2S2]fN!s5&Q!uO$fR!#;n%0Q28Q29O1Q!#;<%Q2<Q!#;$%Q2>!#978!#9N?!#9H$3O2S2^g00R^S2_Q2F!#9V%S2`Q!#:>'`O8Q2MQ2OpB212!#4A$!#47$5!#8D,4!u0&1O2S2a!#8=1Tf!w5$2127!#8'$!#7}B!sR$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#78$I!s+$J!s+$K!s+$L!s+$M!uA$0!#J5$!uA%b!yW%f2!#Ty$f1!#G4$5g00SES2cf3O1f!yc+S2d!zO$cf2O1!#S:$5!#U\&!#R~$S2!#K-%Q2e!sQ&4O1f3!#FR,Scf2!v9$3f1!v;00!v;'!s+&120i2R1!#L}$R!u2&2bQ2d!wF-!s+%Rf0f<Q1=!#56>!#Jr%2f!x9&AO!#4k-w!#4a0S2gQ1i!#Ho&2h!sZ&C!sZ%2X!sR1iQ1k!#5S'j!~],E!#5;,|O2Q1{!~S,S2kQ1r!#HP&2l!#5A0}!~Y%1}!~Y0S2mQ1u!#Ht&2n!~_10!~_&0!~_0S2oQ1x!#Hk'p!#5%,Y!~^-S2qQ1z!#5,'r!sM-2fI!sL,sQ1q!#HS't!sF$Z!#5S%!#50&u!uw,K!#5V,5O2Q24!uw/vQ1r!#H$'w!#5R06!#5R%6!uw2xQ1u!#HL'y!#J<2!#4p$S2z!v%&z!v%2{Q1x!sK+|!uZ-[!v%0}Q1z!#5='~!sM-\fO!sL+30Q1q!#5S&31!#5c%P!s6&!#8`$1Q2]Q15fP!#Ih$33!}2&QO2fO!yj&RO2S34Q15fS!sL&5!#5iWg00TIS36!#6,UFg00TmS37Q2^!#HR&6!#5y+!#7$9!#6C,!t+@^Q2G!#6{+O8!#6oG!yU$!{0$3g00UTS38!w>%Q2a!vc&!#VS1!#75'UfJf!y|$!#77~!#77j!#4^92fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ!};/2uQ2vQ2wQ2xQ2yQ2{Q2|Q2}Q2~Q30Q!zb%!zX/!zN$fQ!z5$fOQ34Q!z:Z!#OMEg00V!tO$!#=3%:O2g00VTQ1<O1O3!#=1&39!yl+39!y@H?!#NE%>!#NE3Uf1!#=-~!#=-lO!uL%G!#;x%;O!#gk&!y4~!y4JQ2cfQO1fN!y811!#nX%W2Q29g00WRg00X>S3:!s>%XgS3;!s1%YPS3<Q!s%'g00YoS3=O1O1S3>O1O1O2Q!s]$Q!sX$Q3>O2!s1'=O2O!~`%ZNO2!zV'O3Q!#Xm+[!sa$!#Xp$2O2f1!s2&3!#VM$!zuBK!#5<B!#6NW!#Y/$!#pd%2S3?Q!#6YQ!t+@IQ2_!t2'8!t2+@!t+&!t&a^Q2_Q3?!sr4!#ZdD!tO+O8!s$%!}qAi2S4__x2!s4$Si2T4__x!#lA$T!yw+Q2P!#8X%!#`H$Q!#8S'1M!#<+%5!#E[$4f5!#8\3!#8h1!s+$S!s+$T!~{$RQ2cfUO1fIfJfMf2O!#Y;$7i2U3H1!#S`$U!#3?$!#39M9!s+$!#3?:!#39-!#3K$!#3?:!#39A!s+$GO4i2V2NZ!tt$Vf0O1i2W1si2X1n!t|$12W00021112Q1112X!s^$WO4!#V~%2RQ1OO3!#q<%2R!#q$,HQ1If<f7O2f0O!#sr&;f7O2S3Af!#fc%!#vI,!sc-f0Q1HQ3AQ2R!sM?Q2R!#q~-!s?$2R!t:&U!s1$g00[XS3BQ1UO1O6!tT+6O2S3C!sT%3BQ3C!sD%If9!#r|%!#^C$G!t&$Nf0O1n2002!#K''211000!s'$i2Y2b!#]A$Yi2Z2b!xB%Z!#y5%5f4O2!#wo%\8S3Df5f4f1O3!t>$!#yW$!sH&Q3Df6!sC'i2[2Hn!tN$[!s+$XO3i2\1E!s3$\!s+$O!s+$P!uw%!s+$Ro").
Qed.

Lemma lxor_mod32 : forall a c, (Z.lxor a c) mod 2^32 = Z.lxor (a mod 2^32) (c mod 2^32).
Proof. intros a c. apply SymEx2Expr.lxor_mod. lia. Qed.

Lemma swrap32_mod64_mod32 : forall v, (bv_swrap 32 v mod 2^64) mod 2^32 = v mod 2^32.
Proof.
  intros v. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma hash_mach : forall s ih c, 0 <= ds_hash_shift s < 32 -> 0 <= ds_hash_mask s < 2^31 ->
  Z.land (Z.lxor (bv_swrap 32 (Z.shiftl ih (ds_hash_shift s mod 32)) mod 18446744073709551616) (c mod 18446744073709551616)) (ds_hash_mask s)
  = update_hash s ih c.
Proof.
  intros s ih c Hs Hm. unfold update_hash. rewrite (Z.mod_small (ds_hash_shift s) 32) by lia.
  apply land_low_irrel; [exact Hm|]. rewrite !lxor_mod32. change 18446744073709551616 with (2^64).
  rewrite swrap32_mod64_mod32, wrap32_mod, Z.mod_mod by lia. f_equal.
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma update_hash_range : forall s ih c, 0 <= ds_hash_mask s -> 0 <= update_hash s ih c <= ds_hash_mask s.
Proof. intros s ih c Hm. unfold update_hash. rewrite Z.land_comm. apply SymEx2Expr.land_upper. exact Hm. Qed.

Lemma shl32_shr31 : forall h, 0 <= h < 2^32 -> Z.shiftr (Z.shiftl h 32 mod 18446744073709551616) 31 = 2 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Definition ILI (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2^31 /\ ds_hash_mask X = 32767 /\ ds_w_mask X = 32767 /\ 0 <= ds_hash_shift X < 32
  /\ (forall j, 0 <= j < 65536 -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < 32768 -> 0 <= arr_get (ds_head X) j < 65536).

Lemma ILI_step : forall X mi, ILI X ->
  ILI (insl_st X mi) /\ ds_strstart (insl_st X mi) = ds_strstart X + 1 /\ ds_prev_length (insl_st X mi) = ds_prev_length X - 1.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slow_model ()) [] "#$orp%1p%2p%3p%4p'2g00\[S10g0000S11g00^6S12f1O1g000NS13g000iS14g001ES15g00_ES16f2O1O2Q13!s%$4Q!s@$`\S17!s@%g001cS18Q!s7%g002?S19g002\S1:g003:S1;g003_S1<O1O1S1=Q!s@$4DS1>Q!s%,!sD$!sH%?O1S1@O2S1AO2!tN$g004iS1BQ!u6$b0S1Cf2O1Q1:Q!sk0!s%5?!s}'!s$1S1DO!uL%!sz&cHS1E!sz%!s@'!ui,d]S1F!v''8Q!s2%!tK$;!s%1!u;-GO1S1HO1S1I!u;&Q11!s{+f0O2S1JQ18f0!so7!s%5H!t#'K!u@3L!s,%MO2O2S1N!u//f6S1O!uW%gCS1Pf4O1f1O3S1Q!uA&Q!tL$KO1S1RO2O2pB1000i201jpB1120!u+'!tz-LO1S1S!t=%T!t=+Q!t8'hXS1U!t8,V!t8&VQ!tq%!t0%!t'%O2!s$'!sm$2g00ikS1Wf3f!t+$XO1!wk+Q16Q1X!y|$?US1YQ16f3!wM&<O1O2O!x<,k>S1Z!sT'lXS1[Q1Z!sT3O2O2f0!u3'6f4!{S3Q17f5!xc+!s2$Q!zQ+!tc'C!s=%!ye/Q1E!s;1!sv+F!sv-!s2$Q!y41N!vl2Q1Pf7!vg'\!s_&\Q!wq/!wl-!wR3Q1U!sd,]!sd&]!wME!uu-6!uu-6!uu96!uu76!uu:!sv,!s2$!uuF8!u7'^!s_&^!uuO!sd+_!sd&_!uu>!sf$2Q1Wf7f6O2S1`!z=3!s7$!z8$7!z87Q1Z!sJ&!z-$7!z-9!v}-8!v}-8!v}99!v}79!v}:9!v}-9!v}H;!v?'a!s_&a!v}O!sd+b!sd&b!v}C!uM':!uM7:!uM::!uM-:!uMH<!tg'c!s_&c!uMO!sd+d!sd&d!uM<!sd$!yJ$;f:O2S1e!yJ3e!yJ+;!yJ<e!yJ+;!yJ9!vU'<!vU7=!vU:=!vU-=!vUH?!uo'f!s_&f!vUO!sd+g!sd&g!vUA!u6'>!u6:>!u6->!u6H@!tP'h!s_&h!u6O!sd+i!sd&i!u6:!xc,?f>O2S1j!xc3j!xc+?!xc<j!xc+?!xc?Ef@!v>:A!v>-A!v>HC!uX'k!s_&k!v>O!sd+l!sd&l!v>?!tw-B!tw-B!twHD!t9'm!s_&m!twO!sd+n!sd&n!tw8!x5,CfBO2S1o!x53o!x5+C!x5<o!x5+CO!#8>@FfD!v#-D!v#HG!uA'p!s_&p!v#O!sd+q!sd&q!v#=!tO:H!si'r!si&r!tOO!sd+s!sd&s!tO6!wN,GfFO2S1t!wN3t!wN+G!wN<t!wN+G!wN9!uW:J!tq'u!tq&u!uWOK!sd'v!sd&v!uW6g00m5!u7&J!tk/S1wfIO2g007BS1xQ1x!t1$!t4+6g00mRS1y!s@$0f0g00nmS1zg010AS1{g011US1|g012jS1}fL!t5&L!t51~O2S20g014BS21Q20Q17Q20O1!u~+!s4&YQ1~Q1=O2S22O3O3S23O2g015VS24Q11g016cS25!sU$g006FS26!sZ$E!s9$O2!v:+!s6$S27Q23O3O4O2Q!sh$Q!s8$g0186S28Q1~O1!sC%0n010!s#$20100!x;&!u?129O2S2:O1S2;!#3n27Q!s?%<!wP%2<!#B,5!sI$!#<03!s<2!}g,!sx&=!sx&=!}gEQ!wr+2Q1zQ1{Q1|Q1}fN!w^&N!uE1>O2S2?Q21Q2?!u8$?!wY0!s4$YQ2>!wY&@!wY%A!vj,5!sK%26!sK$E!s4$!wJ0?O1S2BQ2A!wJ1BQ2AQ28Q2>!wE'?!wE8!t~2CO2S2!#6]&2E!v6&E!|@NQ!se,F!se&F!#KY?!x//2;Q1~!~T/!x#$29!~C'g019BQ1}fK!w5&K!u51GO2S2HQ17!s?%!~a'K!w,&G!w,&IO3S2Jg00<BS2KQ1=Q1@O2S2L!~@$5!sL&M!uP'@!~Y&5!z/$!u<+000S2N!sK'!sY$Og00<jS2Pg00=FS2Q!t&%f1O3pB0000i212HapB0121S2RQ2OQ2P!si'!t'/!sF$S!zj/fM!uZ%T!#9V%MO!#9V$S2U!sJ'CfNO1O2f8!s[,O!s[%V!s[&P!s[+W!|h/fQ!sM%X!sM$!s5$!t]$S2Y!t&,R!t&$H!s[,S!s[%Z!s[&T!s[+[!#TT$W2g00CfS2\g00WRg00X>!#3i$:_!s-%;H!s-&i!x1&g00XgS2]!sg%YPg00YoS2^!#88$Q!s?$Q2^O2O3g00ZN!sX$CFS2_Q2\O1!s<$DRS2`!s5$g00E2Q11f!tv$ag00EPS2bQ1!#^Z$EnS2cg00FRS2d!s;'G=S2eg00G\S2fQ2fg00H<S2gg00H\S2hQ!sQ&Q2eQ!sG$Q!sB$I@S2i!u+%Ik!z5$<O2S2jg00TmS2kg00K5S2l!sA$DO2S2mO4g00KXS2nO7g00L8S2oQ2fO1Q!t49Q!t/$Q!sj&5O2S2pg00R^S2qQ2jO4Q2nO7S2rO8g00LZ!sj,gO2S2sg00M<f0f2g00:aS2tQ1xg00MnS2uO2!}&$xg00NNf0f2O2Q2uO3dg00O:!t?%f1O3O4S2vi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{\$5!sr$BQ11f0!#78%4!t&%2S2w!{e-5f0Q1CfVO1fIO2i267__arith!s{$6i272H2!sy$7i282H!t,%8f1f0O2n20!#5C&12!s/&i292H0!sL$9i2:1H!s1$:!sW?;6__sat0!tA$;i2<!s6%1!s6$<!|$+Q2HO1S2xO2eO4!|e,21Q!#4:+2JO3S2yO2Q14Q2yQ2xO2!z{$;;!v0$C!#;O$1!se01}fM!#5?%M!#5?0zO2S2{Q17!s?%!#5?&M!#5?%z!#4>%|!#9F$}!tE&}f0O2O2i2=1z!ut$=!wK$f?O6!u,10Q17!t_%!t$'LO1Q!#>p&~!su&~!{0$O2Q2}!}}%<GS3!#G7,2>O2S31!#<b&!#b@&AO2S32O2S3!#=;-C!#:%$DO3S34!#=S-!s>-5!#=U1!#5E$S36!#54%N!#54&37O2S38!#=^=fP!#:D%39!#8+$39!#;'5S3!{b%!#;-3!#<T$1U!sm$2Q28!wm&P!wm/O1S3;O4!t5%!#@D%3<!#;S5S3=O2S3!vM$?O2S3@O2S3!vF$B!#;e/>Q2>O3S3C!s7'CQ2CO3S3DO2Q30Q31Q3BQ2t!sB$!#?Z%!v4%!um'NO1Q!#?M%3E!~T&1f0Q3EO3S3FeS3GQ3FQ2LQ2NQ2RQ!#9z1!#8v$3H!w7&Q!w7+I!sJ'!u}$R!zl03JO2S3Kf!|@+F!#91%3!#<_$F!#91$!sn$M!#:5/U!sM%N!#9X%U!#9X&3O!t=0V!t=1PO2fL!sk,W!s<%Q!sk&X!sk+R!vE$!#90$Q!#9%%Q2aQ!#8p%Q2c!#7,8rQ!#7OHpQ2qg01<b!s4$j!#7`&!tw,SO3S3T!#7_%O8Q2sQ2v!#6T$!#6H$!#6?$!#67$S3U!se$J!uq+f!z&/!yg/5S3Vf0Q16fZO1fUO!st%6!#6+$!#5~B!#5x$!#5sB!#5i$!#5_$i2>5heq_!#7A$>!zG$3Q3AQ30Q1JQ32Q!yk83HQ!yM'f4O2f<Q3LQ!xo%3NQ!xQ'f8!x<$3QQ3Rp-0!wyXg01=ES3W!x=:g01=i!sB7f3O6S3XO7!x_,r!wmCi2?4__p!#:,$?!u$&13Q1Jf1O2Q!#;&0!s+$?f0Q14f<Q1DO2f<f=O3!wv~12<!wm'!w[>8f4!|3$!w[68f8!sA%!w[bQ!wV:3X!|eBjQ2qQ2m!|E'7!}DJjg00JNS3Yg00V1S3ZQ!#B'+=O2S3[g00VTS3\!#yL$3!#B/&3]!xbC!xZ2f1Q14!#@m$2O2Q18f!#3x&^!xk:Q15f<O2S3_!xn~!xn2O4!}_$4Q3@f!}a$35Q3?f=!s1$8Q3!}~%6Q37!}uDQ1F!#J<$S3`!}}:Q1FfVO1!yM,!#6zd!}ADS3a!#60%!}+1S3bf0Q1FfZO1f6!#5t~!||K!v_&!#;J%c!}+7!v_&!sI$!vbb!|lB3Y!{}'IO2!{k+d!w?+3d!w?Ee!sf$8f0!sk$!{i&I!#:C2f!wM,5!wM~!wM-!{[&:Q3=f!#KQ$Tg006d!s1$x!#N~$7bg01>Mf2f1O2g01>jQ!#Cr,O3O2S3gQ3;!#a[+!#Dz%!#YW,00!#bo%!tq$=Q3gQ!#a5+!{v%x!#BW$28Q3J!#C$+UfRO1f3!ss3S3!#oX%3h!#Dn%f0g01@7!#A8%Q!#A80iO!#Jg-8Q3iO1S3j!si&jQ19Q1=!sW$GO1S3kO2S3l!#IA$!#Dj&1}fRQ3JO2Q17!zZ%!#Dq&!s3$YQ3JQ1=O!#J1$3m!#Dy'4Q3mO3S3neQ3nQ!#YT$3kO2Q!#YF'3!#n[&5Q3l!#YF0!#X^%!#Y-$3k!#Y-+!ve$1!#X}/!sb0!sC$!#F26!#Hh'W!#Hh2o!v+&o!sp$!sX6X!sX3!#ki%3p!wI'5!sY3Y!sY1!sV%!sD+Z!sD1!tF+3_Q18f<Q1S!tV8\!tV3!#l[%3!#l[&f;!#99%>!|y%?!sp21Ff_O!#nW+_!#3L%!t96`!t93!#m'%3r!t9'!#ET'Ffa!sz-b!sz417fc!sG+!s2$Q1A!tC8d!tC3!#mb%3!#mb&fZ!sz,e!sz-f!sz+!#5]y!#>b$3[Q3\!|8$!#>R'!#9{+!#:EC!#EL;!#7-MM!#7-'O7O8!#6|B!#6y'!yv$2w!w9+f!#?t%2!#Q92!#79'!#4>$!w]%h!w]1f=f>!#@#&i2@2H!#7P$@i2A2H!#A8$A!#YB>B2H!tn%Bi2C2H3!s2$C!#80A!#KswD!#Zd$!vX%Di2E!s6%!uR%E!#8v$!s+$:f7!#8S$i2F1bn0112F01!#j]$!sG$FQ3<g01AI!#8o-f1Q3;O5O6i2G2Hj!tj$G!s+$0O4!s$,Q30Q3CQ3D!#>X?B!z?$JQ3JO3S3t!#>W5!sH%PQ3PO3!#>VJ!z7?3TQ2kQ!#QL'!#>#Bu!uq$!#ZI$Yf0!#9{-vQ3vO3!#>&&w!#QG'O!#^~$!#BO~!#BOB!t~%[Q1Z!#WQ2xQ3xO3S3y!w1;!s\%!#Vp1zQ3z!wEhg01BZ!~^'SO3S3{!wU${!wUJ|!wU-[!wU1}Q3}!wU,~f0Q1Z!wU~!wU2O4O4i2H1!#Uz$Hi2I2H!s2%I!s+%Q1!#{_/Q1y!#v^+2H!#d{'Q2H!#?r,!s4%2IO3O3S40!#v5/!s@$6Q2GQ1E!s4$O!#v5-HO1S41Q40!#v5/!s8$Q28Q2G!#v5%!x]%!#sm042O2S43O1S44O!#zC3!s?%5!#:D$45!#zC643O!#zC5!s<1!#=S+!sx&6!sx&6!#zCI!v[+{!v[${!v[${!v[0{O1Q!#gJ%47!v[0{!v[&z!v[${!v[2{O1S48Q47!v[18Q47!v[$z!v[0!#i1049O2S4:!#eT%4;!uL&;!#yYN!se,!#e+%4<!#yYK44Q2G!#yY-!w=$4!$+v%eQ!#i7/GO2S4=!xP2fK!u?%>!#?m%K!#?m%S4?O2S4@!xY/!sC%DO3S4A!x[/!s>-B!x]2!t,'C!#B9%K!#B9%S4DO2S4E!xf>fM!v6'!#|i%4F!#iK64G!vx;!sg,H!sg&H!#h}64!t]$JO2S4KO2S4LO2S4MO2S4N!w1/2G!w1$S4!#6:&42!w/$S4P!#h}$4=Q4N!#7I22TQ2UQ31f8Q2VQ!#zF$2XQ2YQ3KfHQ2ZQ2[Q3UQ!#ci&VO1fQ!#PL~212<!t|$@Q4M!s/$>Q4?!u,9!y:+!#|w&!u92!sF+!#|;&!uE&aQ!#W:$7!uE$2!uE~!uE%!u398!#mE'A!u388!#Or'A!u3-!#HLW3]!#GH+]!#FPF32Q!#^}0!vM,1!vM~!vM$!#C4$4AQ4Lf>!s1$BQ4Kf:!s1$EQ4J!s/$CQ4D!{3:6!{36`!xl5F!uE$6!xl~!xl>37!ts6c!ts,eQ!#ZN&V!#ZN~!#ZN&!w:&GQ4If2f1!#Ga24OQ4P!u?:C!u?6t!u?,uQ!#Ec&V!#A4~!#A4$!tq:D!tq6y!tq,|Q!#C#&!tq~!tq'!vq$1!#B\32HQ!#@w$QO1S4R!#@w5!s?$S!#8w%S!#@w7Q!#@w7Q!#@w:!sx$T!sx&T!#@wH2{Q!#?:$U!#:Z&!$b0%4V!#?:O!se+W!se&W!#?:LR!#?:2Q!#?:-!#PH/!x;%F!sc$2Q1WfJfIO2S4!$cQ2!s7%w!s|0!s9$[Q1Z!$DT0!t5&i2J3Hhb!xi$Ji2K3Hw!s3%K!xv'11!yD8:i2L3Hsh!s3$L!yK+!sS<M3Hwm!s3$M!sSEN3Hh!sS%N!sSEO3Hi!tU%O!sSEP2Hs!s2$P!sREQ2mi!s2$Qi2R1X!s1$Ro").
Qed.

Lemma slow_insert_last : forall X mi, ds_prev_length X = 1 -> deflate_slow_insert 1 X mi = insl_st X mi.
Proof.
  intros X mi H. rewrite deflate_slow_insert_step. cbv zeta.
  replace (ds_prev_length (insl_st X mi)) with 0 by (unfold insl_st; dsred; lia). reflexivity.
Qed.

Lemma slow_insert_more : forall n X mi, ds_prev_length X = Z.of_nat (S (S n)) ->
  deflate_slow_insert (S (S n)) X mi = deflate_slow_insert (S n) (insl_st X mi) mi.
Proof.
  intros n X mi H. rewrite deflate_slow_insert_step. cbv zeta.
  replace (ds_prev_length (insl_st X mi) =? 0) with false; [reflexivity|].
  symmetry. apply Z.eqb_neq. unfold insl_st. dsred. lia.
Qed.
