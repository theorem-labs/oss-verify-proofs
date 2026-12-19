(** * ZrZlibAsm — zlib face assembly: init + entry step + body walk + tail.

    OWNER: q6-asm-copier (q6-fixedtbl lane, zlib z-repro campaign,
    2026-08-20).  v2 (amendment #10).  Shape copied from the GREEN
    ZrRawAsm.v / ZrGzipAsm.v; the footer composes the landed lemmas.

    Section hypotheses (all three discharged in the footer):

    1. [zr_body_walk_flags] — the walk with the amended [zr_body_exit]
       agreement arm inlined: the h_flags clause (after h_wrap) plus,
       at #10, the exit [br_haligned] / bit-budget exports appended
       last; the [zr_body_entry] premise gains the matching two
       conjuncts, discharged at the face's entry state below.
       Discharged by [ZReproQ6W.zr_body_walk_fuel] (post-#10
       [zr_body_exit] unfolds to exactly the inlined trichotomy).
    2. [zr_zl_tail_len] — [Q6ZlibTail.zr_zl_tail] v3 verbatim (br_wf
       premise; the 32-bit stream-length export in the Z_STREAM_END
       arm).
    3. [zr_dec_split] — [Q6DecSplit.dec_stream_split] verbatim (the
       byte-alignment premise on the suffix; the unrestricted form is
       FALSE, machine-checked in Q6DecSplit; the zlib trailer is the
       4-byte adler32, so the split suffix is byte-aligned).

    Also proved here (no gap): [zl_head_ret] — an [inf_step] from a
    non-raw M_HEAD state preserves [q_ret]; needed because
    [Q6ZlibEntry.zr_zl_entry]'s BAD/DICTID arms do not export the ret of
    their existential state (a fourth, MINOR statement gap, closed
    locally below rather than reported, since it needs no landed-file
    amendment).

    Remaining residue after [zr_zlib_core_final] = the two leg Props.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Huff DeflateSpec
  InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZRepro ZReproQ6A ZReproL0C ZReproL0E ZReproQ6I Q6AsmSupport
  Q6ZlibEntry Q6ZlibTail Q6DecSplit Q6HuffResidue ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZrZlibAsm () := KReplay.lz_vm "#$8VI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx00!t-z5InfSt00I47Corelib4Init5Logic2eq!tG|4Mode00C!vUzh_mode!t+z5s_hdr!t'z4q_stK!w;~01C!x[73not!xt,7Numbers7BinNums1Z!wr~_wrapK!tJ?1!zDz7!{e$ep!uS|8inf_stepK!u7~tep!xC:6eq_ind!uS~_HEAD!t-z9inf_FLAGS!u7~_TIME!{A{inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;inf_COMMENT!{j~_HCRC!t-z:inf_DICTID!u8~!t0$!|s~_TYPE!v@~!t-$DO!t0~_STORE!#5@~_COPY_!wK~!t/$!u7~_TABL!~%~f_LENLEN!#6Nz<!vB%DE!t2~8!u=&!xV{7!t-&!{p~_LENEX!#34~_DIST!y^~!t-$!u9}!{r$MATCH!xS~_LI!u6~f_CHECK!y\~_LENGTH!y\~_DONE!wH~_B!#Fw{!t,$MEM!v<~_SYNC!#JR;sym!#Uh19Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK!scA2!#Vm73and!s~>7eqb_neq!u'88!#LW$_!#TDz5qmode!#TE~0=!#RBy2NB!#Tj|inf_nb!#Tj?2!sD=8positive!sKI3!u<z4q_brC!zq<andb!sD=negb!zr<4la!#T+tZBitsIn7br_hold!vXG1!#4Wzqset_br!t,~t_st!#;/zset_check!#f<{Stat!#cm|7w_wbits!#5Kzs_win!wC~!u4x8Checksum7crc32_z!#:'A1!sF=list!|J}h!z:%!tMB2!#3c;6shiftr!#3ey;br_initbits!#;>~02!#6Z;3or!#6Y<6modulo!#?m<add!vYBl!vYz:br_bits_of!#:P{ba!#9Nr;!t&&Fast@MSG_HEADER!#J$w4Base:Z_DEFLAT!#YMs!uA/BMSG_UNKNOWN_METHOD!yJ=ltb!|]~drop!#5Gu!ud/?MSG_WINDOW_SIZ!#iO{qcheck!#8i~flag!#:wz8set_dmax!#9qz9adler32_z!#69~0<!t+~e0:!#tb~tep02!#@Fzq_retI!~#y2BR00!#Q:77f_equal!vUz!$'1%1!{z~!$%k~3q_z!#;T{_ob!t&}!#G%{5q_out!#42z:!#F}%_atK!zm72eq!yc|6qset!x^|8z!zj$sg!#5U~0N!#];75False!$5G94True00K!sB=!$',89!s{$_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Plumbing.
   ========================================================================== *)

Lemma zr_zl_q0 : forall enc cap,
  inf_st0 {| g_st := zr_zi0; g_state_null := false;
             g_z := zr_zz0; g_inbuf := zlist enc; g_next_in := 0;
             g_avail_in := zlen enc; g_in_null := false;
             g_outbuf := zzero; g_next_out := 0; g_avail_out := cap;
             g_out_null := false; g_flush := Z_FINISH; g_walloc := true;
             g_wfresh := zzero |}
  = zrq zr_zi0 zr_zz0 enc 0 zzero 0 cap.
Proof.
  intros enc cap.
  unfold inf_st0, zrq.
  cbn [g_st g_z g_inbuf g_next_in g_avail_in g_outbuf g_next_out
       g_avail_out zr_zi0 s_hdr h_mode s_hold s_bits].
  f_equal; f_equal; lia.
Qed.

(** [br_wf] of a zrq reader at any in-range position. *)
Lemma zr_zrq_brwf : forall st z stream nxt obuf put cap,
  0 <= nxt <= zlen stream ->
  Forall (fun b => 0 <= b < 256) stream ->
  br_wf (q_br (zrq st z stream nxt obuf put cap)).
Proof.
  intros st z stream nxt obuf put cap Hn HBy.
  unfold br_wf, zrq. cbn [q_br br_bits br_hold br_have br_in].
  refine (conj _ (conj _ (conj _ _))).
  - lia.
  - change (Z.shiftl 1 0) with 1. lia.
  - lia.
  - intros j. unfold zlist.
    destruct (Nat.lt_ge_cases (Z.to_nat j) (length stream)) as [Hlt|Hge].
    + rewrite Forall_forall in HBy. apply HBy, nth_In, Hlt.
    + rewrite nth_overflow by exact Hge. lia.
Qed.

(** A HEAD step of a wrapped (wrap <> 0) stream preserves [q_ret]: every
    [InfCont] arm of [inf_HEAD] is a setter tower over [q]. *)
Lemma zl_head_ret : forall c q q',
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) <> 0 ->
  inf_step c q = InfCont q' ->
  q_ret q' = q_ret q.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZrZlibAsm ()) [] "#$T@p%1p%2p%3p'2g0000g001PS10Q10g002oS11g003IS12g004gS13g006ES14g007bS15f1O!s$$g009>S16O3g00:\S17Q!sc$;5S18g00;SS19Q14Q15f2!sY+=1S1:O3O1!sS%=OS1;g00?0f4f3O2g00@PS1<!sX$3g00B1S1=Q12Q13!sr&4!sr%!s:$1Q1;!s/$;f0g00BMS1>f6f5!so$Cmf5!tB$EN!s/&Fn!s/&HL!s/&I!sJ'K!sJ'L!sJ'NQ!s/&P1!sy+QS!s1+S3!s1+TSS1?!s4+V5!s1+WW!si&Y8!s/&ZX!sC+\9!s1+]\!s1+_@!sP&``!s/&b?!s/&ca!s/&eA!s/&fd!s/&hE!s/&i!s8'k!s8'lg!s/&nG!s/&of!s/%11!sJ$i201xn01120000P0!s#bQ1<!wi$3i211mpB0121f0Q16f2O6!wx'>f5f4O2Q1<f3!xW%12eg013AS1@g013aS1AQ!yU+5!xa':O2S1Bg014>S1CQ18Q18g014^!t#$@Q1Af1f0O2Q1CO3Q!zP$Q18f2f1O3O1S1DpB1!tr$!s@'1f0!zK&!se&2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g0159!tC%f0n2001!u}%!vl%000i221y!u}$2!s+$0!u+%Q1EpB1!s;$1120f0!ud,6!ud%S1FQ1:f3O3i232H0pB2123O4!tZ'CQ1B!vX$5Z!tj%Q!sW$O2!s4$!w-%@!|$$Q1?f8g0168S1Gf7g017UO2O2g0193S1HQ1;g01:OS1Ig01;mS1Jg01<KS1KQ!s%'g01=0S1L!th%MO1S1NO1S1OO1S1Pg01=US1Qf7O1O2S1R!tI%g01?1S1Sg01?OS1TQ1Ag01?mS1U!ue,8!ue'VQ1J!t;$!t3&WO2!uF$O1!s^%@KS1Xf0O1Q!tn$AjS1YQ!s%0!t}+!s5+YQ1N!t-%!s$7S1ZO2S1[!zH$Q1Gg01BOS1\g01CnS1]!vT$EMS1^Q1^Q!zX$FnS1_!t^%HNS1`g01ImS1a!u@-!ze&bg01KJS1c!sA&!uT$!ty+L!tP'dO1S1eO2!sL&n!yW'!yV$g01LkS1fQ1:g01NKS1g!s1&kS1hQ18O1O4S1iO2S1jQ1fg01OKS1k!vy$j!t[%C!sX%PjS1l!z7$UQ!ve+!v]1!tY$m!v;,nO2Q!sZ'g01QJS1o!sb/!xo$pO2S1qQ!sS%!ta&3O3S1rO4!y{&QjS1sf0O1!s4$SMS1t!xD%!y:&TkS1u!{#$UQ!xt&LO1!xl&Q!yM'UHS1vg01UhS1wg01VES1xg01VeS1yQ1p!~V%pO2Q1qO2!sl$mO1S1z!y]+S1{!xX$g01XGS1|Q1\f8f0O2S1}g01YcS1~!tg,!tG%Q1y!sq$MO1S20f0!u9$[OS21!sx$2!yP%|Q!sh$\nS23!sh/ug01^\S24Q1eQ1wQ1yQ20g01_9S25Q!sv%S26!u/&S27O2S28Q24Q1`Q1a!sm$_Q1bQ!y\,27!yB:S29!x_$27O2O!te+\Q1]f8Q29O2Q26!u4$`\S2!|e&<!sG$Gg01bGS2;Q!{Y&ceS2<g01eFS2=Q29Q1x!w\'!t,$S2>!vs'2g01ffQ1:Q1g!xn,S2?O!#46$2!xF'XQ26!yN&K!s%1O!}I02@!t%&g01hHS2Ag01ifS2B!ud3CO2Q1s!s|$S2DO2!v-010!v<1!s4=101g01kDS2EQ1}O1i241b!#;U'21112410124!sh1Q1<f6O1O3pB0124f1Q1Cf0!#;$+H!s+$IQ1PQ1Q!sP$2!y''S!yp'!#5[,7!ut'FQ!#5N/!#4I'!x8&7Q!#4:&!y/$A!y>'!sh+!#4'$2G!yH&7O1Q!#3d&7!yH3Q1iO2S2HQ1fQ!#3:$2H!#3:+Q!}x'Q!}s'Q!}n/Q!}i+2F!}i4{!z?-f7!{L%IQ!|l0!|H+2IQ!|C2Q!{i5!uG0!{i'!uG4S2J!{i;7Q2J!{i&Q!{d2Q!{_%7Q2<Q2=Q2JQ!{E-Q!{0$!z'$!y{aQ2EQ2I!sf$!yq4Q1<f5O1O3Q1R!yQ$H!y]/f0!yP?:!yP'K!yPA:!yP<:!yP0L!w/&:!yP-:!yP:M!yP-M!yPWK!yPA:!yP%N!yP;N!yPG!uG/!yP'!uG4S2O!yP;:Q2O!yPA:!yP'O!yPxS2P!yS$NO1S2Q!yV;8!yV%1!#G8$leS2Rf9O1Q2R!xO$3i251HpB1125f0g01nBS2S!y}&2PQ1<f9!sh%!y{7;!y9'!#Br/Q1Xf!s<$Z!vS%@!s%$!#EP0!z@-=!z@<=!z@0T!ww&=!z@-=!ww5U!zC&V!zC-V!zC/!#@|,3O1Q!#@]/Q!#@X$!s>$pO2S2W!#@P42X!{+,3!{+-S2Y!{/3!vG+!u@+!#@R5Q1vQ1wQ1xQ!#@>$3O!#@>%2!vt$!#@6+O2S2Z!{l,=f3O2S2[Q!#@+820!sp$!#?w$!|$'[!|$5!#?j/Q!#?e$!t#$\!tV&S2]O2!|M4!wT/!sG$!wT9^!|M%]!|M4=Q2^O2Q!t4$!|M9=!|M'^!#?N/!sq&!|Z-1!#?61\O1Q!#>m'Q2AQ!#>c2!x&$!sN$!#7`_1<f<!|l,Q2R!v'%Rf>!#>?$!|b%!{`'!{X-<!{X<<!{X0_!w&&<!{X-<!#6r9`!{U-`!{U:2!{U:2!{U+a!{U4!{R,2!#7X/<!~[$3g01o^S2b!uY$0!s+$;Q10f0f0g020;S2cg021ZS2dQ15!uv&?!uv<?!uv0e!uv&?!uv-?!yz5f!uy&g!uy-g!uy:5!uy:5!uy&!~M6h!uy,5!};%iO1!u~$g023:S2jQ!s8%Q!s-$g024US2k!s3'61S2l!s3'7MS2m!sU%2R!s-$O7S2nQ2cQ!v?/@!v?<@!v?0o!v?&@!v?-@!y7:p!v<-p!v<:6!v<:6!v<;!v9,6!v9%q!v9&Q2jQ!s3%Q!s-%2k!s-&l!s-&m!s-&R!s-$O7Q!u}5>!u}<>!u}0r!u}&>!u}->!y>5s!v$&t!v$-t!v$:4!v$:4!y>=u!v',4!v'%v!v'/v!v'&v!v'&v!v'&v!v'&v!v'&vO1O7i261ii271qi281rn0112600051012711127211271281112101i291epB0129Q2Y!#4J%!#K@'0!#<]42U!v\$g028jS2w!uw$:Q2XO3!#:{4f<!#5<%!sn-!wc'2s!#6f%!si+u!si,4!si,=O3Q1=!si0!~f'2f!si3h!si,5!si+!sb$!#6i&0!#6i$@!#@R$:2q'!us$:g02:MS2x!sM&?O1O2f>f0O6!sF$5f0O1!#^q$!s6%!#@#-!#=O5<!#=OM!u#$pO2Q2aO!#=O1!#=L+<f2O2S2y!#=L<2!#=L3y!#=LH!t#$z!tS&S2{!#=L5!#9H-!sG$!#9H6S2|!#=L${!#=L3<Q2|O2Q!t4$!#=L8<!#=L&|!#=L/{!#=LCz!#=LIz!#=LR!#:J'Q2!#d@$!#Ec6!wb$?f5O2S2}!wb$S2~O1S30!wh65!wh+S3!wk+}!wkI5O2S3!y@'S33!wk6!#;=-!sG$!#;=734!wk$33!wk4?Q34O2Q!t4$!wk9?!wk&34!wk/!sq'!wk=32!wkI32!wkW>!#B'0?!~@-!#B'5!wx$>f4O2S35!|\+<f=!xY%!#?x6!#9V'g02:gS36Q1\fAf7O2S37g02<ES38Q2jQ37O1!sy%2S39O1g02=eS3!uj$jQ39!#7q$!s-$2k!s-&l!s-&m!s-&R!s-$O7S3;!#:v+!tA%Bf8O2S3<Q!t<&<O1S3=!t?+>O1Q!t:+>!t:&>!t:&>!t:&>!t:&>!t:&>O1O7Q!t:5@f6O2S3?!t:'?!uP-@!t7/@!t7&@!t7&@!t7&@!t7&@!t7&@O1O7!#:/E!#:&%30!xI&!#:&,2~f>!#9G+|Q3?!ta$f?!#8q+|Q37!s;$!#8C6BO!#_G&:Q!#88'AO1O2f@!#88J!~,-4!#6o235!~&I!z:$A!~&+B!~&6!#@%-!sG$!#@%73C!~&%B!~&4>Q3CO2Q!t4$!~&9>!~&'C!~&0B!~&DA!~&JA!~&E!}-,31!#6a=37!vv$S3DO1S3E!v|B!}M$F!v|+G!v|5!#D@-A!#D@,!w:&AO1Q!s]$!s2%!w:3!#cZ$3G!{r%I!w=0AQ3HO2Q!tM$!w=9A!w='H!w=0G!w=DF!w=JF!w=I@!#630A!|00!#6353?!{B+<f?!#6&E!#3N%Cf9O2S3J!#3N&JO1!so%2S3K!#3N-K!#3N%K!#3N%K!#3N%K!#3N%K!#3N%K!#5s$L!t73Df:O2S3M!t7'M!t7-N!t7/N!t7&N!t7&N!t7&N!t7&N!t7&N!#5p$!t71!#6{$3=!t%+O!t%/O!t%&O!t%&O!t%&O!t%&O!t%&O!#5bQE!wx&!#5b,3Df@!#5b/<!ta$fA!#5b/J!s;$!#5b6D!#5b6CO1O2fB!#FtL!}786O2S3P!}7+Q!#555!#Q7-!sG$!#Q76S3R!|y%Q!#553@Q3RO2Q!t4$!|v9@!|v'R!|v0Q!|vDPO!|vIP!|v7!|',3I!#5#=!u;%C!#4=5C!#4=4CO1!w$3!|a$S!w$+T!v_%C!v_5UO2Q!sO$2!|'$VO1S3W!vI3C!vI'U!vI0T!vI3S3X!vL4S!vLJSO1S3Y!#Fy$Z!vR5B!#4<0C!zb0!#CI7Q1]fB!v_6B!v_5B!v_58O2S3[!v_+\!v_%B!v_5]O2Q!sO$!y|+fA!#5SKQ1]fE!tr6E!tr5E!tr5;O2S3^!tr+_!tr%E!tr5`O2Q3^O2S3a!#5S&aO1!u$%2S3b!#4P-b!#4P%b!#4P%b!#4P%b!#4P%b!#4P%b!#6d$c!uH6F!uH6F!uH5F!uH5<O2S3d!uH+!#Yh%F!uH5fO2Q3dO2S3g!uH'g!uH-h!uH/h!uH&h!uH&h!uH&h!uH&h!uH&h!#7u$!uH7D!uH6D!uH5D!uH5!|d$i!uH+j!uH%D!uH5kO2Q3iO2S3l!uH'l!uH-m!uH/m!uH&m!uH&m!uH&m!uH&m!uH&m!#9<QW!|x&!#9<-VfB!#9</l!ta$fC!#9</a!s;$!#9<6F!#9<+S3n!#9?+EO1O2S3ofD!#9BD!#4;0B!#4;&]!#4;/\!#7^C[O!#48H[O1!~$J15!te,E!te'`!te0_!#5z4p!th4^!thES3qO1!xk$qO1!tu$^O1S3r!xn$!#d,%!s-%m!s-&R!s-$O7S3s!tz3F!tz'f!tz0e!vaDd!twGt!tw&t!tw&d!zd&t!tt&t!tt&t!tt&t!}-%!tt4D!tt'k!tt0j!vp5u!tw4i!twGv!tw&v!tw&iO1S3w!tz$!#dr%!s-%m!s-&R!s-$!|`PZ!|`5!{2%!#;p2oQ1X!#|,$0O2!zeD3YO2!}N/!sy%u!sy6:!syLw!~41!sy%p!sy6;!syLrO2Q3nQ!~DA!vl$401!#>&$f1O1i2;2b!$Dm$;!sJ;!sDk!s+$4!#4\$!$$+'QQ!$$++=!s8$EQ1\f;f!~w&;Q1;p-!#t8$?CS3xg02?`Q3x!s%%!y63012720!y6&012100!y6%g02@<Q1<f:!y8&!sp$@X!#6D+!w2$R!#x\$f0O2!vW/!u1,i2<1n!tD$<01!$'--!ud+<!s+$5!se'2!se'5i2=2Hw!s2$=i2>2H!$Lp$>!s+$:!s+$7i2?1c!s1$?o").
Qed.

Section ZlibAsm.

(** GAP 1 — the walk with the flags clause (marked) added to the
    agreement arm of [zr_body_exit], plus the #10 exit exports (marked)
    appended last; legs re-plumbed at discharge time exactly as
    ZrRawAsm's footer does. *)
Hypothesis zr_body_walk_flags : forall c q,
  zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  (exists k q' out,
     inf_iter k c q = Some q'
     /\ dec_stream_from (br_stream (q_br q))
          (ob_slice (q_ob q) 0 (o_put (q_ob q)))
        = Some (out, br_stream (q_br q'))
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
     /\ br_wf (q_br q')
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) <> 0
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))  (* THE GAP *)
     (* amendment #11: h_check/h_total frame conjuncts — carrier
        q7-decode; g1 census; q6 pre-ruling;
        #10 shape *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ W2Stream.br_haligned (q_br q')                        (* #10 *)
     /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)  (* #10 *)
  \/ (exists k q', inf_iter k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s, inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfCont _ => False
           | InfRet _ _ => False
           | InfDead _ => False
           | InfFuel => True
           end).

(** GAP 2 — [Q6ZlibTail.zr_zl_tail] v3 verbatim (discharged in the
    footer). *)
Hypothesis zr_zl_tail_len : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_STREAM_END
     /\ ob_slice (q_ob q'') 0 (o_put (q_ob q''))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
     /\ h_mode (s_hdr (q_st q'')) = M_DONE
     /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))
     /\ (32 <= length (br_stream (q_br q)))%nat).

(** GAP 3 — [Q6DecSplit.dec_stream_split] verbatim (the byte-alignment
    premise; the unrestricted form is FALSE — see
    [Q6DecSplit.dec_stream_split_unrestricted_false]).  Discharged in
    the footer. *)
Hypothesis zr_dec_split : forall b1 b2 out rem,
  dec_stream_from (b1 ++ b2) [] = Some (out, rem) ->
  (length b2 <= length rem)%nat ->
  (exists k, length b2 = (8 * k)%nat) ->
  dec_stream b1 = Some out.

Theorem zr_zlib_core_asm : forall cap b0 b1 body ad y,
  0 <= cap ->
  cap <= 4294967295 ->
  zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
  zr_inflate Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
  dec_stream (bytes_bits body) = Some y.
Proof.
  intros cap b0 b1 body ad y Hc0 Hcap Henc HBy.
  set (rest := body ++ be32 ad) in *.
  assert (HBy' := HBy). rewrite Forall_forall in HBy'.
  assert (Hb0 : 0 <= b0 < 256) by (apply HBy'; now left).
  assert (Hb1 : 0 <= b1 < 256) by (apply HBy'; right; now left).
  unfold zr_inflate.
  rewrite zr_init_15'.
  unfold zr_inf_call, inflate_model.
  cbv beta iota zeta.
  cbn [g_state_null g_out_null g_in_null g_st g_z g_inbuf g_next_in
       g_avail_in g_outbuf g_next_out g_avail_out g_flush g_walloc
       g_wfresh orb andb negb].
  rewrite zr_zl_q0.
  match goal with |- context [inf_loop _ ?C _] => set (C0 := C) end.
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  match goal with |- context [inf_loop ?F ?C ?Q] =>
    destruct (inf_loop F C Q) as [s|] eqn:ELOOP
  end;
  cbv beta iota;
  [ intro Hrun | discriminate ].
  (* the header step, three arms *)
  destruct (zr_zl_entry zr_zz0 b0 b1 rest zzero 0 cap Hb0 Hb1)
    as [ (q' & EN & HmB)
       | [ (q' & EN & HmD & HdD)
         | (z' & dm & EN) ] ];
  change zr_ic with C0 in EN;
  pose proof (inf_iter_one _ _ _ EN) as HE1.
  - (* BAD: one more step to the DATA_ERROR leave *)
    pose proof (zr_bad_absorb C0 q' HmB) as HBA.
    pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HBA) as HC.
    pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
    cbv beta iota in Hrun.
    destruct (inf_leave C0 (qset_ret q' Z_DATA_ERROR)) as [q3 r] eqn:ELV.
    try rewrite ELV in Hrun; cbv beta iota in Hrun.
    assert (Hne : r <> Z_STREAM_END).
    { pose proof (zr_leave_ret_ne C0 (qset_ret q' Z_DATA_ERROR)) as HNE.
      rewrite ELV in HNE. cbn [snd] in HNE.
      apply HNE.
      cbn [q_ret qset_ret].
      unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
    cbn [r_ret r_q] in Hrun.
    rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
    discriminate Hrun.
  - (* DICTID: NEED_DICT ret or an out-of-input leave, both non-END *)
    assert (Hret' : q_ret q' = Z_OK).
    { rewrite (zl_head_ret C0
                 (zrq zr_zi0 zr_zz0 ([b0; b1] ++ rest) 0 zzero 0 cap) q'
                 ltac:(reflexivity)
                 ltac:(cbn [zrq q_st zr_zi0 s_hdr h_wrap]; lia) EN).
      reflexivity. }
    destruct (zr_dictid_absorb C0 q' HmD HdD)
      as [ (q2 & HL1 & Hq2) | (q2 & HL1) ].
    + (* out of input: leave with ret Z_OK *)
      pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 q2) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 q2) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE. rewrite Hq2, Hret'.
        unfold Z_OK, Z_STREAM_END. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* InfRet Z_NEED_DICT: the model returns 2, not STREAM_END *)
      pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      cbn [r_ret r_q] in Hrun.
      change (Z_NEED_DICT =? Z_STREAM_END) with false in Hrun.
      cbv beta iota in Hrun.
      discriminate Hrun.
  - (* PASS: M_TYPE at flags 0; the walk *)
    set (qe := zrq (zr_zist_t M_TYPE dm) z'
                   ([b0; b1] ++ rest) 2 zzero 0 cap) in EN, HE1.
    assert (HBW : br_wf (q_br qe)).
    { apply zr_zrq_brwf; [| exact HBy].
      rewrite zlen_app. change (zlen [b0; b1]) with 2.
      unfold zlen. lia. }
    assert (He : zr_body_entry qe).
    { unfold zr_body_entry.
      refine (conj HBW (conj _ (conj _ (conj _ (conj _ (conj _
                (conj _ (conj _ (conj _ (conj _ _)))))))))).
      - unfold qe, zrq. cbn [q_ob o_put]. lia.
      - unfold qe, zrq. cbn [q_ob o_left]. lia.
      - unfold qe, zrq. cbn [q_ob q_out o_put o_left]. lia.
      - unfold qe, zrq. cbn [q_out]. lia.
      - reflexivity.
      - unfold qe, zrq, zr_zist_t, zr_zi0. cbn [q_st s_tab t_sane]. lia.
      - reflexivity.
      - reflexivity.
      - apply zr_haligned_bits0. reflexivity.
      - unfold qe, zrq. cbn [q_br br_have br_bits].
        change (0 / 8) with 0. lia. }
    destruct (zr_body_walk_flags C0 qe HC0 He ltac:(reflexivity))
      as [ (k & q' & out & HI & HD & HS & Hwf' & Hop' & Hol' & Hsum & Hm'
            & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hck' & Hto' & Hws'
            & Hwh' & Hsn' & Hha' & Hbud')
         | [ (k & q' & HI & HB)
           | (n1 & s' & HL & HM) ] ].
    + (* AGREEMENT: the zlib tail at q' *)
      destruct (zr_zl_tail_len C0 q' HC0
                  ltac:(rewrite Hwr'; reflexivity)
                  ltac:(rewrite Hfl'; reflexivity)
                  Hwf' Hm' Hl')
        as [ (n2 & qx & HT & Hr2)
           | [ (n2 & qx & HT & Hr2)
             | (n2 & qx & HT & Hr2 & Hob2 & Hmd2 & Hwsz2 & Hslen) ] ].
      * (* ret preserved = Z_OK: not STREAM_END *)
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 qx) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE. rewrite Hr2, Hr'. vm_compute. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * (* DATA_ERROR: not STREAM_END *)
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 qx) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE. rewrite Hr2.
          unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * (* Z_STREAM_END: the success path *)
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        destruct (zr_leave_done_fin C0 qx ltac:(reflexivity) Hr2 Hmd2
                    ltac:(rewrite Hwsz2, Hws'; reflexivity))
          as (Hr3 & Hob3).
        rewrite ELV in Hr3, Hob3. cbn [fst snd] in Hr3, Hob3.
        rewrite Hr3 in Hrun.
        rewrite Z.eqb_refl in Hrun.
        cbn [r_ret r_q] in Hrun.
        injection Hrun as <-.
        rewrite Hob3, Hob2, HS.
        replace (ob_slice (q_ob qe) 0 (o_put (q_ob qe)))
          with (@nil Z) in HD by reflexivity.
        assert (HBS : br_stream (q_br qe) = bytes_bits rest).
        { unfold qe, zrq. cbn [q_br].
          replace (zlen ([b0; b1] ++ rest) - 2) with (zlen rest)
            by (rewrite zlen_app; change (zlen [b0; b1]) with 2; lia).
          replace 2 with (zlen [b0; b1]) by reflexivity.
          apply zr_br_stream_at. }
        rewrite HBS in HD.
        unfold rest in HD. rewrite bytes_bits_app in HD.
        apply (zr_dec_split _ _ _ _ HD).
        2:{ exists 4%nat. rewrite bytes_bits_length.
            unfold be32. cbn [length]. reflexivity. }
        rewrite bytes_bits_length.
        unfold be32. cbn [length].
        lia.
    + (* BAD out of the walk *)
      pose proof (zr_bad_absorb C0 q' HB) as HBA.
      pose proof (zr_iterloop_compose k C0 qe q' 1 _ HI HBA) as HC1.
      pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 (qset_ret q' Z_DATA_ERROR)) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 (qset_ret q' Z_DATA_ERROR)) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE.
        cbn [q_ret qset_ret].
        unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* EXIT: leave with the entry ret, or fuel *)
      pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HL) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      destruct s' as [q2|q2|q2 r0|m0|].
      * contradiction HM.
      * cbv beta iota in Hrun.
        destruct (inf_leave C0 q2) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 q2) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE.
          rewrite HM.
          vm_compute. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * contradiction HM.
      * contradiction HM.
      * cbv beta iota in Hrun.
        discriminate Hrun.
Qed.

End ZlibAsm.

(** THE composition: the three Section hypotheses discharged by the
    landed walk (ZReproQ6W.zr_body_walk_fuel — post-#10 [zr_body_exit]
    unfolds to exactly the inlined trichotomy), the landed tail
    (Q6ZlibTail.zr_zl_tail) and the landed split
    (Q6DecSplit.dec_stream_split).  The zlib face's remaining residue
    after this theorem = the two leg Props. *)
Theorem zr_zlib_core_final :
  ZrHuffFixedLeg -> ZrHuffDynLeg ->
  forall cap b0 b1 body ad y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
    zr_inflate Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
    dec_stream (bytes_bits body) = Some y.
Proof.
  intros HFix HDyn.
  apply zr_zlib_core_asm.
  - intros c q Hc He Hm.
    exact (zr_body_walk_fuel (S (length (br_stream (q_br q)))) c q
             HFix HDyn Hc ltac:(lia) He Hm).
  - exact zr_zl_tail.
  - exact dec_stream_split.
Qed.

Print Assumptions zr_zlib_core_final.
