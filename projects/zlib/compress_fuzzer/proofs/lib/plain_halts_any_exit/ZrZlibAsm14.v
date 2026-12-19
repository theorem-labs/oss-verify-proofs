(* the zlib 1.4 twin of ZrZlibAsm, RT's inflate at 1.4. Cut: untainted top-level declarations (imported from ZrZlibAsm), 1.3.1-only declarations no 1.4 consumer needs. *)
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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZrZlibAsm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Q6AsmSupport14 Q6HuffResidue14 Q6ZlibEntry14 Q6ZlibTail14 Spec.PngModel.Inflate14 Spec.PngModel.Inflate14Iter ZRepro14 ZReproQ6W14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZrZlibAsm14 () := KReplay.lz_vm "#$8rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate6InfCtx00!t-z5InfSt00I47Corelib4Init5Logic2eq!tG|4Mode00C!vUzh_mode!t+z5s_hdr!t'z4q_stK!w;~01C!x[73not!xt,7Numbers7BinNums1Z!wr~_wrapK!tJ?1!zDz7!{e$ep!uSt9!t/&14:inf_step14K!u;~tep!xG:6eq_ind!uW~nf_HEAD14!y8z9inf_FLAGS!t/z8inf_TIME!{I{inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;inf_COMMENT!u9~_HCRC!t-z!|t$DICTID!u8~!t0$!|s~_TYPE!v@~!t-$DO!t0~_STORED!|x~_COPY_!wK~!t/$!#8]{!|z$TABLE!#8^s!t3,=inf_LENLENS!t5~>!vL%DE!t6~!#<1'LEN_!t2~9!t2&!#=<{!u;'EX!#3H~_DIST!#8u~DIST!u9}!wL$MATCH!t/z7!wL$I!u6~f_CHECK!y\~_LENGTH!y\~_DONE!wH~_BAD!t,~_MEM!v<~_SYNC!#Jj;sym!#V+19Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK!scA2!#W173and!s~>7eqb_neq!u'88!#Lo$_!#T`z5qmode!#Ta~0=!#R^y2NB!#U-|inf_nb!#U-?2!sD=8positive!sKI3!u<z4q_brC!zq<andb!sD=negb!zr<4la!#TDs7ZBitsIn7br_hold!vXG1!#4Wzqset_br!t,~t_st!#;/zset_check!#fX{Stat!#d1|7w_wbits!#5Kzs_win!wC~!u4x8Checksum7crc32_z!#:'A1!sF=list!|J}h!z:%!tMB2!#3c;6shiftr!#3ey;br_initbits!#;>~02!#6Z;3or!#6Y<6modulo!#?m<add!vYBl!vYz:br_bits_of!#:P{ba!#9Nr;!t&&Fast@MSG_HEADER!#J$w4Base:Z_DEFLAT!#Yas!uA/BMSG_UNKNOWN_METHOD!yJ=ltb!|]~drop!#5Gu!ud/?MSG_WINDOW_SIZ!#ic{qcheck!#8i~flag!#:wz8set_dmax!#9qz9adler32_z!#69~0<!t+~e0:!#tz~tep02!#@Fzq_retI!~#y2BR00!#Q:77f_equal!vUz!$'M%1!{z~!$&/~3q_z!#;T{_ob!t&}!#G%{5q_out!#42z:!#F}%_atK!zm72eq!yc|6qset!x^|8z!zj$sg!#5U~0N!#];75False!$5c94True00K!sB=!$'E89!s{$_ind".

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Plumbing.
   ========================================================================== *)


(** [br_wf] of a zrq reader at any in-range position. *)

(** A HEAD step of a wrapped (wrap <> 0) stream preserves [q_ret]: every
    [InfCont] arm of [inf_HEAD] is a setter tower over [q]. *)
Lemma zl_head_ret14 : forall c q q',
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) <> 0 ->
  inf_step14 c q = InfCont q' ->
  q_ret q' = q_ret q.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZrZlibAsm14 ()) [] "#$S7p%1p%2p%3p'2g0000g001PS10Q10g002oS11g003IS12g004gS13g006ES14g007bS15f1O!s$$g009>S16O3g00:\S17Q!sc$;5S18g00;SS19Q14Q15f2!sY+=1S1:O3O1!sS%=OS1;g00?0f4f3O2g00@TS1<!sX$3g00B5S1=Q12Q13!sr&4!sr%!s:$1Q1;!s/$;f0g00BQS1>f6f5!so$D5f5!tB$EV!s/&G6!s/&HT!s/&J!sJ'K!sJ'M!sJ'NY!s/&P9!sy+Q[!s1+S;!s1+T[S1?!s4+V=!s1+W_!si&Y@!s/&Z`!sC+\E!s1+]l!s1+_!th'a8!s/&b[!s/&d=!s/&e]!s/&g!s}'ha!s/&j!s8'k!s8'mC!s/&nc!s/%10B!s/&1!sJ$i201xn01120000P0!s#bQ1<!wi$3i211mpB0121f0Q16f2O6!wx'>f5f4O2Q1<f3!xW%13Ag013]S1@g014=S1AQ!yU+5!xa':O2S1Bg014ZS1CQ18Q18g015:!t#$@Q1Af1f0O2Q1CO3Q!zP$Q18f2f1O3O1S1DpB1!tr$!s@'1f0!zK&!se&2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g015U!tC%f0n2001!u}%!vl%000i221y!u}$2!s+$0!u+%Q1EpB1!s;$1120f0!ud,6!ud%S1FQ1:f3O3i232H0pB2123O4!tZ'CQ1B!vX$66!tj%Q!sW$O2!s4$!w-%@!|$$Q1?f8g016TS1Gf7g0181O2O2g019OS1HQ1;g01:kS1Ig01<IS1Jg01<gS1KQ!s%'g01=LS1L!th%MO1S1NO1S1OO1S1Pg01>1S1Qf7O1O2S1R!tI%g01?MS1Sg01?kS1TQ1Ag01@IS1U!ue,8!ue'VQ1J!t;$!t3&WO2!uF$O1!s^&gS1Xf0O1Q!tn$BFS1YQ!s%0!t}+!s5+YQ1N!t-%!s$7S1ZO2S1[!zH$Q1Gg01BkS1\g01DJS1]!vT$EiS1^Q1^Q!zX$GJS1_!t^%HjS1`g01JIS1a!u@0b!zh&cg01KfS1d!sD&!uW$!t|+L!sU'eO1S1fO2!sL&n!yZ'!yY$g01MGS1gQ1:g01NgS1h!s1%OGS1iQ18O1O4S1jO2S1kQ1gg01OgS1l!v|$kO!|E$C!sX%QFS1m!z:$UQ!vh+!v`1!tY$n!v>,oO2Q!sZ'g01QfS1p!sb/!xr$qO2S1rQ!sS%!ta&3O3S1sO4!y~&RFS1tf0O1!s4$SiS1u!xG%!y=&UGS1v!{&$UQ!xw&LO1!xo&Q!yP'UdS1wg01VDS1xg01VaS1yg01WAS1zQ1q!~Y%qO2Q1rO2!sl$nO1S1{!y`+S1|!x[$g01XcS1}Q1\f8f0O2S1~g01Z?S20!tg,!tG%Q1z!sq$MO1S2!~H$g01[kS22!sx$23!yS$}Q!sh$]JS24!sh/vg01_8S25Q1fQ1xQ1zQ21g01_US26Q!sv%S27!u/&S28O2S29Q1S!tK$cO1Q25Q1bQ28O2O2!zh&!u-%Q27!tZ$a8S2!|6&<Q1\!{/%bcS2;Q!{&&dAS2<g01ebS2=!th$_Q1cQ!zW,28!z=:Q1y!wT'!sK$S2>!vk'2g01gBQ1:Q1h!xf,S2?O!#41$2!x>'XQ27!yF&K!s%1O!}D02@!t%&g01hdS2Ag01jBS2B!ta1S2CO2Q1t!s|$S2DO2!u'2!s4K101g01k`S2EQ1~O1i241b!#;P'21112410124!sh1Q1<f6O1O3pB0124f1Q1Cf0!#:{+H!s+$IQ1PQ1Q!sP$2!x{'S!yh'!#5V,7!ut'FQ!#5I/!#4D'!xA$]f7Q!#45&!x+$AQ1`Q!#3~$!sh+G!#3~$2H!xH&!w<$!#3_%7!xH5jO2S2IQ1gQ!#35$2I!#35+Q!}s'Q!}n'Q!}i/Q!}d+2F!}d4|!zd/7!{G%JQ!|g0!|C+2JQ!|>2Q!{d+2H!{d%2G!{d67!{d$Q!{_2Q!{Z%7Q2<Q!{P+!v-0!{P'!v-5!{@-Q!{'$!y~$!yvaQ2EQ2J!sf$!yl4Q1<f5O1O3Q1R!yL$H!yX/f0!yK?:!xa'K!yKA:!yK<!sh+L!yK&M!vC&:!yK-:!yK:N!yK-N!yKWK!yKA:!yK%O!yK;O!yK>M!yK&L!yK6:!yK?:!yK1!v-/!yK':!yK~!yK,S2P!yN$OO1S2Q!yQ;8!yQ%1!#G%$mAS2Rf9O1Q2R!xJ$3i251HpB1125f0g01n^S2S!yx&2PQ1<f9!sh%!yv7;!y4%!ys1AQ1Xf!s<$Z!vu%@!s%$!#EA0!z;-=!z;<=!z;'T!z;&U!w3&=!z;-=!w33S2V!z>&W!z>-W!z>/!#@m,3O1Q!#@N/Q!#@I$!s>$qO2S2X!#@A42Y!{#,3!{#-S2Z!{&3!vJ+!uC&!#@C7Q1wQ1xQ1yQ!#@/$3O!#@/%2XO2Q!#@#,O2S2[!zg,=f3O2S2\Q!#?u821!sp$!#?h$!{{'\!{{5!#?[/Q!#?V$!t#$]!tV&S2^O2!|H'U!|H&TQ2^!|H3=Q!sZ$!|H9=!|H1!x;/!t-%!x;6!#??/!t=$!|U01!#?#1]O1Q!#>^'Q2AQ!#>T2!wz$!sN$!#7V_1<f<!|g,Q2R!u<%Rf>!#>0$!|]%!{['!{S-<!{S<<!{S'_!{S&`!v>&<!{S-<!#6h9a!{P-a!{P:2!{P:2!{P+b!{P4!{M,2!#7N/<!~Y$3g020:S2c!u\$0!s+$;Q10f0f0g020WS2dg0226S2eQ15!uy&?!uy<?!uy'f!uy&g!uy&?!uy-?!~N5h!u|&i!u|-i!u|:5!u|:5!u|&!~K6j!u|,5!}9%kO1!v%$g023VS2lQ!s8%Q!s-$g0251S2m!s3'6MS2n!s3'7iS2o!sU%2R!s-$O7S2pQ2dQ!vB/@!vB<@!vB'q!vB&r!vB&@!vB-@!y=:s!v?-s!v?:6!v?:6!v?;!v<,6!v<%t!v<&Q2lQ!s3%Q!s-%2m!s-&n!s-&o!s-&R!s-$O7Q!v$5>!v$<>!v$'u!v$&v!v$&>!v$->!yD5w!v'&x!v'-x!v':4!v':4!yD=y!v-,4!v-%z!v-/z!v-&z!v-&z!v-&z!v-&z!v-&zO1O7i261ii271qi281rn0112600051012711127211271281112101i291epB0129Q2Z!#4V%!#K='0!#<d42V!v\$g029FS2{!uw$:Q2YO3!#;#4f<!#5H%!sn-!wf'2w!#6r%!si+y!si,4!si,=O3Q1=!si0!~o'2h!si3j!si,5!si+!sb$!#6u&0!#6u$@!#@Y$:2q'!us$:g02:iS2|!sM&?O1O2f>f0O6!sF$5f0O1!#^i$!s6%!#@--!#=S5<!#=SM!u#$qO2Q2bO!#=S1!#;o+<f2O2S2}!#=P<2!#=P3}!#=PH!t#$~!tS&S30O!#=P'`!#=P%_Q30!#=P2<Q!sZ$!#=P8<!#=P0!#:8-!t-%!#:87!#=P+!t=%!#=P?~!#=PI~!#=PR!#:K'Q2[!tD$!#Eb6!uy$?f5O2S31!wZ$S32O1S33!w`65!w`+S34!se&31!wcI!t0$5!wc+6!wc,g!wc&fQ36!wc3?Q!sZ$!wc9?!wc1!#;z-!t-%!#;z5!wc06!wcC35!wcI35!wcW>!#B#0?!~0-!#B#5!v-$>f4O2S37!|L+<f=!xQ%!#?q6!#9I'g02;CS38Q1\fAf7O2S39g02<aS3:Q2lQ39O!xk%O2S3;O1g02>AS3<!#7a$3;!#7a$!s-$2m!s-&n!s-&o!s-&R!s-$O7S3=!#:i+!tA%Bf8O2S3>Q!t<&>O1S3?!t?+@O1Q!t:+@!t:&@!t:&@!t:&@!t:&@!t:&@O1O7Q!t:5@f6O2S3A!t:'A!uP-B!t7/B!t7&B!t7&B!t7&B!t7&B!t7&BO1O7!#9wE!#9r%33!xI&!#9r,32f>!#97+}Q3A!ta$f?!#8a+}Q39!s;$!#836BO!#_4&:Q!#8$'AO1O2f@!#8$J!}}-4!#6_237!}zI!z:$C!}z+D!}z,vO!}z%uQ3D!}z3>Q!sZ$!}z9>!}z1!#@X-!t-%!#@X5!}z0D!}zDCO!}zIC!}zE!|~,34!#6Q=39!vn$S3EO1S3F!vtB!}E$G!vt+H!vt+!#Cz-A!#Cz%3I!#Cz$3J!w8%3IQ3H!w8%S3K!w;,AQ!sy$!w;9A!w;03J!w;&AO1!ss$!s2&!w;>H!w;DG!w;JG!w;I@!#6%0A!{~0!#6%53A!{8+<f?!#5xE!#3D%Cf9O2S3L!#3D&LO!#:}%2S3M!#3D-M!#3D%M!#3D%M!#3D%M!#3D%M!#3D%M!#5i$N!t73Df!x4$O!t7'O!t7-P!t7/P!t7&P!t7&P!t7&P!t7&P!t7&P!#5f$!t71!#6q$3?!t%+Q!t%/Q!t%&Q!t%&Q!t%&Q!t%&Q!t%&Q!#5XQF!wx&!#5X-Ef@!#5X/>!ta$fA!#5X/L!s;$!#5X6D!#5X6!}g$fB!#FZL!}586O2S3R!}5+S!#5'+rO!#5'$qQ3S!#5'2@Q!sZ$!|n9@!#5'0!#Q_-!t-%!#Q_7!|n-S!|nDRO!|nIR!|n7!{{,3K!#4u=1\fC!vC&!{|$T!ug&S3UO1S3V!um3C!um0!#4l-C!#Jd&:O2!v'&CO1!wP,!t%$!wF%W!v>%C!v>@W!v>3S3X!vA4T!vAJTO1S3Y!#FT$Z!vG5B!#4%0C!zO0!#C+8B!vT&8O2S3[!y=/fA!#4:LE!sl&;O2S3\O2S3]!#34&]O1!sz%2S3^!~1/^!~1&^!~1&^!~1&^!~1&^!~1&^!#4E$_!tB3F!tB&<O2S3`O2S3a!tB'a!tB-b!tB/b!tB&b!tB&b!tB&b!tB&b!tB&b!#4P$!tB4D!tB&!yp$cO2S3d!tB'd!tB-e!tB/e!tB&e!tB&e!tB&e!tB&e!tB&e!#4iQV!x`&!#4i-UfB!#4i/d!ta$fC!#4i/]!s;$!#4i6F!#4i+S3f!#4l+EO1O2S3gfD!#4oD!|v1B!|v<B!|v5B!|v0[!|v+h!|v%B!|v@h!#46C[O!|sI[!#46$!{iF15!u`,E!u`<E!u`5E!u`0\!u`+i!u`%E!u`@i!#3X4j!uc4\!ucES3kO1!za$kO1!up$\O1S3l!zd$k!zd&k!zd&!#d;%3!#d;$3m!uu3F!uu<F!uu5F!uu0`!uu+n!uu%F!uu@n!xWD`!urGo!ur&o!ur&`!}U&o!uo&o!uo&o!uo&o!~q%!uo4D!uo<D!uo5D!uo0c!uo+p!uo%D!uo@p!xf5q!ur4c!urGr!ur&r!ur&cO1S3s!uu$r!uu&r!uu&r!uu&r!#4LQZ!#4L4!~v%!#;D2pQ1X!#{3$1O2!}VD3YO2!#5:-!sy%q!sy6:!syLs!#5x0!sy%j!sy6;!syLlO2Q3fQ!#60@!vl$401!#t]$f1O1i2;2b!$Cd$;!sJ;!sDk!s+$4!#8H$!$#2'QQ!$#2+=!s8$EQ1\f;f!#5h%;Q1;p-!#s@$?_S3tg02@<Q3t!s%%!y63012720!y6&012100!y6%g02@XQ1<f:!y8&!sp$A4!#:0+!#ZF$!#wg$f0O2!vW/!u1,i2<1n!tD$<01!$&4-!ud+<!s+$5!se'2!se'5i2=2Hw!s2$=i2>2H!$Kg$>!s+$:!s+$7i2?1c!s1$?o").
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
     inf_iter14 k c q = Some q'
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
  \/ (exists k q', inf_iter14 k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s, inf_loop14 n c q = Some s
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
  (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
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

Theorem zr_zlib_core_asm14 : forall cap b0 b1 body ad y,
  0 <= cap ->
  cap <= 4294967295 ->
  zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
  zr_inflate14 Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
  dec_stream (bytes_bits body) = Some y.
Proof.
  intros cap b0 b1 body ad y Hc0 Hcap Henc HBy.
  set (rest := body ++ be32 ad) in *.
  assert (HBy' := HBy). rewrite Forall_forall in HBy'.
  assert (Hb0 : 0 <= b0 < 256) by (apply HBy'; now left).
  assert (Hb1 : 0 <= b1 < 256) by (apply HBy'; right; now left).
  unfold zr_inflate14.
  rewrite zr_init_15'.
  unfold zr_inf_call14, inflate_model14.
  cbv beta iota zeta.
  cbn [g_state_null g_out_null g_in_null g_st g_z g_inbuf g_next_in
       g_avail_in g_outbuf g_next_out g_avail_out g_flush g_walloc
       g_wfresh orb andb negb].
  rewrite zr_zl_q0.
  match goal with |- context [inf_loop14 _ ?C _] => set (C0 := C) end.
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  match goal with |- context [inf_loop14 ?F ?C ?Q] =>
    destruct (inf_loop14 F C Q) as [s|] eqn:ELOOP
  end;
  cbv beta iota;
  [ intro Hrun | discriminate ].
  (* the header step, three arms *)
  destruct (zr_zl_entry14 zr_zz0 b0 b1 rest zzero 0 cap Hb0 Hb1)
    as [ (q' & EN & HmB)
       | [ (q' & EN & HmD & HdD)
         | (z' & dm & EN) ] ];
  change zr_ic with C0 in EN;
  pose proof (inf_iter14_one _ _ _ EN) as HE1.
  - (* BAD: one more step to the DATA_ERROR leave *)
    pose proof (zr_bad_absorb14 C0 q' HmB) as HBA.
    pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HBA) as HC.
    pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
    { rewrite (zl_head_ret14 C0
                 (zrq zr_zi0 zr_zz0 ([b0; b1] ++ rest) 0 zzero 0 cap) q'
                 ltac:(reflexivity)
                 ltac:(cbn [zrq q_st zr_zi0 s_hdr h_wrap]; lia) EN).
      reflexivity. }
    destruct (zr_dictid_absorb14 C0 q' HmD HdD)
      as [ (q2 & HL1 & Hq2) | (q2 & HL1) ].
    + (* out of input: leave with ret Z_OK *)
      pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (zr_bad_absorb14 C0 q' HB) as HBA.
      pose proof (zr_iterloop_compose14 k C0 qe q' 1 _ HI HBA) as HC1.
      pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HL) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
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
Theorem zr_zlib_core_final14 :
  ZrHuffFixedLeg14 -> ZrHuffDynLeg14 ->
  forall cap b0 b1 body ad y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
    zr_inflate14 Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
    dec_stream (bytes_bits body) = Some y.
Proof.
  intros HFix HDyn.
  apply zr_zlib_core_asm14.
  - intros c q Hc He Hm.
    exact (zr_body_walk_fuel14 (S (length (br_stream (q_br q)))) c q
             HFix HDyn Hc ltac:(lia) He Hm).
  - exact zr_zl_tail14.
  - exact dec_stream_split.
Qed.

