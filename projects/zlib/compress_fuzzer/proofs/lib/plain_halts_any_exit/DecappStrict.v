(** * DecappStrict — GAP7 (viii) ROUND 3: append-stability of the STRICT
    decoder under the (c) builder-accept guard.

    STATUS: PROVISIONAL — built against the round-3 consumer-passed but
    NOT YET FROZEN strict spelling, pinned to an earlier development run's Gap7Strict.v
    md5 (verbatim copy in this bed,
    compiled under the tree namespace).  PIN LINEAGE (both drifts
    byte-proven during the round-3 consumer pass): commissioned
    -> (pure insertion, the Requirement-6 _STMT
    appendix) -> (one hunk, the bridge premise re-spelled at
    the residue INSTANCE per q6's recommendation).  The strict CHAIN
    (lines 1-348) is byte-identical across all three pins, so the
    round-2 twin's ladder replays with only the guard-shape delta
    below.  If the freeze amends Gap7Strict.v again, re-pin and replay.

    OWNER: q7-decode fork (decapp-strict2 bed), zlib z-repro campaign.
    The round-2 twin (decapp-strict/DecappStrict.v, , vs the
    superseded ) is kept as evidence.

    THE TWIN of [Decapp.dec_stream_from_app] (Decapp.v:487-490), mirrored
    token-for-token with strict names:

      dec_stream_from_strict_app : forall bits T acc X rem,
        (length T mod 8 = 0)%nat ->
        dec_stream_from_strict bits acc = Some (X, rem) ->
        dec_stream_from_strict (bits ++ T) acc = Some (X, rem ++ T).

    THE MOD-8 PREMISE CARRIES OVER UNCHANGED: the lax counterexample
    (Decapp.v:505-508) is a stored-block stream, the stored arm is
    guard-free, so the same bits falsify the unpremised STRICT statement
    — machine-checked at the bottom of this file.  Both wrapper call
    sites instantiate T as [bytes_bits] of a byte trailer, discharged by
    [Decapp.bytes_bits_mod8]; the composition is
    [dec_stream_from_strict_app_bytes] below.

    PROOF ECONOMY (round-3 delta vs the round-2 twin): the (c) ruling
    made this bed CHEAPER, as predicted — the guard destructs simplify
    because [build_accepts_b] evaluates on the decoded header LISTS
    ([cl], [firstn]/[skipn] of [ls]), so each guard boolean is literally
    the same closed term in hypothesis and goal and one destruct reduces
    both together; no guard-specific lemma is ever needed.  Every rung
    is still the lax rung's proof replayed verbatim on the strict names,
    EXCEPT [decode_dynamic_tables_strict_app] = the lax
    [Decapp.decode_dynamic_tables_app] (Decapp.v:388-412) + TWO extra
    guard destructs (same count as round 2; only the conjunct spellings
    changed: builder-accept booleans instead of the retired enumeration
    guards).  The [decode_symbols_app] validity side condition comes
    free via [decode_dynamic_tables_strict_weaken] + the lax
    [decode_dynamic_tables_valid].

    Rungs: decode_dynamic_tables_strict_app -> dec_blk_strict_app ->
    dec_stream_strict_fuel_app + dec_stream_strict_fuel_mono (the fuel
    bridge: the two sides of the target run at fuels [S (length bits)]
    vs [S (length (bits ++ T))]) -> dec_stream_from_strict_app.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Inftrees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Decapp Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_DecappStrict () := KReplay.lz_vm "##B[I47Corelib4Init9Datatypes4list00!sF=bool!sF>3na!se55Logic2eq!s_>6option!tI?prod00C89OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit:Gap7StrictLdecode_dynamic_tables_s!sC$K!tyC1K!tyA1C:!tyb4Spec8PngModel4Bits9read_bitsK!wJ@2!sEA1!w,,7Numbers7BinNums1Z00K!x/;!uJs;DeflateSpec?!uQ$cl_lengthsC!tS13Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC!w\<andb!wZsHuff?valid!u,'_b!zao?build_accepts_!u6s8Inftrees8CT_CODESK!y/?2!sD=8positive!{~/!sK=3!y_~<!y_$!y\45Lists7ListDef6firstn!sE;5skipn!z&+5!z%$8PeanoNa!zJ%leb!z&<6!tL%!wt{7CT_LENS!w0G2!yI~_DISTS!#6$C2!vF<3appC!#3s68eq_ind_r!#6c<bool01!sd87f_equal!sc=list01C5!v^+!vV&6PosDef3Pos!#3V%!sjB2!tO86!u5%!#;O75False!#;l94True!#7#9!sB%!uh99!s{$_ind!#4+c6Decapp@!|T/_app!#69vD!#691_true!xaB2!uXkC!#9g1!u[wBits=!#=J'_app".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(* --------------------------------------------------------------------------
   1.  Dynamic header — the lax proof + the two guard destructs.
   -------------------------------------------------------------------------- *)

Lemma decode_dynamic_tables_strict_app : forall bits T lit dst rem,
  decode_dynamic_tables_strict bits = Some (lit, dst, rem) ->
  decode_dynamic_tables_strict (bits ++ T) = Some (lit, dst, rem ++ T).
Proof.
  ltac2:(KReplay.run1z (kr_t_DecappStrict ()) [] "#&HJp%1p%2p%3p%4p'2g0000S10g000PS11O1Q10Q!s-&g0010S12!s;&2!sC,g001OS13g001iS14g002KS15Q15!sQ02O1O2S16!s^'O2S17O1S18g002kS19f4!st$4TS1:Q17g0056S1;Q!sZ,Q1;!sz3f2f1O4f0O4O2O3g005VS1<g0074S1=Q!s%-g007SS1>O1!s$%S1?O1S1@f5O2S1AQ14Q15g0082S1B!tt/CO1S1Dg008PS1EQ1Df0O2S1FQ13Q1DQ1<Q1@f6O2f0O3!sl$C!s@08!s@'3Q18!sF'8f1!v?$!t7+Q18f0!sD+!sa&0O2!sLD?!t\%G!sO;5!ww3O2S1HQ!w=$8jS1Ig00:US1Jg00:lS1Kf!se$?!u+$2S1L!si6!t+&1!sl%;LS1Mg00;jS1Nf1!w7'@!w'%OO2g00=NS1Pg00>jS1Qf1g00@KS1Rg00@iS1SQ1Sg00ANS1T!wc'UO3O2S1V!u;$!t~&B3S1Wf1Q1J!s%$Kf:O1Q!xT1!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%+O!#4n&!#4v+X!s93!sG3Y!sGA!s$~!s$~!s$~!s$~!s$_S1ZO2!#5P%7!#5P%>!#7w$[!#9[&!#7R>Q1M!s%1Ng00C[S1\Q1!s~'=O1Q1ZO2S1]f1O3S1^Q1XO2!sR%D:S1_!sR$!sC&`!sC$O2g00DXS1ag00E8S1b!sJ$^O2!{BR!s%MZ!vLE!s$;S1cO2O2Q1aQ!tw&`O2Q1Y!s;%Pg00EXS1dQ1^Q1R!#:7$G8S1eQ1eQ!#:=&O1S1fO3!sW'G]S1gQ1`!sW$eQ1S!sO+S1h!sM%:Q17Q!#@[B!tB$`!#@]&g00I>S1iQ!#A^$jn010!s#$20100i201pi212lsi222r5n2001120000121!s%$2Q1ji231xn10112300021!sJ%Q!sv542cli252r4!sq34125Q1j!sl5i265hcleni272r3!s^36127!s^:85hdisti292r2!s^38129!s^8S1ki2:4hliti2;2r1!s`3:12;S1l!sc8!wKJf7f6O4f5O4O2S1m!#C@3!#Bz$g00I`S1nQ11f:f9!xS%!tFa8f7O4Q!sy%6!sy$4O2O3S1oi2<1HpB112<i2=2E1!s2$=f1!t`$!#C~0!#EP,:O2S1p!tM$C!#CS$q!uD,!#D\21Q1k!vl7!u4K9f8O4f7!u&%!vQ8!uQ&<f;!vLg:f9!vL+8!sy$!tH$!vD%!v>&0!v8;=!}I&C!t$$!sJ+f1!}0%S1r!u::f1!#HaB!#HW;H!sE$!#GuAQ!#Fo,Q!#Fj0;O!#7@$Q!#8;ZQ!#86->!st&S1s!#7q$t!#86&Q!#81%!s>&u!#81%!#6-,tO2Q!#6C3u!#6C-Q1dQ1tQ!#5z'Q1gQ1uQ!#5cQtQ1u!#5c&!#4^3!#5E9!#5@E!#54K!#4}K!#4nK!{CK<f;O4f:!#R3'J=S1v!z}$!zs63!{l&2f>O3S1w!vM%D!#Q#20!}$c>f=!}$+<f?!}$'i2>1opB012>!|2&2!tN&!#S$03!#S$6A!#RyU!|p|@!|ppC!|p+x!|X%y!|p3!s>&z!|p5y!|p7z!|p4y!|p2z!|pSyQ1z!|p~!|p~!|pcAf@O4f?!#8<${!#:P@7fC!vt%!zT~!zT=A!zTpD!zT+|!z<%}!zT3!s>&~!zT5}!zT7~!zT4}!zT2~!zTS}Q1~!zT~!zTmS2!zWuBfA!#6d'@!z7$!#D4$21!#D/&?2E2!s2$?!#D/B7O2S22Q!#C}@!u:;!t}ICfBO4fA!#C}D9fE!|S~!|S>x!|GiF!|G'23!|/$24!|G2!s>'5!|G424!|G625!|G324!|G125!|GR24Q25!|GPS26!#7x~!#7x~!#7x3DfC!|G+B!z'$!#J/2?f!#J/6pQ!#Id:?!#Id>!#7}bB!yf&!s5&8O!#Zn,!zmfE!zm+7!zU%8!zm3!s>&9!zm58!zm79!zm48!zm29!zmS8Q29!#86~!#86k!zAKFfEO4fD!#5c&!#I$EHO3S2:!#I$<!#?X~!#?X;G!yR+;!#6:hJ!sw+<!z3%=!zK3!s>&>!zK5=!zK7>!zK4=!zK2>!zKS=Q2>!#6:Q?!#6:~!#6:~!#6:3HfG!#6:'FfI!#6:+!#O<'?!#O<7?!#O<8!s@$5!#{>Q!zt]2;!y~&=O!#6C4!wl~!wlB!wCKKfJO4fIO4O2S2@!#:%9!#KQ'M!#A|>!~XcHO!#:3/>O!#:3pK!t,&S2A!~N%B!~f3!s>&C!~f5B!~f7C!~f4B!~f2C!~fSBQ2C!#:3~!#:3BS2D!yxtLfK!~=+J!yX$!#Jr%E!#Jr&@2E!#A`$@!#Jr@?f7O!#JoC!u7:!tzIMfLO4fK!#Jo<!{q'9fO!{qy2<!zm&@!{erM!{e+F!{M%G!{e3!s>&H!{e5G!{e7H!{e4G!{e2H!{eSGQ2H!{e~!{e/S2I!#6_~!#6_+NfM!{e+L!yL$!#J82@f!#mA9?f:O2!#J?2!yD%I!xD&!t8$?O2!#JK'!#6wVIO!#6w/?!z8rL!z8+J!yx%K!z83!s>&L!z85K!z87L!z84K!z82L!z8SKQ2L!#6w~!#6wB!ydKPfOO4fN!#I[MRO3S2M!#I[R!#=bbN!yi1D!yirQ!yi+N!yQ%O!yi3!s>&P!yi5O!yi7P!yi4O!yi2P!yiSOQ2P!#4{~!#4{/Q!#4{~!#4{+RfQ!#4{'PfS!#Hy2!#4D&3O!#4D$S2R!#I0$4Q1HO1S2SQ1EQ2Sf0O2S2TQ13Q2S!s],4!s]&!#IN/H!sL36!sL'!#IZ4H!#>B%Q!u[`UfTO4fS!#G9$U!#6{=8!u]+V!#GH'W!#>U'!|EWOO!|E0EO!|EqR!t,&S2W!|,%X!|E3!s>&Y!|E5X!|E7Y!|E4X!|E2Y!|ESXQ2Y!|EvS2Z!#73sVfU!{t+T!xh$!#FX%[!#FX&A2E4!s2$Af1!x_$!x'6!{D'2V!#F]$:Q1H!|/%\!#Fg/!xc51Q!uK;!u6IWfVO4fU!#Fl3!{L1:O!{L%!#Fx'Y!{IZ2N!sx&GO!{=0S2]!{@dTO!{@'^!{$%_!{@3!s>&`!{@5_!{@7`!{@4_!{@2`!{@S_Q2`!#['Qa!#?M~!#?M=XfW!{@+V!x_$!#F32Af0!wt5!#7O0;!yO&!#FD$:!x|$;!s[3!$4d'2b!zB,!x_+Nf2Q1O!w:&Qf2Q!$S`$!yr02!#6=+PO!#6=/F!y~1f1!y{bS!y{+c!yc%d!y{3!s>&e!y{5d!y{7e!y{4d!y{2e!y{SdQ2e!#6=u!yOKZfYO4fX!#Ev+2S!xi=!#E{+\O3S2f!u&$2S!#=g20!#<=[U!x~1K!x~1S2g!#3~cX!y%+h!xi%i!y%3!s>&j!y%5i!y%7j!y%4i!y%2j!y%SiQ2j!#3~Qk!#3~~!#3~=\f[!#3~'Zf]!#E62Nf3!~m$S2l!wd$EQ11!$bF$3!s6$Nf4!sF$!xE%1!s=,6!s=-!#3i/f1!#3a%7Q1UO3S2mO!#3d07Q2gf6O3Q!v2K!uaK_f^O4S2nf]!#5U$o!tj5!#5M&8!#5M68!{M,V!{M1L!{M3p!#Et'aO3!{WbY!{W+q!{?%r!{W3!s>&s!{W5r!{W7s!{W4r!{W2s!{WSrQ2s!{WRt!xKq`f_O4S2u!w?&^!w?$!xU$v!#<4&i2B3Ev7!s3$Bf!zj-5!{I&wg00J[S2x!#;^42x!y0&6!zt&y!y326Q1JQ2^!wz&J!y#1f5!xrbW!xr+z!xZ%{!xr3!s>&|!xr5{!xr7|!xr4{!xr2|!xrS{Q2|!#;NdS2}!xr\^f]O4f\!xe%~O3Q2m!v|$1!x</!#Ye/Wf9!w~$z!w-&M!w~28O3S30!x%`Z!x%'31!wi$32!x%2!s>'3!x%432!x%633!x%332!x%133!x%R3!s|$!#@Q~!#@Q@af`O4f_!w~$34!}31f1!wu0:!wu$h!vz&N!wu1S35!#MI'c!#6vc[!x#+6!wg%7!x#3!s>&8!x#57!x#78!x#47!x#28!x#S7Q38!x#~!x#Cbfa!#>{'`!w9$!x1$9!#6p&f0!#RB3Wf8Q2pf7O3Q!#8Q;!tK62uf^!t'%:O3Q30Q2SQ!#]e+Wf:Q35f9O3!#][4Wf<Q1JQ3!#E{$!#Kx%!~A-;!s['!#]j2!yR_^!yR+;!y:%<!yR3!s>&=!yR5<!yR7=!yR4<!yR2=!yRS<Q3=!yRg!yAIefdO4fc!x2%>!#XK5Wf>!#B>+\O!#B>/R!wz1S3!#xc&=fg!~Fd_!wr+@!wZ%A!wr3!s>&B!wr5A!wr7B!wr4A!wr2B!wrSAQ3B!wr<S3C!wutffe!~8+d!w'$!#_O$3D!#B&&C2E5!s2$C!#_OBWf>Q3?f=O3Q!#_GE!uC;!u-IgffO4feO!#_G8Wf@!~j$!$2_&T!yn1!uf&?fi!ykda!yk+E!yS%F!yk3!s>&G!yk5F!yk7G!yk4F!yk2G!ykSFQ3G!~_~!~_2hfg!yh+f!w$$!#]w2C!#]w<WfA!x#$@!v}&U!x#1f@O3Q!#]e7!wh=`!wh+Hf!{@$I!wh3!s>&J!wh5I!wh7J!wh4I!wh2J!whSIQ3JO4f1!wh8!w?KjfiO4fhO!#[gQlO3S3KO!#[gY!wA@e!wA+L!{k%M!wA3!s>&N!wA5M!wA7N!wA4M!wA2N!wASMQ3N!|'~!|'2lfkO4S3O!wD&jfm!#Z#2!vo:3Ef3O3S3P!#3e4!s>$Q!v`5P!v`7Q!v`4P!v`2Q!v`&S3R!#Mk8!vwI!xv/c!xv+S!#S$$!u1%!s3$O4f4!#>k$T!{`\mflO4fk!sm%U!#Jv4!u$Ud!u$+Vf6!u$,!s3$O4S3W!x/&5fo!x/%!u2\nfmO4S3X!sw&l!sw'S3Y!#H+4!u?Ub!u?+Zf4!u?,!s3$O4f!u2&!s~63Ofj!tV%[!vo+3T!s/%!vrLfofnO4S3\fm!sr%]!wc,!uBUf!uB+^f8!uB,!s3$S3_O4S3`!#_v'qO!uR=!tw6pfoO4S3a!sf&n!sf'!wJ$000!wJ+3TQ!yy/!vX7W!%+S$!sC9Xfl!v%%bO3g00K;S3c!sp$!#6['Q14!s^$!s7%!#7%%!u3-!s>'f0i2D1l!#4R/!s%%Df7!#4Q$>000210!sD$i2E1epB012E!wCQ3Lf7!w4,!s3$O4S3df6!u\$3]f0O6!v-$!th&6fmO3Q!uM,2!uM32!uM:!s>,!tW3!sC&1f0!ue3D1!$E-1!s=&!yM$!se1!|\$Di2F1n!s1$FS3e!sM02!t7/!s2%!s8,g00KXS3f!s5%5f2f0O2S3gi2G1a!w5%D!~[$02012G12Dn0112F!s:%1012F!wD$D!s+$Fi2H5skipnp?1!u-$H!t<$2Q12i2I1m!tp$I!tv%!s@+Q12!ti%=f3f0f1O2O1!t430!t-$I!t4'J3add!t2'JS3hQ1BQ12fgQ1>g00L8S3if0O1Q1>i2K1z!su$K0003!su&!s'$!}-$f9O2!yn41!yi>3`!%1o$!sC9afnO4O2f1!yT,2O1Q3_fo!yU|1!yUL!y1=Q!xr&!y73!s>'g00L\!wp$Q3gO3!y1WL6first!y2+LQ!w~+hQ1>Q!wy+!wt?:!wtR!#6|AgO!#6|&jf9O3S3k!~q'!s6$O4f8!#6oNqfpO4fo!xp$2!xp2kf!$PW&!tV6h!tV&f:O3frO3!#7@%!sP6i!sP';O3fsO3g00M<S3l!sS8j!uU+mf<O!sw-!s1-_!sU,k!t&'=O3ftO3S3n!#5Y-=!s:%o!#;3\m!t^+pf?!#6}+!s3$!#Mv'>fx!#;,P2fv!sc+u!sc'!#;&&!s+'!#6=$!un3!v6%fs!w8$3nQ!vf/!v7-l!v7'>!vc51O1f>fuO3S3q!v8]n!v8+rf@O3S3s!tp'!s6$O4S3t!#U8'y!v>PQ3sf1!v?+v!sd'!v?,!~y%of0Q3qQ1v!uL+!s0+!uM]o!uM+ufA!x_,!s3$S3vO4S3w!tg&0fz!uM>!sM+w!sM'!#J|%D!wz/3s!wd0!#@Y9wf@!#@<$x!yxK0fxO4fwO!#Z7/!v+Up!v++yfBO3S3z!v/'!s6$O4S3{!u]&xf{!#GY&|Q3|!#xT+M3lit!up$M!uZ?t!%1e$!y9NwO4fv!uX&!vq/v!vqG{!%%L$!t=Lzf0O4fx!vocq!vo+}fC!yu,!s3$O4S3~!vl&yf|!vl&40Q40!vl,N3ds!vl%N!tT&!y':3w!xm,!|0,x!tw,!#[1&SQ1JQ3}!#9V-!#[1,RO3!t,$!#We7C!#T_$!v/_r!v/'41fD!v/+!s3%O4S42!#Z,&!t%642fz!tNcs!tN+3fE!tN,!s3$!#41'{f~!wT'4Q44!#_,0!wS$2!vn,R!vn$yQ!#MD,!vn-Q!vn?B!ywF3~fy!tY%5Q45O3Q1E!sQ;4!#e9&zf}!#41%2!t|$<!s+$CfAf3f@f0O8!s<%fxf4f0O7!s4+5f;O7f?f0O6i2O2H4pB212Oi2P2H!#4{$Pfuf0O6!s>$Pi2Q2H!t0%Qft!s>+Qi2R2H!#A&$Rf0O1!s<$!s08i2S2H!#8/$S!s<%012Sn2012!#Aw$01010!#E_$3!#XW$3b!vMAd!uz&6fp!#7T>\!sM&m!sM'!#9d/>Q3U!#FU$!w3$3bO2!u%&S!vK%!tP'jQ3[!#4=%!s4$1!#GX%p-0f0g00MXS46g00N5!#DC/!s#$!sp$ES47g00NQS48Q3Uf0O6Q!sX%mS49!t5-YO3f0O2!tS/i2T1bn0112T01020101f1!tv&!#V2%!#ag%3R!#5OKPQ3QO4Q!#bz%!#YVZkfj!|\+ifl!w%'eQ1WfC!|?$E!|?&W!|?1S4:!s]&B!s]$3g00OLfCQ4:fBflf3f2g00PefCQ1Of=O3f1O8O6!{M/!}W%!s+$!$Gt$!%]$+1!#b/$D!#Ik&0!#IG$!~%';Q1JQ2q!th&O!~%2:O3Q1i!$ZW$4;!zD,j!v3KdfcO4fb!#:a,!sd$47Q48Q3>!xj&Q49Q3D!xZ3!uQ%!y['1!#d1&1f0f2!sP&C!s+$>!z_4:!t;64!t;-!sP,9!yz5!yuH!$7$$!$>i7!}D+`O3!$>s<S4<!z%I2n!sw&]!sw$4O2S4=O3e!vC-B!ti$1Q2wg00RNS4!#{U,!t|'4>Q2yO2Q!$4|62~!vN52o!vN72v!vN/!t27mO2Q!uQ7!u&4!w,2!xC,B!w5:lQ1PQ1Qf3!$AA63Q2]Q2fO3Q!$S7J!{%K[fZ!~6+Yf\!~6-!$RC&=O!$a:%4!$#+&<!sN$2g00RnQ4?f<f\f3f2f1O6!}o0A!s+$5!s+$4!}oO!tI'5!tI&f4O2Q!}XXTfSO4fR!}X92U!xs-2[!}X8A!}X@A!}X%!te'!wx+IQ2RQ2MO2Q!$w'9!u6KQfP!we+OfR!we-!$}A,<!s?$2g00TJS4@Q1?f<!wW$R!wY4@!s+$!#>_$6!wY9K!wY4!$wS'4O2Q1iQ1CO1S4A!wUVJfIO4fH!wU:@!wU/E!wU8@!wU@@!wU4!%$e,2:O!%1Ovx!zj&9O!$i@4!%I5~!%I5@!wWKGfF!yv+EfH!yv1!%m%+HO3O2Q4@Q1@!yq&H!yq4?!s+$9!s+$8!yqR@!~@%!yiW@f?O4f>!yi91{!yi/1!yi8?!yi@?!yi=@Q1wO!%\e~!%\e><O!#Le$!%D0h?!st&S4Bf1O3S4C!#{f1!s>'D!#{f34CO!#{f44DO!#{f14C!#{f04D!$#HQ4CQ4D!%$O~!%$OB!}2L!sO3!%D,c=f<!}[+;f>!}[9?!s?$!}['?!}[$>!}[4=!s+$;!s+$:!}[N2!}TZ6f5!$$$&!}T6m!#Bc-o!}T8=!}T@=!}T19!v&&5f4O3O!#|LK3f2!v~+1!#}h$!v~$!tU%i2U3rem!s3$U!s+$N!s+$Mi2V1T!s1$Vi2W4bits!s4$Wo").
Qed.

(* --------------------------------------------------------------------------
   2.  One block — lax replay; validity for [decode_symbols_app] via
       weaken + the lax [decode_dynamic_tables_valid].
   -------------------------------------------------------------------------- *)

Lemma dec_blk_strict_app : forall bits T acc fin acc2 rem,
  (length T mod 8 = 0)%nat ->
  dec_blk_strict bits acc = Some (fin, acc2, rem) ->
  dec_blk_strict (bits ++ T) acc = Some (fin, acc2, rem ++ T).
Proof.
  intros bits T acc fin acc2 rem H8 H. unfold dec_blk_strict in H |- *.
  destruct (read_bits 1%nat bits) as [[bfinal r1]|] eqn:E1; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E1). cbv beta iota.
  destruct (read_bits 2%nat r1) as [[btype r2]|] eqn:E2; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E2). cbv beta iota.
  destruct (Z.eqb btype 0).
  { destruct (decode_stored r2) as [[payload r3]|] eqn:E3; [|discriminate].
    rewrite (decode_stored_app _ T _ _ H8 E3). cbv beta iota.
    inversion H; subst. reflexivity. }
  destruct (Z.eqb btype 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2)
      as [[syms r3]|] eqn:E3; [|discriminate].
    rewrite (decode_symbols_app _ _ _ T _ _ fixed_lit_valid fixed_dist_valid E3).
    cbv beta iota.
    destruct (resolve_lz syms acc) as [out|]; [|discriminate].
    inversion H; subst. reflexivity. }
  destruct (Z.eqb btype 2); [|discriminate].
  destruct (decode_dynamic_tables_strict r2) as [[[lit dst] r3]|] eqn:E3;
    [|discriminate].
  rewrite (decode_dynamic_tables_strict_app _ T _ _ _ E3). cbv beta iota.
  destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4; [|discriminate].
  destruct (decode_dynamic_tables_valid _ _ _ _
              (decode_dynamic_tables_strict_weaken _ _ _ _ E3)) as [HVl HVd].
  rewrite (decode_symbols_app _ _ _ T _ _ HVl HVd E4). cbv beta iota.
  destruct (resolve_lz syms acc) as [out|]; [|discriminate].
  inversion H; subst. reflexivity.
Qed.

(* --------------------------------------------------------------------------
   3.  The stream — lax replays (same-fuel app + the fuel bridge).
   -------------------------------------------------------------------------- *)

Lemma dec_stream_strict_fuel_app : forall T,
  (length T mod 8 = 0)%nat ->
  forall f bits acc X rem,
  dec_stream_strict_fuel f bits acc = Some (X, rem) ->
  dec_stream_strict_fuel f (bits ++ T) acc = Some (X, rem ++ T).
Proof.
  intros T H8. induction f as [|f IH]; intros bits acc X rem H;
    [discriminate|].
  cbn [dec_stream_strict_fuel] in H |- *.
  destruct (dec_blk_strict bits acc) as [[[fin acc1] r]|] eqn:E; [|discriminate].
  rewrite (dec_blk_strict_app _ T _ _ _ _ H8 E). cbv beta iota.
  destruct fin.
  { inversion H; subst. reflexivity. }
  apply IH. exact H.
Qed.

Lemma dec_stream_strict_fuel_mono : forall f f' bits acc X rem,
  (f <= f')%nat ->
  dec_stream_strict_fuel f bits acc = Some (X, rem) ->
  dec_stream_strict_fuel f' bits acc = Some (X, rem).
Proof.
  induction f as [|f IH]; intros f' bits acc X rem Hle H; [discriminate|].
  destruct f' as [|f']; [lia|].
  cbn [dec_stream_strict_fuel] in H |- *.
  destruct (dec_blk_strict bits acc) as [[[fin acc1] r]|]; [|discriminate].
  destruct fin; [exact H|].
  apply (IH f' _ _ _ _ ltac:(lia) H).
Qed.

(* --------------------------------------------------------------------------
   4.  THE TARGET — mirror of Decapp.dec_stream_from_app, token-for-token.
   -------------------------------------------------------------------------- *)

Theorem dec_stream_from_strict_app : forall bits T acc X rem,
  (length T mod 8 = 0)%nat ->
  dec_stream_from_strict bits acc = Some (X, rem) ->
  dec_stream_from_strict (bits ++ T) acc = Some (X, rem ++ T).
Proof.
  intros bits T acc X rem H8 H. unfold dec_stream_from_strict in H |- *.
  apply (dec_stream_strict_fuel_mono (S (length bits))).
  { rewrite length_app. lia. }
  apply (dec_stream_strict_fuel_app T H8). exact H.
Qed.

(** The wrapper-facing composition: T = [bytes_bits] of a byte trailer,
    the mod-8 premise discharged by [Decapp.bytes_bits_mod8] (stream-side,
    unchanged from the lax consumption). *)
Corollary dec_stream_from_strict_app_bytes : forall bits bs acc X rem,
  dec_stream_from_strict bits acc = Some (X, rem) ->
  dec_stream_from_strict (bits ++ bytes_bits bs) acc
    = Some (X, rem ++ bytes_bits bs).
Proof.
  intros bits bs acc X rem H.
  exact (dec_stream_from_strict_app bits (bytes_bits bs) acc X rem
           (bytes_bits_mod8 bs) H).
Qed.

(** The mod-8 premise carries over UNCHANGED: the lax counterexample
    (Decapp.v:505-508) is a stored-block stream — guard-free — so it
    falsifies the unpremised STRICT statement identically. *)
Example dec_stream_from_strict_app_needs_mod8 :
  dec_stream_from_strict (bytes_bits [1;0;0;255;255]%Z) (@nil Z) = Some ([], [])
  /\ dec_stream_from_strict (bytes_bits [1;0;0;255;255]%Z ++ [false]) (@nil Z)
     = None.
Proof. split; vm_compute; reflexivity. Qed.

Set Printing Width 2000.
Print Assumptions decode_dynamic_tables_strict_app.
Print Assumptions dec_blk_strict_app.
Print Assumptions dec_stream_strict_fuel_app.
Print Assumptions dec_stream_strict_fuel_mono.
Print Assumptions dec_stream_from_strict_app.
Print Assumptions dec_stream_from_strict_app_bytes.
