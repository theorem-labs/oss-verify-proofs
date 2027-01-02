(** * Bridge.DEmit.BrCompress — pair D31 of PAIRS.md: [compress_block], S5 vs RT.

    Group R's [RiskIface.ov_emit_dyn] / [ov_emit_stat] show that at a flush
    S5's [compress_block], reading its symbols out of the overlaid
    [pending_buf], equals [sbs_run] over the send_bits calls computed from
    the PRISTINE symbols ([OvKit.cb_all]).  This file shows those calls are
    exactly what RT's [compress_block] emits from its separate [ts_symbuf]:
    [cb_all_rt] (RT's bit writer run over the calls = RT's
    [compress_block]), given that the pristine symbol bytes are RT's
    ([sym_rel]) and the code tables agree on the codes in use.  With
    [BrSbs.br_sbs_run] this relates the two emissions ([br_cb_body]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees CompressModel DeflateOverlay SendModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base ZBitsOut Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrSbs BrTally.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.Risk Require OvKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrCompress () := KReplay.lz_vm "##yYI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8ZBitsOut2BW00!tI,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u$?1!s`>tC9!uDb1Z=C!sQ&!uF$6sym_lc!tB<3mul!t}@2!sD=8positive01!sKG3!sKG2!uxt8sym_dist!x;82eq00C!yZc6Bridge5DEmit5BrSbs6rt_sbsC;!t%o:Br!uR'2CM9sym_calls!u7q!t4-;rt_sym_emitC!v^78eq_ind_r!yx=add!sC<4lan!sD=6shiftl!y%f<DeflateState;sym_buf_getK!y';1!vrk8IRelDefl2DS!tH>9Datatypes4list02I4!v4&9micromega:ZM!s1';!vI%!tf$00K!sRM3!sR6=Ring!sU+5Psatz!~W/!to23nat01!tBN2!tBK6!tBA2!tBN1!v~B1I!sFA!vr76VarMap1t!vd8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vnC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xt8!t|34K!t|L!su77EnvRing5PExpr!ybF3Op205K!uOA!y5=6option!t78!tZ21!tZI3!vCF5!t<E3!sIE5!x\<8B!t8&!sH6!|Q-CZ!sT$Checker_sou!y9?bool00K!sFA1!t@A=!t@0!sR6!|%&4find!#3NJ5!sOK7!#=6~!#?`'!y=I1!#<O76!#<O$!tv~M!#DR%!xV=pro!#Fp>3eqbK!scA1!#=Ze6ZIface7arr_ge!#?u2!#8y,app!#>qr=length_code_a!t+s8LITERALS!uJ<4negb!uKtextra_lbits_a!xM=su!tIubase_!vs&!vnt6d!wo$!vNzd!vN&!{8l6wrap32!#Fes!w&$dist_a!#FKtRT9sen!w/&!t+v;!w3-!t-w6!u1~!u1%l!u1{;!#4;,!t-w!#4=+!#YRy<bw_!yS$!v@|!#3e,!{ax!|i+!#64;8eqb_spe!#<E<7reflect!#V~l!tq/5tr_fc!t${dl!#@;73not!#@8p7BrTally2TTA!#<r-bound!#TQv!#>$1:!uCw!u@0agre!}}vDS!#58&!#=n;ltb!#X3wdist!v^'!#Zy@r!yC|?!tS,!yAp!t71<d!x2-!#OLE7!sJF!#OME4!#cQ75False!#3TvDS!#8az4Base3u16!wfq!#LN,@!#9b-_!t8~s:u16_!#CQ$!#RqA2!tRq!#h?$:!#h?$_app!~4x!#D|u!va4?!t3-!#5mz!#I<1!uA{A!t50!uC|!#M^0!uC|!t50!w`~!#QF-!w`~!t5-gree".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module CM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.CompressModel.
Module SM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.SendModel.

(* ------------------------------------------------------------------------- *)
(* 1.  Tables                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma extra_lbits_agree : forall i, 0 <= i -> arr_get DS.extra_lbits_a i = RT.extra_lbits i.
Proof. intros i Hi. unfold DS.extra_lbits_a, RT.extra_lbits. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.
Lemma extra_dbits_agree : forall i, 0 <= i -> arr_get DS.extra_dbits_a i = RT.extra_dbits i.
Proof. intros i Hi. unfold DS.extra_dbits_a, RT.extra_dbits. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.
Lemma base_length_agree : forall i, 0 <= i -> arr_get DS.base_length_a i = RT.base_length i.
Proof. intros i Hi. unfold DS.base_length_a, RT.base_length. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.
Lemma base_dist_agree : forall i, 0 <= i -> arr_get DS.base_dist_a i = RT.base_dist i.
Proof. intros i Hi. unfold DS.base_dist_a, RT.base_dist. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.

(** The static trees as related arrays. *)
Lemma static_ltree_rel :
  arr_rel DS.static_ltree_fc (RT.tr_fc RT.static_ltree) 0 286 /\ arr_rel DS.static_ltree_dl (RT.tr_dl RT.static_ltree) 0 286.
Proof.
  split; intros i Hi; cbn [RT.tr_fc RT.tr_dl RT.static_ltree];
    [unfold DS.static_ltree_fc | unfold DS.static_ltree_dl]; rewrite arr_of_list_zlist by lia; reflexivity.
Qed.

Lemma static_dtree_rel :
  arr_rel DS.static_dtree_fc (RT.tr_fc RT.static_dtree) 0 30 /\ arr_rel DS.static_dtree_dl (RT.tr_dl RT.static_dtree) 0 30.
Proof.
  split; intros i Hi; cbn [RT.tr_fc RT.tr_dl RT.static_dtree];
    [unfold DS.static_dtree_fc | unfold DS.static_dtree_dl]; rewrite arr_of_list_zlist by lia; reflexivity.
Qed.

Lemma bw_send_bits_u16 : forall v l b, ZBitsOut.bw_send_bits (Base.u16 v) l b = ZBitsOut.bw_send_bits v l b.
Proof.
  intros v l b. unfold ZBitsOut.bw_send_bits. cbv zeta.
  assert (E : Base.u16 (Base.u16 v) = Base.u16 v) by (unfold Base.u16; apply Z.mod_mod; lia).
  rewrite E. reflexivity.
Qed.

Lemma u16_wrap32 : forall v, Base.u16 (wrap32 v) = Base.u16 v.
Proof.
  intros v. rewrite <- !BrBits.wrap16_u16. rewrite !wrap16_mod, wrap32_mod.
  change (2 ^ 32) with (2 ^ 16 * 2 ^ 16). rewrite Z.rem_mul_r by lia.
  rewrite Z.mul_comm, Z_mod_plus_full, Z.mod_mod by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  One symbol                                                            *)
(* ------------------------------------------------------------------------- *)

(** RT's emission for the symbol at [sx] (verbatim [cb_step]'s [b']). *)
Definition rt_sym_emit (sym : Base.zarr) (lt dt : RT.Tree) (sx : Z) (b : ZBitsOut.BW) : ZBitsOut.BW :=
  let dist := Z.land (sym sx) 255 + Z.shiftl (Z.land (sym (sx + 1)) 255) 8 in
  let lc   := sym (sx + 2) in
  if Z.eqb dist 0 then RT.send_code lc lt b
  else
    let code := RT.length_code lc in
    let b1   := RT.send_code (code + RT.LITERALS + 1) lt b in
    let ex   := RT.extra_lbits code in
    let b2   := if Z.eqb ex 0 then b1 else ZBitsOut.bw_send_bits (lc - RT.base_length code) ex b1 in
    let d1   := dist - 1 in
    let dc   := RT.d_code d1 in
    let b3   := RT.send_code dc dt b2 in
    let ex2  := RT.extra_dbits dc in
    if Z.eqb ex2 0 then b3 else ZBitsOut.bw_send_bits (d1 - RT.base_dist dc) ex2 b3.

Lemma cb_step_eq : forall sym symnext lt dt st,
  RT.cb_step sym symnext lt dt st
  = let st' := {| RT.c_sx := RT.c_sx st + 3; RT.c_bw := rt_sym_emit sym lt dt (RT.c_sx st) (RT.c_bw st) |} in
    if RT.c_sx st + 3 <? symnext then RT.CbCont st' else RT.CbDone st'.
Proof. reflexivity. Qed.

Section Sym.
Variables (s0 : DS.deflate_state) (lfc ldl dfc ddl : arr) (lt dt : RT.Tree) (sym : Base.zarr) (N : Z).
Hypothesis Hsym : forall i, 0 <= i < 3 * N -> DS.sym_buf_get s0 i = sym i.
Hypothesis Hok : forall j, 0 <= j < N -> DO.sym_okb s0 j.
Hypothesis Hlfc : arr_rel lfc (RT.tr_fc lt) 0 286.
Hypothesis Hldl : arr_rel ldl (RT.tr_dl lt) 0 286.
Hypothesis Hdfc : arr_rel dfc (RT.tr_fc dt) 0 30.
Hypothesis Hddl : arr_rel ddl (RT.tr_dl dt) 0 30.

Lemma sym_calls_rt : forall k b, 0 <= k < N ->
  rt_sbs b (CM.sym_calls s0 lfc ldl dfc ddl (3 * k)) = rt_sym_emit sym lt dt (3 * k) b.
Proof.
  ltac2:(KReplay.run1z (kr_t_BrCompress ()) [] "#%mHp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000NS11g001kS12g002FS13g002bS14f1O2S15g003@S16f1p,1NO2O2p,3Hokf2f0O2Q1!s%%3Q14g003\S17p,2s0g0054S18g005QS19g005oS1:g006TS1;O1O1S1<f2O2S1=O2S1>O2Q16Q1>Q!sT$79S1?Q!s%9!sd$O1S1@!s/%!s3%AO1S1BO2O!ta07^S1C!ta$Q!t6%DO!sC%DQ19!t-:A!s},!t''EO2!t$+!t'&Q!ua&Q18Q1<f3O2S1FO2S1G!u@&GQ!t]2Q!tX+!sN$H!tX&HQ!t,%g0098S1IQ!w[$9RS1Jf3g00:mS1K!s_$p,3lfcp,3ldlp,3d!s2$ddl!tQ&4O2S1LO6!sq$<SS1Mp,3symp,2ltp,2dtQ1Lf3O5O3f0!u>;5O!wZ$N!u;&N!u;=!sU$6!sU%O!uB&O!uB,>8S1PQ10!tR%!sU&7O2S1QO1S1RQ10Q1IQ!zH$>VS1Sg00?3S1Tf0!wa$:!s%7!yO&UO1S1V!wg/WO2S1Xg00?QS1YQ1Tg00@1S1Z!t{&S!tO&8O2S1[!t/$;O!{I$\O2Q1WO2!s:$@O1S1]!ug%SQ1T!u3'[O1!sK$S1^Q!t,$!s?'\!s?&Q!s\%S1_O3i201zpB0120Q!uy0SQ1Q!tI/`O1S1a!v#+!sG$!t-%X!sv&Q1_O3!sq%g00AMS1b!sO'TQ1R!tI&Y!s4$a!tW1c!wL$AgS1d!uz&`O2p,4H!tY$`!xn6QO2S1eO2S1f!xj$e!xj$S1g!sR-\!y-&\!vn%!~s%S1hO2O2f1!yh89O2S1iO2S1jO2S1k!sf$!sH0:O2S1lO2S1m!tA&n!tA+f;O2S1oQ16f;!t<'p!t_-!xG'<O2S1q!v|/r!ty&rQ!tm&9!sx&!~f$sQ16f>!sx't!vt$0g00CGS1ug00CgS1vg00DSS1wg00E?S1x!sI%EhS1yO2S1zg00FGS1{g00G3S1|!sl$zQ!sO'G\S1}Q1}Q1y!zd%~O2S20O3g00H;S21!wp$22Q1uQ1vQ1w!sc${Q!so1!sg$~O1O2O3Q!sZ%g00HgS23Q1vO1O3S24!sz$IGS25!s:$g00IgS26!tV%JES27Q10f!t=$8f1g00JcS29Q10O1O4S2:g00KAS2;!s8$g00K_S2<g00LCS2=!s;'LnS2>g00MMS2?Q2?g00MmS2@g00NMS2AQ!sQ&Q2>Q!sG$Q!sB$O1S2B!tX%O\S2C!uJ$;O2S2Dg00P?S2EQ!s<&!#8+%2S2FO4g00PfS2GO7S2Hg00QFS2IQ2?O1Q2<!t:7Q!tQ9Q!tL'QhS2J!t6$4O2S2Kg00RKS2LQ2DO4Q!t7%MQ!t2&g00S2S2N!t7TQ2KQ2Lg00SVS2O!tH%T9S2P!sB$!tN%<O2S2QQ2DO3S2R!s<'!zz+2SO3S2T!tc&!t<BTQ2EQ!t+&QQ2FO3S2U!sa&O7O8O8g00T\!si,@O2S2Vg00U>f0f2Q1bg00V0S2Wg00VPS2XO2Q1IQ!s6$W0f!yN$Q2XO3dg00W\!v`%f1O3O4S2Yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!}<%Q16f0f!u~$ZQ15!~K1=!vE/[!~A%2[Q1FO2O2pB1000!s++124!s+$5f0p,1Nf@f1f2O4S2\i267__arith!td$6i272H!tT%7i282H!tn%8f1f0O2n20010!s#$12!s/&i292H0!sL$9i2:1H!s1$:!sW=O2O6Q!#73'Q!#73,Q!uY$fQ!#6h/!uR&1[Q!#6\+kQ!#5p%oQ!#5[/q!sR&q!#5A,sQ!#5+&!#3e%!#3n+!#3h%g00X;S2]!s1&d!zX,^Q20O3Q1z!#3x%Q!#3q'O3Q!#3i%Q2:Q!#36%!}E<HQ!}gC!|}+Q!|x\Q2R!|7IR!|7$!|%1Q2VQ2Y!zy%!zm%!zd%!z\%!zT0!zK3=!w;&=!z;BQ2\!yz%!yt%!ynC!yh%!ycI!#Au%YMS2_!#=[,2`Q1cO3S2aeQ2a!#>$5[O2S2b!|K&bQ1B!~O%1!#?@$i!#GA&!#BL$2cO2S2d!sA$!sD+!}7&e!s3/fO3f!t9+m!v<&!#>#/;O2S2gO2S2h!tC&!#=|&!z5$iQ16f!#?:%!t^-!sa$=O2S2jQ2cO!#By$SQ2j!tK,!s0,O3f:!sz&>O2S2kQ16f?!sz'0!{0'!{+,7Q1!#3s%l!{6,!y^@O!yd'J!s/$cO2O3S2mg00[2S2n!sG'TQ2SO3!zY+!y~?!u`$!uf10O2S2o!uf0o!uf9!z&%f0fAO1!z#u!tf-[!t\$S2p!s4$\!tR/g00[YS2q!uo$d!uE-!#HN$f0O2!#G',l!so&rO1S2s!#F_&!#5e&2d!y,$!#DV$j!y>1Q2!#C\%2!#C\'3!s@'h!z02qO2!sc,sQ16f=!xu'!#Dl3>O2!tb&t!t-&t!t-';!yd&?!s?$f@!ya,!#6X'!#C9'2]!s+$^!#C?,y!#C?%!#6J,4!#6C~!#6C[m!#6CHm!#6CpSQ1=!w@&u!w@&u!#=cHB!#=c$!#6YvQ2ff0O6!t%$:!#6d'\5S2v!#6?+!{6&2p!#HP$weQ2w!#OU$!uL$!#P0'i!#P0'!#PF,2e!#PF12x!|C'1Q1Jf9Q2WQ25g00]X!vX%O2S2yO1S2zg00^8S2{f!#FF&|Q1uQ2yg00^US2}!sV%g00_5S2~!#Q5$lfcQ!u3+lO2S30O3Q!sD+dlQ30!#4Z$3Q!t5$31!~3$`GS32Q2y!t0%Q!t''Q!s~/!#4L%~!tC%`dS33!st$S34g00bBS35!#4_-S36!tI36!tI$31O3Q!t<%2WQ!u^$c[S37Q2{!t++d9S38Q34O3S39!uu$O1!tj2g00eWS3:Q30!s]+f4S3;!s]$O2Q39!t;+1n!xl'20100Q!ub@dfcg00gRS3<Q3:f!#H~-3=O1S3>!uN-ddlQ3>!uN,!uH$Q!uC1hiS3?!sL$S3@!uC<jGS3AQ3:Q3=!s`+kXS3B!t-%2O1Q3@!uH8000O3O3O3!s:01O2Q2WQ11Q2{!zh1l!zh7!#7V$!#89+!zu13C!zB%3Dg00m4S3EQ2sp,2ltf9!ul%!t6$g00nRS3Fg0102S3G!uE$C!v_/HO1S3IO1S3J!sx$Q3EQ3I!#]K$!sl,11MS3Kg012mS3LQ2sO1S3MO1S3N!s\+!zM%3Mg014MS3O!z:/!th+S3Pg015jS3QQ3:Q2sg017OS3RQ3MO1O2Q3NQ3P!vX43S3SQ!sY%3Hg018oS3TQ3I!sY%JQ3S!sY010!wU11S3U!#;4&!#[`/2dO1!~^6zQ3D!}0>f!}z2f0!z-+S3VQ!}oOQ33f!}i$WQ!}d3X!}d3X!t4-Y!}g/!{E/Q38Q3WO3S3Z!{@9!|Q%!sR&;!sR$O2Q3Z!{0;S3[!}UDQ3<Q!y`%\!}A3\!}A>Q3?!sG$S3]!tz;!}7%H!sV'B!sw%!}2$]!#3T:!}2:!xq-!#Af%!#I1&iO2S3^!tA$!#G=&0O2S3_Q13f0!#e0%!sa%f2Q2xf1O6!#AP,xO!s1$2x!sP&!t,&3!#@7$2Q3_Q16f0!#_H$3`!sq+4Q2s!sq2s!#<y%s!#f|'!#3-,2g!#3-92g!#3-:!#d20q!#GZ$1Q10g01:MS3af1!w@$g01:oS3b!#<b$!s;%3Q2{!sE&S3cO2Q2{f2!~L%2WQ!sR+3!sR$S3d!|S,@!xY%f1!|R?!s[$e!|U0!s9$f!{J+g!|XT!sg$h!|X4i!|X3i!#;>7!|U4hO3S3j!|U=4!|U-h!|U%j!|U;!|RI:f5!u//kO1S3l!|a3l!|aClO3S3m!|aAk!|a-l!|a'm!#:mVf1Q3Qg01;RS3n!#87$!yI$og01<lS3p!s:-qf@O3S3r!#;O+3FQ3GQ!u`%sO1S3t!#9G%QQ!st$dtQ3sO2Q!sm$!s3'!sd,KQ3Lf4O1O1S3u!s`1lt!#:1&!sH$Q!#:00S3v!s|'ltQ3vO2!ti%w!#9]$f4Q3R!t&+O2Q3uQ3w!uy20O3S3x!#:6&kQ3TQ3s!sT%tQ3x!#:1@O3f1!|Q&4!|Q&y!#FE%3oQ!#:2'3Qf0!|305O3fAO3!u]-f5O2S3z!uC'f5O2fAO3S3{!#;:0Q3q!s~/Q3zf0!sq%!sO-b!sC$rO2Q3fp,4H!}N$Q!#od,!#s]/AO2S3|!#4E93|!#@M<}O!#Vg%f5Q3}O3S3~eS40Q3~!t:%!#4d,!t7$BO2S41!#4n%S42!se-42O3S43eS44Q43!#7i+6O2S45Q16f6!#6y$4!#6h+f7O2S47Q16f7!ts$?!#uE0@!#y|/48O2O2f8!sb&8O2S49Q16f9!t#&:!t#,GO2S4;Q16fG!#oJ%4<Q!#ap%6f;Q!sr&E!sU&IO2S4=Q16fJ!sU'>!~w$!#X|2l!#QeC!#PL?DQ2E!#id&!u%$?!#Q+'!#RBcM!tJM4!vZ$@!#Q{M!zv$`!#Qr-f!xk$6f2!vj&!#Qe4f0f?f5f6O3!#Q[ti2;6heq_lc!t&$;i2<8heq_dis!#k-$<S4AO2O6Q3e!|N$fcf4Q!s9&!#;h,3gO2Q3rO3ei2=2D!tL%=f0O1g01>FS4BQ3yO1!}p'!#4q$1!#F$,A!#;dIf0!#;V24C!#;V14C!#;VFf0O3S4D!#;U<5!#;U'f0O3O2Q4D!#;Tb6!u,/EO1S4F!#;T14F!#;TA4FO3S4G!#;T?4E!#;T+!sw$2O1Q4G!#;T@!#9~/FQ3GQ!tp%HO1S4I!#:d34H!#:d,!s3$!#:d15!#3r$J!#:d<5!#:d44K!#:d,4K!#8H%4L!#:d%5!#:d%5!#:d%4JQ4L!#:d54M!#:d%4EQ3TQ4H!sT%IQ4M!#:d2!$%M+1>_!zT%!#F=&3!#a@%3h!tp$:Q1?Q1U!#6C&N!#GB,!w4$g01@JS4Of5O3Q!#GQ04NO2S4P!#GQ'0!u;&g01AlS4Qf5!#:1541!#:#941!#:#;4R!#9@'6Q4RO3S4SeQ4S!#9|8C!#c4%O1S4T!s_/TO3S4UeQ4U!#IC,!yh%3f7O3S4V!v9%4V!uR$Q49f!sN49!yj$16!s8,:O3!sU%!#97,1BO2Q2if=!#e2%>!#7w%W!#5w+L!#5w$L!#d`&!s;$@O2S4XfJ!s5&!$3-$fO!#9l&YQ!#9lX!#8m,M!#7rBS4Z!uO$_Q15!#7V-S4[f0fDf6O!sU%6i2>2H!#cF$>i2?2H!sg%?!#7cA!#81i!#8#$!#7s$!#7]$!{G+!|X%!{K%!}F%!{=&3Lf6!#7G%!#7W$Kf0!#7W1D!#7WJ1!#7W3\!#7W2!#S\+S4]!#7Z3|O1S4^!#7H58!#7H+1O3O2f0!#7Gb9!tu/_O1S4`!#7G2`!#7GB`O3S4a!#7G@_!#7G,`!#7G&a!#7G<S4b!#7J9!ts$cO1S4d!#7J4c!#7J-c!#7J0f1O!#Rl%4e!#7E3f!#7@4f!#7@-fO2fDO3S4g!#7@%8Q3Rf1!sP%h!t+'4g!#7B6i!#7B&_Q3TQ4c!#7B$dQ4i!#7B2S4j!#Ii2R!zF<!yO54eO1S4k!yO7f0O2!tt&!yI<!w9+!tT5G!ui%!v<-lO1S4m!tgG!t_5!vO+!z|\!#@Z$n!zg/!s9%o!|e+p!zl8!sL%q!zkK!#A?$O1Q4q!#?3C!vT-2q!#;e$CTQ!vG%rQ!#;f0!#Ky%V!#<H$sO2S4t!#;s&g01DoQ4l!#8x%W!{&$!#9c'WQ10f!#<o+ELS4uQ3:f:!wc/v!}z'Q4u!{F$Bg01FlS4wQ4v!sO$UO1S4xO2O2!zp3S4y!#;1%yQ4sO2O2f0g01GLS4z!}4$Q4z!sz%Q4wQ4_Q!sm&1i2@1bn0112@01!sr%i2A2b!#76$A!u:,4!#z%%4r!t/&eQ4mg01I5!ul$b!wA$Lf7!#7P$I!ug%!s7&3S4{eS4|Q4{!#R3;EO2S4}!#?2:}!#?2<~!t>+9Q4~O3S50eS51Q50!#?58F!#?5+5!#R0+9Q52O3S53eS54Q5!#R0,3O2S55Q16f!#>U$S56!#:7&:f<!tf-2f4!sY&5O2S57!#Rc$!sY%8Q12Q2kQ4W!sb,@!sb0@Q4XQ16fA!#?@$59!tP,OO2S5:Q4Y!sb,D!sb0M!sO&QO2S5;Q16fR!#?H%5<p-!}=%!#?KRg01JXS5=!#RUXnQ2K!#P~&6!#RLC!#RA:g01K<S5>!sE7f3O6!#SO-!$?IE1K`!tn'!$-%+!#RkDi2B4__p!$;%$B!vn&!{H'14O3g01LCS5?!#B<$!w~$5!#S6$!wu'!$-@-!#~$:Bf0Q13f!$R>$S5@fHfCfJ!#~1/>!#Bo~!#Bo>i2C8heq_code!s8$CO2S5A!#C+-4!$4q%4m!~~&Q4cQ!#Bx+F!#;X3F!#BxJ3!#Bx25B!#Bx15BO3S5C!#9<&5D!#SW53Kf3!#?1&5E!#SQ7:Q3Rf3!t1%F!sW&!#97:S5G!#;6D!t[$H!#;6/!s9$I!tx+J!#<]&^!#gX9:f;!up/K!#;'+1!#;'$!#D|<!#S76!#B,+5L!#Bb,f!t'$M!#Bd&f!#{|+5E!#BT43!#BT25N!#BT,5NO2fFO3S5OQ3QQ!vh+Q5O!#BF55P!#BF%5KQ3T!#Bz%5Q!ty'5P!#BL35R!#@v2T!yr<!xx+!wt+!w8+37Q5LO1S5S!w@95Kf0!#kf$F!#A'>!w'+!te21Q1JQ1JfE!{FE2!{F4T!{F3T!#K@+5UO2S5V!{H92!xL+W!{H89Q3Rf2!t3%X!sW&!{H=!#{5&!#Bt1!~&'!t6$Z!#Bn;v!w_&O2S5[!vf%0!t<?\O3S5]O3S5^O2S5_!vb$IQ11f0!v{,@S5`!v~/Q5VQ5YO2S5aQ5]O2S5bQ!sH3aQ4pO2Q5\O2S5c!sE'0!{;22g01L`S5d!wQ1eO2!yp/!{8$HQ5I!s2%f0Q5CfFO3Q5G!$Vo$!vF$!yj85Q!ycDS5f!y`50!|h,!t[A!}\4!uB3gO2S5hf0!u#/!t@:!~u&0O2S5i!tB2f0!tA,5h!tl,g!~V%!t$$S5j!t'=p!t'-k!uG4Mf0Q!sd83a!{I/!#{R'!s;-3Q5WO2Q5EQ!#{r,Q3K!#^o$4O3!t80!u['!{-$l!te+!s5$m!vq86!#5O3n!#5O-nO2fIO3S5o!|>+!#6n$!}>4=Q3Rf6!si%pQ3K!s2$!~?'q!#3k42!#Tu13F!uI'2S5r!}9;3:f>!t{,Q3Tf4!tA%s!zH%4!zH?t!#8Q+r!w^$lQ5mQ!#yr&5o!s:$!u2'Q5oO3S5u!#8,4v!sN$s!u$'5v!#c`4!#w8&Q3Kf5!wo&S5w!x^$!u^/x!xA-!s>+3Q5rO2S5y!v5&5!sU+z!xs1F!#[q$!t&${!xv88O2S5|!xv+!s5$}!xs5:!xs4~!xs/~O2fMO3S60O3S61!xxA!wm'B!wm18!s~$62O1S63Q3F!s7$!y5&64!ws565!#~U,61Q3QQ62!s^&Q6!s\$6!wa3!w<,Ff7!v8'67!#z&%6!#O+&!vC$!u=-Q2XO1Q!tS88O2!t;$ei2D2Y!#E<$Df0O1Q4BQ67O1S69Q2qQ1!$$I%N=S6:Q63O1S6;!t|/!#8H-!#>[$3:fC!vA19!vA%<Q3Ff9O1!x6/9O2S6=!x6+!s5$>!x65;!x636?!x6-6?O2fNO3S6@O3S6AO3S6B!#9{'6C!#4z%6:Q!wm%D!#4v+3Qf0!te'6AO3Q!s_+!#>Y&66Q6C!w0'6!#^L$6D!uy/g01OUS6E!x62O6Q6;g01Q?!tE&FO6!sc$3!v^06E!s82!#u\,!x;/g01RcS6G!x@;HO2Q66O3e!x:,i2E1ri2F1ei2G1nn10212@12E01021112F1112G!#V<$!s+$E!#8,0lQ!#6[$!#5{,!yj%!#5N:!#4895oO3S6I!#3e06I!#E94ei2H2X!zM%H!zM'5wO1Q5xQ5yQ!#3/'!~u25|Q!~]&:fAQ3Rf:!z:%Kf:O1Q60O3O3S6JQ!}31J!}32JO3S6K!tb0!#5I$!|y,J!|y0JQ!|W%J!w=0Q!|I-Q!|<-J!|<4!{y06=Q!{a&:fBQ3Rf!|N&Kf;O1Q6@!u:%LO3S6M!{C,N!{C'!{;;LO3Q!sW+!{;+KQ6N!uJ'K!{;4J!zV&!v90!{6$Q!{+6J!{+4J!{+2JQ!z]%K!vF0!zNi!{x$!zNSuO3S6O!zN2O!$G;4e!zH,!t|H4op,4Hddlf!#]g%Q3GQ4vO1S6P!#]U'0Q6PO3S6QeS6RQ6Q!#_w+!zt%!sL%3!s7'3S6SeS6TQ6S!#_w;HO2S6UO!#_w86U!#Wx,!#_w06V!t>+<Q6VO3S6WeS6XQ6W!#_w8I!#_w+6Y!sb/YO3S6ZeS6[Q6Z!#^M+4O2S6\Q16f4Q4sO2S6]Q12Q!#_W$5!#d,&5Q!$3M$7!sJ&^!sg,:O2S6_Q16f:!#`,$6!$}v+!#8}$aQ16f9!sq';Q!$eB$=!sT&b!sT,EO2S6cQ16fE!#`F$6!$_u$!$_#$!sg'GQ!$3c$H!sJ&e!sg,VO2S6fQ16fV!#`A%6!$o=+fAO2S6h!#aM$!sr&T!sA&XO2S6!te$Y!s_'j!#]2&!#`}56!s<$!$za$f!s6+8f2!s;'O4O4S6k!$4_k!t}$!$xu%6l!$4_N!sH9!#bhW!${m$:!%4v,2S6m!#b}1S6n!#c$Z!$a_D6!$a_'!#cM94O6O7S6o!$7WE6l!#c5$!$a{J!s+$!#c7'0Q4tQ15Q3dQ!#c1&S6pQ12Q6\f5O2S6q!s3%Q6]!#c'3!#c765!#c=-!%49$S6rfOfEf=f>fJfQO7!#cC$i2I2H!#cI$Ii2J2H!ti%J!#c%A!#cu~!#cu?!#ci$i2K6heq_d!$9'$KS6sO2O6Q4np,4Hdfcf0Q!s9&!#ZK/eO3!$Bb%Q5eQ!#75$!#6i$!#5[$!#4}'!w1$!#dp+!#Em$7!$kL%!#Em+!$k&%6t!$?m&5Q45Q!#5#$6_Q!#4k,!#FX'!si3!$gS%6u!si';Q2iQ!#4w$6cQ!#4c%!si-?!si4v!si&v!si'GQ4;Q!#4y$6fQ!#4d,!si&C!si4w!si&w!si'TQ6iQ!#4e>!#4>nN!#4>'!#4;d!#38D!~/F!$m|E!$uq$!s+%DQ4?O3Q2SO3S6x!$n=G6xQ2EQ!$C@1!#3D[PQ15Q6pQ!#3-$!xY/4!xY4!#z+%6y!$Cu8!#3U@6rfOfGf9f:!#3K-!#3E$!#3?71!#3?G1!#3?G1!#3?G1!#3?>!#35$!vC,!#`F$6Q5e!v+&eS6z!#3>0fc!#3>+!s2$Q!sH&!#F&$5c!#EH&ZQ3QQ5iQ5k!s8'WQ!#R932!#R93{!#R9-{O2fEO3S6|!ss$!#g/&Q6|!#kg56}!sK$[Q!#fu%6}!#Z`4eQ5bg01SCS6~Q4pQ5\Q5aO3O6Q5_Q6~Q5YQ5]Q5V!#I9$JfE!#kS&UQ5^O3O2!sK$UQ5^fE!sJ$!$%_&Tbf0O3g01V!y-$!#6IB57!#5r46a!#5C5s!#4l46h!#4=g!#3AqM!}fSS70!u6,3_!#Gs%2!#^i%!#zA,55f4O2Q55!}KGS71!}N'E!#=q%6!}LD!#=e~!#=eU!#=[%72!}0,g01Wk!yx&YMf0Q!sC%i2L2!#>3%Li2M2D!sb%MQ4rQ5A!sc-[8!sc&\Zf0Q!$-^$!$,P$!$+r'55Q56Q6\f4Q57Q!$+6-49!$'z$!$'p$!$'f$2ifMQ5;Q5<Q70Q!w;$5@fHf@f:fCfJ!w;0!vm~!vmGS73!vg0^E!v&&_gf0Q!sC%i2N4!#~q'Ni2O2LB!s2$O!s+%!$4]&Of4O3Q4Qf4Q!$\<$!$[['45Q46Q47f8Q49Q!$ZQ$4;Q4<Q1ofEQ4=Q4>Q4ZQ4[f0f?!$Eb+!ur{O2O!t&%=!#VlSf<!#V_&cQ!$sv'!$rq'!$qfJ:f!$M,,S74O1S75!$CC175!$CCA75O3S76Q!$;V>7!$LR'B!sw%2O1Q76!#{N@!#X:1!#Xv&3cQ3Ef0p,2ltf<O!${0+!$Ce%!u=%7O1S78!#r;%EQ77!$CX$2!$Sw00O1O1S79!sN+1SQ!$So$0!$So3!t?+S7:!#^D%0!$Sb%0!$Sb%79Q7:!#;=57;!sW%Q74Q3TQ7!$:6$78Q7;!$gHBei2P2!$\X%Pi2Q4!$\T'Qi2R3H!sA&Ri2S2Hd!s2$S!%,E+iO2f0O6Q3^f1O6i2T2EL!sJ$Ti2U2ED!s2$U!yl,6!xQ&2{Q2`!v3%!$#X=!t5+QO2S7<!$#N17<!$\A2!$$KB!y:'3!sb$S7=!$$Z27>!t23>!$q}G7=O3S7?!za;:Q7<!sS';!sS$O2Q7?!z\81!$M/K!v`$!u1,@O1S7A!|k3A!|kCAO3S7B!|kA@!|k-A!|k'B!u5;O!%,nBc!{t'!#_B,Q!#_;&7C!{n%6!}/53:!sb$!ui,DO1S7EO1S7F!}?,E!}?7Q7CO1S7GO1S7H!}C27G!}?86O3S7I!|f'CQ3RQ7G!|f%HQ7I!#dY4S7J!sT'D!}<$E!sT%FQ7J!}<D!|1/!%fPCQO6O2Q!%fA6Qf6O5!#f4&S!s+$R!#8z<i2V1s!}Y$Vi2W2Hk!sW$W!s+$@i2X1!s7%Xo").
Qed.

Lemma cb_loop_rt : forall f k b, 0 <= k < N -> (Z.to_nat (N - k) <= f)%nat ->
  RT.cb_loop f sym (3 * N) lt dt {| RT.c_sx := 3 * k; RT.c_bw := b |}
  = Some {| RT.c_sx := 3 * N; RT.c_bw := rt_sbs b (OvKit.cb_calls_from s0 lfc ldl dfc ddl k (Z.to_nat (N - k))) |}.
Proof.
  induction f as [|f IH]; intros k b Hk Hf; [lia|].
  cbn [RT.cb_loop]. rewrite cb_step_eq. cbv zeta. cbn [RT.c_sx RT.c_bw].
  replace (Z.to_nat (N - k)) with (S (Z.to_nat (N - (k + 1)))) by lia. cbn [OvKit.cb_calls_from].
  rewrite rt_sbs_app, sym_calls_rt by exact Hk.
  destruct (Z.ltb_spec (3 * k + 3) (3 * N)) as [Lt|Ge].
  - replace (3 * k + 3) with (3 * (k + 1)) by lia. apply IH; lia.
  - replace (Z.to_nat (N - (k + 1))) with 0%nat by lia. cbn [OvKit.cb_calls_from rt_sbs].
    replace (3 * k + 3) with (3 * N) by lia. reflexivity.
Qed.

Theorem cb_all_rt : forall b, 0 <= N ->
  rt_sbs b (OvKit.cb_all s0 lfc ldl dfc ddl N) = RT.compress_block sym (3 * N) lt dt b.
Proof.
  intros b HN. unfold OvKit.cb_all, OvKit.cb_calls, RT.compress_block. rewrite rt_sbs_app.
  assert (EE : rt_sbs (rt_sbs b (OvKit.cb_calls_from s0 lfc ldl dfc ddl 0 (Z.to_nat N)))
                      [(arr_get lfc DS.END_BLOCK, arr_get ldl DS.END_BLOCK)]
               = RT.send_code RT.END_BLOCK lt (rt_sbs b (OvKit.cb_calls_from s0 lfc ldl dfc ddl 0 (Z.to_nat N)))).
  { cbn [rt_sbs]. unfold RT.send_code, RT.t_code, RT.t_len.
    rewrite (Hlfc DS.END_BLOCK), (Hldl DS.END_BLOCK) by (unfold DS.END_BLOCK; lia). reflexivity. }
  rewrite EE. f_equal.
  destruct (Z.eqb_spec (3 * N) 0) as [Z0|NZ].
  - replace (Z.to_nat N) with 0%nat by lia. reflexivity.
  - pose proof (cb_loop_rt (Z.to_nat (3 * N) + 1) 0 b ltac:(lia) ltac:(lia)) as E.
    replace (3 * 0) with 0 in E by lia. replace (N - 0) with N in E by lia.
    rewrite E. reflexivity.
Qed.

End Sym.

(* ------------------------------------------------------------------------- *)
(* 3.  The block body as a pair                                              *)
(* ------------------------------------------------------------------------- *)

(** S5's block body (the pristine calls, [sbs_run]) against RT's
    [compress_block], under S5's room for the whole run ([sbs_ok]). *)
Theorem br_cb_body : forall y b s0 lfc ldl dfc ddl lt dt (sym : Base.zarr) N,
  bw_rel y b -> DS.ds_pending_out y = 0 -> 0 <= N ->
  (forall i, 0 <= i < 3 * N -> DS.sym_buf_get s0 i = sym i) ->
  (forall j, 0 <= j < N -> DO.sym_okb s0 j) ->
  arr_rel lfc (RT.tr_fc lt) 0 286 -> arr_rel ldl (RT.tr_dl lt) 0 286 ->
  arr_rel dfc (RT.tr_fc dt) 0 30 -> arr_rel ddl (RT.tr_dl dt) 0 30 ->
  SM.sbs_ok (arr_len (DS.ds_pending_buf y)) y (OvKit.cb_all s0 lfc ldl dfc ddl N) ->
  bw_rel (SM.sbs_run y (OvKit.cb_all s0 lfc ldl dfc ddl N)) (RT.compress_block sym (3 * N) lt dt b)
  /\ DS.ds_pending_out (SM.sbs_run y (OvKit.cb_all s0 lfc ldl dfc ddl N)) = 0
  /\ arr_len (DS.ds_pending_buf (SM.sbs_run y (OvKit.cb_all s0 lfc ldl dfc ddl N))) = arr_len (DS.ds_pending_buf y).
Proof.
  intros y b s0 lfc ldl dfc ddl lt dt sym N Hb Hpo HN Hsym Hok H1 H2 H3 H4 Hsbs.
  rewrite <- (cb_all_rt s0 lfc ldl dfc ddl lt dt sym N Hsym Hok H1 H2 H3 H4 b HN).
  exact (br_sbs_run _ y b Hb Hpo Hsbs).
Qed.

Print Assumptions br_cb_body.
