(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6): the stage premises G6 proposes for the groups (P_* of D6A/DeflChainA) where
   they are model facts, stated on the stage's own input state, and the model lemmas that discharge them from U's
   whole-call preconditions (D6U Defl6g_M / Defl6h_M / Defl6x_G, image-free, unchanged):
   - [trl_okA]: the trailer stage's facts (Defl6x_G.bsafe_f's trailer clause, at the state the block part leaves);
   - the block stages' premise is Defl6x_G.bsafe_f itself, at the state at the block test;
   - [bsafe_of_dsafe6h]: outside the header case, bsafe_f at X4g from Defl6h_M.dsafe6h;
   - [blk_trl]: bsafe_f at the block test gives trl_okA at every state deflate_blocks hands on. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free
  Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflPreA () := KReplay.lz_vm "##s\I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C9!tLT3D6U8Defl6x_G7bsafe_f!t4,4Init5Logic2eq!tN/!s@$9Datatypes4prod!sF>6option00C!v@e7!v@&>!v;'blocksK!tjA1K!tjC2K!v|?!sD>8positive!sKI3!v~83and00C56Stdlib6ZArith6BinInt1Z2le!tm@1!tHG1C!z^r;cs_avail_in!t&s7ds_strm!v1>t!sB<3pow!t_s<ds_lookahead!t's9!ud$atus!t$s8ds_level!xkt!wg%ategy!~w=bool!~Uh>Ref!tM&Hdr5;!~T%_condK!tLA!{]t<!{]+out!#6tb3X5f!#9-e9!to&Lz!v8%!#9%&!tmdBSfK!tm|2C!#5b7not!wzf9SendModel4BINV!#33<mu!|'t>ds_lit_bufsize!t,s:ds_pending!t%f5T!s<$tr_align!sxl?tr_stored!#=:$!zJYS!up$6_M_free7fp_pre6!{>c4X6df!skff!skd3G7f!#=r?3!#<Ivwrap!#4id7f!|d=ad!#;ls8cs_adler!u0`h_M7trl_stg!uxe8f!#B3vtota!#B3i!#6x+=flush!#3>'!#6x65proj2!sA=1!sA86eq_ind!#={|body!t+uA!#J_0_eqK!uT72eq01!#M&8or00!#?cA2!#<'|4!#6N`5_free6bst_stC!u<;3fs!#<zf!#Ns&Arun_compress_func!tH=orb!{fp?!v[-_eqb!w`}1!t%}3!#6o<eqb!#?Nsset!#K^y<FINISH_STATE!#B]sset_last_flush!#URC!#JAf6ZIface4Z_OK!sum?Z_PARTIAL_FLUSH!|=<4negb!tFm7Z_BLOC!u@n<Z_FUL!u='!|/o:clear_hash!{gxinsert!t%s?set_!~9+!t-u<!}r%r!t'%!#6d;snd!#:{74True!#`a3!#>J%False!#;B3!s_/!#>h89!s_$_ind!sE87f_equal!s~83an!#`U4!#<w+2!s@<!#a1<4list02I4!#6Q%9micromega:ZM!s1';!#6f$!wX$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N!wDC1I!sFA!w876VarMap1!x&9!sD,!sb75Tauto8GFormula08I!vQC7!sQ'0C!su;5eKi!|V4!u@-uni!t\?4ki!{B%!t|D4K!t|L1!yC>5PExpr!z`F3Op2!spG!xT>!ur$!uRG7!v}<8B!sJ&C!z6@CZ!sT$Checker_sound!sXA=!sX0C!yb<4f!#4a:8!#Lj$_rC=!#7eS4D17b3DUA3Tr23D6A8DeflPreA3FXG7trl_okA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the trailer stage's facts at the state X the block part leaves (bsafe_f's trailer clause at X; PBL is the call's) *)
Definition trl_okA (ds : deflate_state) (f : Z) (X : deflate_state) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  f = 4 ->
  -2 <= ds_wrap X <= 2
  /\ 0 <= ds_pending X /\ ds_pending X + 4 <= PBL /\ 0 <= cs_adler (ds_strm X) < 2 ^ 32
  /\ (f = 4 -> 0 < ds_wrap X ->
        fp_pre6 PBL (trl_stg X)
        /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63
        /\ 0 <= cs_total_in (ds_strm X)
        /\ (ds_wrap X = 2 -> ds_pending X + 8 <= PBL /\ cs_total_in (ds_strm X) < 2 ^ 64)).

(** outside the header case: the block part's facts at X4g *)
Lemma bsafe_of_dsafe6h : forall CSAFE ds f, dsafe6h CSAFE ds f -> G4h ds f -> bsafe_f CSAFE ds f (X4g ds f).
Proof.
  intros CSAFE ds f HS HG4.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  pose proof (proj1 (proj1 HG4)) as HG3.
  unfold bsafe_f.
  split; [exact Hf|]. split; [exact (Hai4 HG3)|]. split; [exact (Hlk4 HG3)|]. split; [exact (Hst4 HG3)|].
  split; [exact (Hlv4 HG3)|]. split; [exact (Hsg4 HG3)|].
  split; [exact (Hblk HG4)|].
  intros HG7. exact (Htl (conj HG4 HG7)).
Qed.

(** bsafe_f at the block test gives the trailer's facts wherever deflate_blocks goes on *)
Lemma blk_trl : forall CSAFE ds f Y Y', bsafe_f CSAFE ds f Y -> deflate_blocks Y f = (Y', None) -> trl_okA ds f Y'.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflPreA ()) [] "#&i;p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g001PS11p-0pB100!s+&Q10Q11!s+$!sI$nf4f3f2f1O4g0036S12g003PS13!sH%40S14Q11O1O2S15g004RS16f2f3O2g005lS17!sv$!sL%f1g006LS18!s[%4O3Q12Q11f4g006nS19g007LS1:Q1:g0081S1;O1O1S1<O1S1=O3S1>g008VS1?Q1?g0091S1@g009MS1Af5O2Q1@f5Q!sq$9kS1BQ1:Q!sl%O1S1CO2O2Q!sc$Q1@Q1Ag00:PS1Dg00;lS1Ef4!sO%F!u9$=DS1GQ1Fg00=`S1HQ19!sv,S1I!s6$B!s%-!t7&O1S1J!v6%K!t@6>=S1L!t8$2Q1GQ!s2%Q!sQ8?ZS1M!sQ-M!sQ=A4S1N!sQ'@Q!s2%!tp'<!tc%O!s^6BMS1P!s^-!s2$Q1=!sQ+2g00CiS1Qg00DIS1Rf4f5!v>$EgS1SO3Q1?f8f5f6!t&4FGS1TQ1Eg00GdS1Uf6f5O2!tZ%V!uI&V!uE+2g00HhS1Wg00JCS1X!sU%g00KGS1Y!t7$!xe%LbS1Z!yT&7Q1AO3O1Q!s8/=O3!uG%?!s:,9!wf%3S1[!sl%M;S1\g00NMS1]g00NjS1^f9!ut&S1_Q1Uf8f7O2S1`!v<$g00PIS1ag00QdS1bQ1`O1O1Q1_O2O2!|W'?!tY$[!ta/8Q1C!ts%?Q1\Q1]Q1^f:!t8+cQ1Uf9f8O2S1d!wN&ag00S6S1eQ1dQ!|C&Q1AQ1AO!wg$c!tA,!tG+g00TOS1f!t/&8!t/+gg00U[S1hf7f6!xs3Q!wj'V`S1i!sH&!wj$j!wj&j!wj,!vk,!{V'S1k!wa&!ss%L!v4$S1l!sc&l!sc&!tt%O2!s$'!s6,!s0%g00WeS1mf5f4!to-g00XiS1n!}0/og00YGS1pg00Z_S1q!y@%S1rO1S1s!v`&sQ1I!ub+!tj%aQ!sI%t!s<'g00[cS1uQ1t!vI$!vX&7!vX+v!{;4\@S1wQ1E!sq$O1S1x!u_&xQ1HQ!~t&:!s%'<O1S1y!sO%z!~r%{!vi-6!zj$S1|!sh$AQ1pQ1q!wI+!tI%fQ1_g00]YS1}Q1q!zQ'~!{H0Q!v'$^aS20!sG&2!yG$pQ1~O1S22!|M'!v%,21O1S23!u4%23!u4-BQ1JO!#8$$24!va0g00_eS25!uv$~!sJ%!tO&22Q1I!xx,u!w4$q!{=&26O1S2!yO%yO1S28O2!{&$!tJ$!su$!sI%!}5$!ve/z!tW':!y[5!{e/!ym5!s$'!un-oQ1p!#5B,!s2$!y<6!sI'!u@,!#5k'Q!y$3Q!x{$!#9/%2;!uH&;Q!xU'!xH,f5!xA0Q1}f6!x26aAS2<!sC'1S2=!x5$!s4$!x15=O1S2>!tC&>Q!wt2!vx%!so'?!wq+!su%!wu4!{]$!w`5f7O1O1Q!wGKf!tN,f7!w/$f7Q!#<i4Q1D!t&+S2@!t>&@!#:{5Q1L!sM$!#;t&!}S$!sL6M!sL-M!sL<N!sL'@!s2&Q!#;]4Q1P!sL-P!~m+O!wr+QQ1Rf7f!vJ$!#;I%;f8f9!sn3T!|7$d!u[%A!u[&A!#6M-WQ1X!|3%Q!#;&+!#90+:!#:}3:!#39$2B!#;$0:!#;$,2C!s>$!#9_&<!#4|&2DQ1Uf;f:O2S2E!uU&aQ1bQ2E!xR%DO!#:g22C!tK/;!#:g6=!t-+FQ1Uf<f;O2S2GO2S2H!t1'eQ2G!#:e52FO!#:e4Q!#:`';!t$+IQ1hf:f9O!#:[7Q1i!sC&!w/$J!w/&J!#:V0:Q!#:I32EO1S2K!sV&K!#:IIQ1m!#6c$!tX-oQ1p!#4r%L!vx%2L!#3a327!s4,uQ27!#3Y%c!uJ3wQ29O1S2M!tg&MQ!#9+/9!xq$!#9%/!ut$S2NO1S2O!su&fQ2DQ!#9&$!xb&P!#3v2Q20!sB'QO!s7%PO1S2R!#3r5QO1S2S!t`&S!#3r8!se$!#8c-R!#8c7!y9&T!#3v&2FO!#8X-T!x5%UQ!#8Cg!#3q&8!s|%!#EO%2V!#3q98!#3q,8!#3q;!sL,M!sL<N!sL'@!s2&!#3q9!sL,P!#C:'O!#3q0!#3a%!#3q%<f9f:O!{n8U!{n/W!ua&W!#3w3!sK$!#3w7;!#3w3;!#Gv5;!#3t-XQ1?Q!~I,bQ2G!#3T$!~;-!t2&2X!t$/<!#3T6>!~R+YQ1Uf=f<O2S2ZO!#4\'eQ2Z!#3Q6YO!#3Q82DQ1h!{L%!vR9i!sC&!vR$[!vR&[!#3B0;!#3B5GO1S2\!sV&\!#3BM!#8=%!#3B,!}j%@Q2O!#F36!~5%]O!#3B-]!#3B$2I!uJ3w!|Q$N!uD%^!tl&^!#3G&2B!#3=%2RO!#3+'FQ1}!}+%!~{4!}`&_!~{&TO1S2`!~{6_O1S2a!t<&a!~{5U!vh'Q2`!~q8!xV&bO1S2c!~t&YO!~t/!sA$d!#?pM!wQ3!w801p!}--!s2$!#D768!v2+!#AZ&!}W'!w@:!#3l&e!u1&e!w?41pf9!s|+!wC&f:!wB5<!s>'1S2f!wE$!s4$!wA5fO1S2g!t>&g!#D29:!#7=/!sr%!#D/4;!#77'!wA/f;!#D/P0!tn-D!tK+S2h!sz&h!#6x9;!#6x,;!#6x;!sL,M!sL<N!sL'@!s2&!#6x9!sL,P!#?R'!wN,QQ1Rf;f<O!#6x+?f<f=!sn3T!z]$Z!u[%i!u[&i!#6r3!{H$!#6r7>!#6r3>!#Ck%j!#6u0>!#6u-k!s>$!#65&@!#65'lQ1Uf?f>O2S2mO!#Ck-m!x6%lO!#7=3k!tK/?!#7=6A!t-+nQ1Uf@f?O2S2oO2S2p!t1'eQ2o!#7@6nO!#7@8!t$%?!t$+qQ1hf>f=O!#7O;!sC%!w/$r!w/&r!#7O0>!#7O5mO1S2s!sV&s!#7OM<f;O!#3=2!#47%t!vx%2t!#Ck4c!s4,uQ2c!#35%Y!uJ3wQ2dO1S2u!tg&u!#Ck0=!#Ck4!ut$S2vO1S2wO!#3H'l!#Ck%!xb&x!#7n6!sB&y!#7n%xO1S2z!#3S5yO1S2{!t`&{!#Ck:x!#Ck0z!#7x7!y9&|!#3Z'nO!#7u-|!x5%}!#7ufAQ1Lf<!#3E,<!#3E;!sL,M!sL<N!sL'@!s2&!#3E9!sL,P!#M{'O!#3E0!#35%!#3E%@f=f>O!{B8U!{B/~!vH&~!#3K3!sK$!#3K7?!#3K3?!#C?5?!#3H,3!}>$!}u,bQ2o!#3$$!}g-!t2&30!t$/@!#3$6B!}~'31Q1UfAf@O2S32O!#C?,32!~}631O!~}92lQ1h!zx%!vR9i!sC&1O1S3!#]_%33!~n1?!~n6oO1S34!sV&4!~nN!#7i%!~n-!}>%@Q2w!#C?7vO1S35!s<,uQ35!~n&q!uJ3!#C?$v!uD%6!tl&6!#>~'j!~i&2zO!~X+nQ1}!|X%!~O4!}4%37!~O&|O1S38!~O537O1S39!t<&9!~O5}!vh'Q38!~E8!xV&:O1S3;!~H%3!|q&!~H%!sA%<!#C?[!w601p!}+-!s2$!#C=6<!v0+!#@h&!}U'!w>:!sX$1S3=!v#&=!w=41pf=!s|+!wA&f>!w@5<!s>'1S3>!wC$!s4$!w?5>O1S3?!t>&?!#C=9>!#C=2!sy$!#C=2?!#6a&!w?0f?!#C=\L!uQ'G!s2&!#6L9?!#6L,?!#6L;?!#6L,?!#6L;!sL,P!#>R'!v|,QQ1Rf?f@O!#6L+Cf@fA!sn3!~x$3!~r&!#b5%3@!#6F3!zt$!#6F7B!#6F3B!#Bk$3A!#6I0B!#6I-B!s>$!#5a&D!#5a'CQ1UfCfBO2S3DO!#Bk,3D!wd$3CO!#6i3B!tK/C!#6i6E!t-+EQ1UfDfCO2S3FO2S3G!t1'eQ3F!#6l6EO!#6l8!t$%C!t$+HQ1hfBfAO!#6{;!sC%!w/$I!w/&I!#6{0B!#6{43DO1S3!#`0%3J!#6{M@f?O!~k3!#3c%K!vx%3K!~k43;!s4,uQ3;!~c%31!uJ3wQ3<O1S3L!tg&L!#Bk0A!#Bk4!ut$S3MO1S3N!su&fQ3C!#Bk%!xb&O!#7B6!sB&P!#7B$3OO1S3Q!#3%5PO1S3R!t`&R!#Bk9!t1$!#3&+3Q!#7L7!y9&S!#30'EO!#7I-S!x5%T!#7Id!~u$@!~u-@!~u<@!~u-@!~u<!sL,P!#LS'O!~u1!~e&!~u&DfAfBO!zr8U!zr/U!vw&U!~{4!sK$!~{8C!~{4C!#BC5C!~x/VQ1?Q!}M,bQ3F!~X%!}?-!t2&3V!t$/D!~X7F!}V+WQ1UfEfDO2S3XO!#BC-X!~U7WO!~U93CQ1h!zP%!vR9i!sC&!vR$!#Um%3Y!~F1C!~F6FO1S3Z!sV&Z!~FN!#7A%!~F-!|n%@Q3N!#BC6!}9%[O!~F/[!~F&H!uJ3w!{U$M!uD%!#`J%3\!~K'3A!~A&3QO!~0+EQ1}!|0%!~#4!|d&]!~#&SO1S3^!~#6]O1S3_!t<&_!~#43T!vh'Q3^!}u8!xV&`O1S3a!}x&!#f\&!}x%!sA$b!#BCY!w401p!}&-!s2$!#BA6@!v-+!#?l&!}S'!w<:!sX$1S3!#yQ%3c!w;41pf!#<Q+!w?&fB!w>5<!s>'1S3d!wA$!s4$!w=5dO1S3!#_p%3e!#BA9B!#BA2BO!#BA5C!#67'!w=/fC!#BA\M!uQ'G!s2&!#5|9C!#5|,C!#5|;!sL,P!#=Z'!vV,QQ1RfCfDO!#5|+GfDfE!sn3!#As$X!vy%f!vW&f!#5v3!zL$!#5v7F!#5v3F!#As%g!#5y0F!#5y-h!s>$!#59&H!#59'iQ1UfGfFO2S3jO!#As-j!#6A$iO!#6A3h!tK/G!#6A6I!t-+kQ1UfHfGO2S3lO2S3m!t1'eQ3l!#6D6kO!#6D8!t$%G!t$+nQ1hfFfEO!#6S;!sC%!w/$o!w/&o!#6S0F!#6S5jO1S3p!sV&p!#6SMDfCO!~E3!#3;%q!vx%3q!#As4a!s4,uQ3a!~=&W!uJ3wQ3bO1S3!#_y%3r!#As0E!#As4!ut$S3sO1S3!$6K&fQ3i!#As%!xb&u!#6r6!sB&v!#6r%uO1S3w!~[6vO1S3!$6Z%3x!#As:u!#As0w!#6|7!y9&y!~b+kO!#6y-!$7E$3z!#6yb!~M$D!~M-D!~M<!sL,P!#K3'O!~M1!~=&!~M&HfEfFO!zJ8U!zJ/!#a1%3{!~S4!sK$!~S8G!~S4G!#AK5G!~P/|Q1?Q!|},bQ3l!~0%!|o-!t2&3|!t$/H!~07J!}-+}Q1UfIfHO2S3~O!#AK-~!~,7}O!~,93iQ1h!z$%!vR9i!sC&1O1S40!vR%40!}v1G!}v6lO1S4!#8D%41!}vN!#6q%!}v-!|F%@Q3t!#AK7sO1S4!s<-uQ42!}v&n!uJ3!#AK$s!uD%!#_-%43!#=6'g!}q&3!#hB+3kQ1}!{`%!}W4!|<%44!}W&yO1S45!}W544O1S4!#]~%46!#AK4z!vh'Q45!}M8!xV%47O1S48!}P&}O!}P-!sA%9!#AKW!w201p!}$-!s2$!#AI6D!#AI3!}Q'!w::!sX$1S4:!u{&:!w941pfE!#AI-kQ1}fF!#AI9F!st%;!w?$!s4$!w;5;O1S4<!t>&<!#AI9F!#AI2FO!#AI5G!#5e'!w;/fG!#AI\N!uQ'@!s2&!#5T9G!#5T,G!#5T8GfHO!#5T+KfHf!#}E3!#@{$~!vS%!#a/%4=!#5N3!y|$!#5N7J!#5N3J!#@{$4!#aN0fJ!#5Q,4!sj%!#4i&L!#4i&4@Q1UfKfJO2S4AO!#@{,4A!vp$4@O!#5q24?!tK/K!#5q6M!t-+BQ1UfLfKO2S4CO2S4D!t1'eQ4C!#5t54BO!#5t8!t$%K!t$+EQ1hfJfIO!#6';!sC%!w/$!$7P%4F!#6'0J!#6'44AO1S4G!sV&G!#6'MHfGO!}w3!~k&!x:$@Q4H!}w448!s4,uQ48!}o&}!uJ3wQ49O1S4!#^1%4I!#@{0I!#@{4!ut$S4JO1S4K!su&fQ4@!#@{%!xb&L!#6J6!sB&!x4$pQ4LO1S4N!~56MO1S4O!t`&O!#@{9!t1$!~6,4N!#6T7!y9&P!~<'4BO!#6Q-P!x5%Q!#6Q`!}}$H!}}-H!}}9!}m&!}}&LfIfJO!yz8U!yz/!#^q%4R!~'4!sK$!~'8K!~'4K!#@S5K!~$/SQ1?Q!|U,bQ4!#Ou$!|G/!t2&4S!t$/L!}`7N!|^+TQ1UfMfLO2S4UO!#@S,4U!}]7TO!}]94@Q1h!yX%!vR9i!sC&!vR$!$@e%4V!}N1K!}N6CO1S4!#Re%4W!}NN!#6I%!}N-!{v%@Q4K!#@S6!|A%XO!}N/X!}N%4!#Qr3w!z]$J!uD%!#]>%4Y!}S'4>!}I&4!#f&+4BQ1}!{8%!}/4!{l&Z!}/&PO1S4[!}/6ZO1S4!#\6%4\!}/44Q!vh'Q4[!|}8!xV&]O1S4^!}$&TO!}$/!sA$_!#@SU!w001p!|~-!s2$!#@Q6H!#@Q3!}O'!w8:!sX$1S4`!uy&`!w741pfI!#@Q,!w;$fJ!#@Q9!x,&a!w=$!s4$!w95aO1S4b!t>&b!#@Q9J!#@Q2JO!#@Q5K!#5;'!w9/fK!#@Q\P!uQ'@!s2&!#5+6KfLO!#5++OfLfMO!}X74U!v,%!#^q%4c!#4~3!yT$!#4~7N!#4~3N!#@'%d!#5%0N!#5%-e!s>$!#4A&P!#4A'fQ1UfOfNO2S4gO!#@'-g!#5I$fO!#5I3e!tK/O!#5I6Q!t-+hQ1UfPfOO2S4iO2S4j!t1'eQ4i!#5L6hO!#5L8!t$%O!t$+kQ1hfNfMO!#5[;!sC%!w/$!$hB%4l!#5[0N!#5[5gO1S4m!sV&m!#5[MLfKO!}Q3!~C&n!vx%4n!#@'4^!s4,uQ4^!}I&T!uJ3wQ4_O1S4!#\A%4o!#@'0M!#@'4!ut$S4pO1S4!$%Q&fQ4f!#@'%!xb&r!#5z6!sB&s!#5z%rO1S4t!}g6sO1S4!$:D%4u!#@':r!#@'0t!#6+7!y9&v!}n+!$DB&!sj%!$/c$4w!#6%X!}U'!}E&!}U&PfMfNO!yR8U!yR/!#\Y%4x!}[4!sK$!}[8O!}[4O!#?[5O!}X/yQ1?Q!|,,bQ4i!}8%!{w-!t2&4y!t$/P!}87R!|6+zQ1UfQfPO2S4{O!#?[-{!}57zO!}594fQ1h!y0%!vR9i!sC&!vR$|!vR&|!|~1O!|~6iO1S4!#Pw%4}!|~N!#5y%!#?[-!#cx%4q!#?[7!{q$~O!|~/~!|~&k!uJ3!#?[$p!uD$5!#[N%50!#;J'd!|y&4!#cj+4hQ1}!zh%!|_4!{D%51!|_&vO1S5!$q/55!t<$!#ZF%53!#?[4w!vh'Q5!$pc8!xV%54O1S55!|X&zO!|X-!sA%6!#?[S!w-01pfL!#?Y,LO!#?Y7L!#?Y3!#Rr&!w6:!sX$1S57!uw&7!w541pfM!#?Y-hQ1}fN!#?Y9!$X8$58!w;$!s4$!w758O1S5!$;'%59!#?Y9N!#?Y2NO!#?Y5O!#4i'!w7/fO!#?YS!#4\&NfOO!#4\+RfOfPO!}07!#3-$S5!#\[%5:!#4V3!z=$!#4V7Q!#4V3Q!#?3$5;!#4Y0Q!#4Y,5<!s>$!#3q&S!#3q&5=Q1UfRfQO2S5>O!#?3,5>!u|$5=!yg2ZQ5<!tK/R!#4y6T!t-+?Q1UfSfRO2S5@!t-,eQ5@!#4y55?O!#4y9zQ1h!|9%O!#4y9!sC%!vu$!$qS%5!$qS/!v/$!#4y25>O1S5!#S\%5B!#4yM!wg&!#>y0!}a%C!u^%5C!|q45!$Dm/5!$Dm%4z!uJ3wQ56O1S5D!tg&D!|e'5;Q!#>o-!x#&!#bu-5?!#>l%!w;&!#c#50!sB'G!#53$5FO1S5H!|z6GO1S5!#YS%5I!#>l95!#c%05H!#5=7TfSO2S5J!}%'!y?%U!y?+!$qn&!sy%J!}9P!w\'!}='PfQO!}=%S5L!|b,!vL$!|b$S5Mg00b\S5N!{0,S!|g&S5O!s;0=!s;%Pg00c7Q1?Q5OQ5P!vs-fS!|x/Q!s>$\Q5KQ1U!um'RO!|i/R!|i%!z&-!sZ$ZQ5Q!|i/T!|i7V!vP+SQ1UfUfTO2S5!s'$U!|l-T!|l7SO!|l95?Q1h!y'%O!|l:!sC%!|l$!#WD%5!#WD1S!|l6RO1S5!#WD%5!#WD8Q5N!t=35!$,t$5X!s_&X!s_&S5Y!x;,!t_$!#5w7T!#5w3T!#5w%Z!#5w0T!w}/[!xH$U!wl-T!wl%S!wl5!%7v/U!wl7W!wl+\Q1UfVfUO2S5]O!#5W-]!wi7\!wi;KQ1h!yd%!wi;!sC%!vX$!$mA%5^!wi1T!wi6TO1S5!$4}%5_!#5W?S5`Q5NfUfRfS!tS%5YQ5`O2f3f1O1O3f0O4O3O3i202HbpB0120i212Hc!s2$1Q5LQ5MQ5P!uW/g00cRS5aQ15Q16fQ!xF%5!u%$5f0Q!%Dh0Q!vS'O4S5bO3i221p!t+$2fN!~]$5Q1R!sl%g00cnS5c!sz&5bn010!s#$20!uE$dg00eL!sE%O6!t@%Q5d!tA2P!tA,O3Q1R!uu'Qg00g0S5eQ1Qf0!w'&QQ1RfSfTO2f0O3!s6$!s<'UfV!s<'2Q1Qf1!#>g'ZfWfX!xE9UfXfW!xE'!$1|%5!$1|4!sK$!{t8Y!#5+'g!s;0!{w$h!{w1Y!{w/i!{70[!{7+jQ1UfZfYO2S5kO2S5l!|B-k!|B%j!|B5i!|B/Z!|B7\!t1+mQ1Uf[fZO2S5n!|B0n!|B7m!|B:!s}%Z!s}+oQ1hfYfX!|Q=!sC%!w2$!$1O%5p!|Q1Y!|Q6kO1S5q!sV&q!#?&K!{L%QQ15f2Q5c!xr'!z:0W!{U/r!z~1!sQ2V!sQ/s!y|+3!y|&!y@'!x$&t!yC&!wX'[!#;-%!ve2g00gJS5u!y:'Qf4g00gdS5v!sd/Z!y{&!yc,Qf4!tG/5tg00hDS5wO3!vl+0fX!uv$0!s{$i_S5xg00jjS5y!uO$Wg00kGS5zfY!xz%{O3Q5tO2fY!v$1O3O2i233HbdpB1123i241E!s1$4i254Hblk!s4$5i263Ebc!s3$6f1!ty%Q1RfT!#7H$|!u',QQ1S!#?&%}Q1?fYfVfW!}[;WfV!yO'!$fn%5!$fn4!sK$!}[8X!#:Q3XQ!#Vz4X!}U-6!{K%\Q5oQ1U!zw%S61!|;,bQ61!}C%o!}C46!$g#/Y!}C-!~',eQ5k!|{7j!|{@Y!|{&Q1h!#4g%!|x:!#5++6!sJ$GQ62!|x1X!|x56!sV$!#Ss%63!|xDS64!|{05c!x2'!|H0U!|H-65O3Q5}!w{,!vx&6!|>2Z!|>0S67!t7&5zfX!|p$68Q13!{,%O2S69Q5eQ69!#8v&69Q5{!#8Z$!sK&!s<'zf[f\!#8v,5!sH-5f1!#37$g00ldS6:g00mAS6;f0g00n^S6<O2Q!s5%109S6=O2S6>!ug3!}'%g011TS6?!wZ'QQ10Q6:Q6>!sh$Q5wO2O2g0121S6@f1g013LS6AO2f1!#<716B!z$$1A!sV$4iS6CQ6BQ1n!zl%2Q6B!sX1g016HQ11g016jO2S6DO4!#=S%!tJ$1YO2!s6'!to'2<!tr'?f_g0189S6EO2!{P$B!uK-9SS6F!sK':1S6GO2!sE'!s=';CS6H!t1&0!t1$Lg01<ZS6IQ1e!u2$!{`1S6JO1S6K!u\,>2S6Lg01?MS6Mg01@mS6NQ6K!sF$!s'-6K!#7\16J!s7-100!v;1100!sV0!{X$O!v}+!x726CQ6O!w-/!vf$!sI1O!{D,!t601!sO3B!sO:0!s]1i271xi281si296bstaten2001127000121128129!|s2[!#A|/!|p'g01BJS6P!{H%f3O3S6Q!|y2`!#:98Q!#:4,Q1SQ5vO3S6R!s^,_!#:3/!~2+6QQ!#9|1]Q5xQ!#9j&f3O3Q6QO2O3O2!#9D$!#9?&:2Er!s2$:f1!}k3^f_!wd,Wf1!#G1$!}x'!{0%:Q6;f1Q!}['1Q!}V%SO2S6T!}Y7Q!}T6S!sa%!}T%S6UQ6@f2Q!}M$2!}M3V!yN,6CQ6V!y@/V!zU3!}901!}9$S6W!}<?`Q!}7+V!u%,F!sA&!},2`Q!}$3Q!|{&V!|{5XO1S6Y!u2+LQ6MQ6NQ6Y!|l4!#>H1Q6X!|l3V!|lCZ!|l?Z!|lBZ!|lKV!|lI!|D2^!|D8Q!|?'!z/,4f3O4S6[O3S6\!|O2c!|O8!z{-bfc!z{/5!z{7!z_I!zM$6!zM%6!zM3]!zM1]!vy/]!zM>!zC@d!zC,]!zC2d!zC4d!zC<!#T;3S6^O1S6_!zC5_!zC4_!u33^!zC3]!zCC`!zC?`!zCB`!zCK]!zCXb!zC8f3!y}2g!#7N?!#7@-f!#7@'S6a!#7C-f3!#7B2dQ5xf8f3!#764!#70%3!{,,afbO2S6b!{|-Q6<!#7-8Q6<!#7/&!s1$=O2S6cO2!#7,Jc!s_&!#7-$Q6@f5!{\$S6df5!{_3e!{_1e!x=/e!{_>!t0$!#ABBc!{g$S6f!{j$e!{j2c!{j&S6g!sY0HO2S6h!{p7e!{p5iO1S6j!{p5j!{p4j!uD3i!{p3e!{pCk!{p?k!{pBk!{pKe!{pXa!#JH-l!#78/<!{t2f!#g_&6m!{w0!#^#%!y|>!%e:%1!yd$nQ6Cf7!ul,f7!yF8!#JD'!sx%p-0f!s3&!s1$g01Bgg01CCS6oi2;1on10112;0002!su&i2<1d!#CO%!wS$2012<12;i2=1epB012=S6pg01C`S6q!v82c!v8/rf1O6Q6og01D<S6s!~d&!~J1!|L&!~K5!}N$O3O2f0O2i2>1HpB212>!tQ$3!s+$4!s+$:!~Y&!~P11Y!~P:1Y!~P+1Y!~P&t!~PMt!s_&!~P'!~F6u!~F1u!zk/u!~F@1Y!~FB!~<%u!to,!~,+!}{8u!}{5vO1S6w!}{5w!}{4w!ty3v!}{3u!}{Cx!}{?x!}{Bx!}{Ku!}{J!}a1!w2%3Q!}O2!ze+!#:K1eQ!#Je7!xx%!z|/cQ5xf7!x6$!z|%Q5e!wb$SO2S6y!s4$W!sE$f`!#:k$!{6H6=!#:`:=!#:`+=!{6&z!{6Mz!s_&!{6>{!{61{!w~/{!{6@6=!{6H{!{6K!$4f3S6|O1S6}!{65}!{64}!ty3|!{63{!{6C~!{6?~!{6B~!{6K{!{6X!w2%!{64!#9_=n!u,$@f7!#@A$70!u7-70!xG76pQ6qQ!#8#'Q!#7z;=!#7z:=!#7z+!#7uO5w!{e:5w!{e+5w!{e%71!{eL71!s_&!{e=72!{e072!vD/2!{e@5w!{eG72!{eJ7!%MA3S73O1S74!{e474!{e374!ty273!{e2!uC0!{e775!{e>75!{eA75!{eJ!u\,!{eP!w2%!{e3g01D[S76!yL$0!#AW3Q10f0f1!#@}6!#@x%77!tm30!tm,!{p'!{I$Q70fc!za&0Q6@f8!#R^$dO3!};$!s:$9!|y&8!sy$!#9^6h!#9^8!za%3S79O2S7:!|f+0Q5xf:!z}%3O2i2?2Y'!u2$?g01E8S7;!t36g!t3+S7<Q!su,Q78Q5xf9!sv$S7=O3g01ESQ!sK$Q7;Q5}Q79Q!#:d'!tE$4O3!s5$0Q7=O2O4fef0O6!tR$>f0O1!~F;i2@1bn0112@010401!s$%f2f1!#im$!v=7b!v=96\!#3w2`!#`\-Q6[O3Q6\!vC%e!tZ7A2bs!s2$A!s+$8!tS$2!y0+1!#cX$<12@f0f3f2O3!uN$:!s+$2!t{05g!tl36!tl3W!tl18O3Q66!tl;5!s+$!y}%QQ5|Q!#vt$!s4%v!#tK$7>Q!#oL2sQ65O3Q7>Q!#nU'!{o+!{=3fX!{<-5!{<-fXfW!{;'fYfX!{3'fZ!{$0!t[+5vO3S7!#u&,\!ww07>!v1&1Xf\f[O2!v730f[!#AK'?Q!z{+!sx/[!sx&S7@O2S7A!s~3[fZ!s~+S7B!t%+ZfZ!{6%mQ7AQ7BQ7;Q7?Q7@!#C#%5vO2!#nK$FGg01FgS7Cg01GSg01H?!s@%Hh!s-%IQQ11!#5G+g01J2S7D!sC%J[g01K:S7EO1O2O3Q!s?$Q7EO2!tO$KY!sX$LEQ7CO1!s9$Le!s2$g01MEQ11f!sz%Mc!wY$g01NAg01NeS7F!s8'OPS7Gg01OoS7HQ7Hg01POS7Ig01PoS7JQ!sQ&Q7GQ!sG$Q!sB$QSS7K!tu%R>!u:$;O2S7Lg01RaS7Mg01SHS7N!sA$!~,$g01SkS7OO7Q18Q7H!tL$TK!t-7Q!tE9Q!t@$Q7LQ7MQ!t%&AO2O4Q7OO7O6O8g01To!sa,I!ut$UQf0f2Q6y!yt%g01VCf0f!yB$SO3dg01Vo!ss%f1O3O4i2B4__ff!}I$Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!z&$E!so$!yv$0Q!$YH$!s3$!ty$3Q6o!#9L-pB112Ef0f\fWO2i2F7__arith!t#$F!#5h+fZO2O4fY!#5gG!~E&!#5h'20101f0f5f2f3O4!s\$6!s+$@!}%$m!$B^%7P!{G&QQ5FO3S7QO2e!sN$4!sN&!$@@%!sK$PQ5EO3!}D&PQ7!$?N$!#|L$oQ1pfR!}b%@!s2&!$OF6!sI&!$Bx+!$Vs'Q5!$^H0!$OF&RO1O1S7!$q|%7R!$E_'Z!$E_'f!%Gu+fQ5\Q1}f!&#e5<!s>'1S7SO1Q1p!s4$!$EJ37SO1S7!$g%%7T!$OF9!so$!v9&!sr'!$OF4U!$EC0X!ub&O!$E@+fUO1!$ORQm!$BR$!w\&TQ1q!$=u$!~m$WNQ10Q1q!$+Z$S7U!s5$!#Fz$6!$2@7!#?|,!v'0!xA$1!xA-1!xA91!xA41!xA+o!xA81!wK%!$CM%7V!xA+h!xA,2!xA/mQ1}f3!xA:3!st%W!xA%3!xA8WO1S7!$CT%7X!xA:3!xA33!xA74!xA1]!xA64!xAP!#h[&012?!wp,!$,=5Q7!$,>,O3f7f2O!#41$4fUf0fSO7!#30$i2G3HG!s3%G!#?t,000!#?t$!#G2$!~G$G!s+$3i2H3Htl!sY$H!#3Z$!s_'11!s_5!t4%I3_H!#45$I!t4+!sS<J3_H!#=3$J!sSEK3_H!uQ%K!sSEL3_H!s3%L!sSEM2_!uV%M!sREN2Hf!s2$N!sR=i2O2E!sL%OQ1>!|N33!|N-3!|N93!|N43!|N'!yy%6!yy-!|Z4!{d&!${%%7Y!$lQ05Q!$lQ/!&PY,fQ1gQ1}!&Om,!|d15!s~%!${9$!s4$!|d5ZO1S7!&:A%7[!|d:5!|d35!|d76!|d+!$J$%2?!$T'Qeg01Wlf5f4f2O3!#G1$4i2P2HB!s2$P!s+$?i2Q1Y!s1$Qi2R1!x$%Ri2S2d!#I;$Si2T5CSAFE!s5$To").
Qed.

(** * The stage premises (the P_ variables) and posts (the Q_ variables) G6 proposes, case by case (D6A/DeflChainA's
    Section Chain). Each is
    what U's walk of the same C stage asked or handed on; memory facts (the record's cells, the shadow) stay the
    groups' Section hypotheses. The stage cases whose premise is not listed take True. *)
Section Props.
Variables (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation G := (ds_gzhead ds).

(* D_INIT, status 42, wrap <> 0: the zlib header (U: Defl6w_2.hdr_blk_w, FlushPend6u.call_fp, Defl6u_3.fpret2_blk) *)
Definition P_INIT1A (X : deflate_state) : Prop :=
  ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
  /\ 0 <= ds_strstart X < 2 ^ 31 /\ ds_pending X = 0 /\ 0 <= cs_adler (ds_strm X) < 2 ^ 32
  /\ 2 <= PBL /\ fp_pre6 PBL (hdr_stg X)
  /\ 0 <= ds_pending (flush_pending (hdr_stg X)) < 2 ^ 63 /\ ds_status (flush_pending (hdr_stg X)) = BUSY_STATE.

(* D_GZ, status 57, no record: the gzip header (U: Defl6w_4.gz_blk_w, call_fp, Defl6w_4.fpret3_blk) *)
Definition P_GZNA (X : deflate_state) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ ds_pending X = 0
  /\ 10 <= PBL /\ fp_pre6 PBL (gzip_s3_spec X)
  /\ 0 <= ds_pending (flush_pending (gzip_s3_spec X)) < 2 ^ 63
  /\ ds_status (flush_pending (gzip_s3_spec X)) = BUSY_STATE.

(* D_GZ, status 57, a record (U: Defl6x_T.PG, and the pending buffer's facts Defl6x_2.SI for the post) *)
Definition P_GZRA (X : deflate_state) : Prop :=
  ds_gzhead X = G /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ ds_pending X = 0 /\ 12 <= PBL
  /\ Defl6x_2.SI ds X (ds_pending X).

(* EXTRA's body (D_EXB) / NAME / COMMENT / HCRC (U: Defl6x_T.PE / PN / PC / PH without the record's cells) *)
Definition P_EXA (X : deflate_state) : Prop :=
  Defl6x_2.SI ds X (ds_pending X) /\ hext_okx gzh (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_NAMEA (X : deflate_state) : Prop :=
  Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_name gzh) (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_COMA (X : deflate_state) : Prop :=
  Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_comment gzh) (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_HCRCA (X : deflate_state) : Prop := Defl6x_2.SI ds X (ds_pending X) /\ ds_gzhead X = G.

(* the status tests (D_GZ <> 57, D_EX <> 69, D_HT): the loaded status decides the branch, so its range *)
Definition P_STA (X : deflate_state) : Prop := 0 <= ds_status X < 2 ^ 31.

(* the block test (D_BLK, D_BLKF) and the trailer *)
Definition P_BLKA (X : deflate_state) : Prop := bsafe_f CSAFE ds f X.
Definition P_TRLA (X : deflate_state) : Prop := trl_okA ds f X.

(* the posts: what a header walk hands on (U: the STEP posts of Defl6x_T's SE_ok / SN_ok / SC_ok) *)
Definition Q_HDRA (X X' : deflate_state) : Prop :=
  Defl6x_2.SI ds X' (ds_pending X') /\ ds_gzhead X' = ds_gzhead X /\ ds_gzindex X' = 0.
(* COMMENT keeps gzindex *)
Definition Q_COMA (X X' : deflate_state) : Prop := Defl6x_2.SI ds X' (ds_pending X') /\ ds_gzhead X' = ds_gzhead X.

End Props.

End FXG.
