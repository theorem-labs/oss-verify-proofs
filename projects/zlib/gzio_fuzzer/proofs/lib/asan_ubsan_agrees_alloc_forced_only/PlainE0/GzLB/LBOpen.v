(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBHandle LBCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBOpen () := KReplay.lz_vm "##EQI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd;8list_indI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz5GzLib6gzmode!tl/!tN$5Logic2eq!s@4!th,6option00C!thw:parse_modeK!tPC1!u49or!tjz7pm!tg$!t'r6GzDefs7GZ_READ!t+y8GZ_WRITE!t,y9GZ_APPENDK!{vA1C!wz77f_equal!sC86eq_indK!x[;1K!{';1!t[B2!}5<4andbC56Stdlib6ZArith6BinInt1Z3lebK!~6?2!sD=8positive!sKI1!sKG3!#43<bool!{uz<pm_set_level!vJ=su!vg>eqb!tjx;!tj&!#3NG2!tQx>!tQ&cloexec!u]~t_excl!t/x?!t/&strategy!#3Dx:Z_FILTERE!#5Ty>Z_HUFFMAN_ONLY!t3y5Z_RL!#6^y7Z_FIX!v=t!xS%=!xS&direct!#5/?3!y|~t_nonblock!#8U78!#8U$_r!#8s8or!#AdxOps6gz_arg00!#9y;2!#?p75Fals!#BC:4True!sy:!sB%!#;q89!s{$_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_END : forall X i, mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).

Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (hinv ibl).
Local Notation hb := (hb ibl).
Local Notation gz_reset_LS := (gz_reset_LS i_init2_of i_inflate_of i_reset_of i_end_of ibl vsnprintf I_BND).

(** gz_error with no new message, on any list around the message: the old one goes. *)
Lemma gz_error_none_LS : forall L R g err,
  (g_msg g <> None -> g_err g <> Z_MEM_ERROR) ->
  mspecLS LBUDGET (QIp (L ++ msgbl (g_msg g) ++ R)) (gz_error gops g err None)
    (fun g' s mo => QIp (L ++ R) s mo /\ hem g g').
Proof.
  intros L R g err S1. unfold gz_error. cbn [gbind gret gfree gmalloc LBHandle.gops gzops].
  eapply mspecLS_bind with (Q1 := fun g1 s mo => g1 = set_msg None g /\ QIp (L ++ R) s mo).
  { destruct (g_msg g) as [[p bs]|] eqn:Em.
    - rewrite (proj2 (Z.eqb_neq _ _) (S1 ltac:(congruence))). cbn [negb msgbl app].
      eapply mspecLS_seq with (R := QIp (L ++ R)); [apply g_free_mid_LS|].
      intros _. apply mspecLS_ret. intros s mo H. split; [reflexivity| exact H].
    - apply mspecLS_ret. intros s mo H. split; [destruct g; cbn in Em |- *; subst; reflexivity| exact H]. }
  intros g1. apply mspecLS_pure_l. intros ->. cbv beta zeta iota.
  apply mspecLS_ret. intros s mo H. split; [exact H|]. unfold hem. destruct g; reflexivity.
Qed.

(** ** gz_open *)
(** ** gz_open *)

(** A handle's mode after gz_open: read or write (append opens are write handles). *)
Definition rw_mode (md : Z) : Prop := md = GZ_READ \/ md = GZ_WRITE.

Lemma parse_mode_mode : forall m p pm, parse_mode m p = Some pm ->
  pm_mode pm = pm_mode p \/ pm_mode pm = GZ_READ \/ pm_mode pm = GZ_WRITE \/ pm_mode pm = GZ_APPEND.
Proof.
  ltac2:(KReplay.run1z (kr_t_LBOpen ()) [] "#&1Pp%1p%2p%3p%4p'2g0000S10g000PS11O1g000nQ11Q10Q!s6&1PS12Q12g002nS13g003HS14Q12!sF$3jS15f2f1O2g005JS16Q12f0O2S17O3g005lS18Q13Q11g006FS19f1O1Q19f2O1O3Q!sD'Q!s?%g007cS1:!s@89AS1;O3!s=3:`S1<O3O2O2O2pB1000i202pmpB1120i211p!s1$1S1=i221mpB0122Q!uR$!st$!uH%Q15g00<@!uu$f1O2Q!u<&<`!sI,2!s1,4!sh%f0f0f3i231oi241gn10112300021012400i251e!tC$5Q!vA%2O2S1>!s3&1O2f0O6!tX$2!vm$!uZ%2f3f2!tO$==S1?Q12f!tA%!v8-0!vk%5!vk4!s?$:!s;7!va0!s8$!v\-0120g00=YS1@!sL,4O!s,'!sw24!t474!t444!t4-S1Ag00>3S1B!sD,O2O3f3f0O6i261H!tV$6f0O1i272H0pB2127!s<%!tr%!s+$1!zm-Q1=!x?:>MQ11f4f3O3!xC/>mg00?KS1Cg00?hS1Dg00@FS1EQ!s%'g00@kS1Fg00APS1GO1O1S1HO1S1I!s2%JO1S1Kf5O2Q1Cf5Q1DQ1F!sf'F!s%$!s\&LO1S1M!s2%N!ug$2g00B5S1OQ1O!u'0O!s1'f0Q15f6g00BUS1Pg00D7S1Qf7Q1KO2f4O2S1RO2!sX-g00DTS1Sf7!tY$EQ!t:$1S1TO2S1U!su'E1S1VQ1:f4O2!sf0Q!sa+F!s%'!u&$!sk%WO2!sh$Q1VQ1;!scAJ!sY%X!sY/<!t>DE!s+'G!tB'YO1S1Z!s2%[!vR$FRS1\!vI3!so0!sl%IO1S1]!sn'^!tW&g00G4S1_!z4%!sh8E!x/-L!ut'O1S1`!sj,HXS1a!sjAFQ!tL,b!s`,J9S1cg00K^S1d!v/>!tT/H!tT/e!vq+cg00M?S1f!smA!v0%Y!sh,g!sh0NdS1h!shDF!t`-!{9&i!sv'j!s,%k!s}0P@S1l!x_A!s^&m!v;,Q^S1ng00SAS1o!t7$!tgGFQ!tZ'!sw%p!sw,S_S1q!xZDZ!s`'r!u9+n!sE$!tO-5f6f4O2n010!s#$20000!s4>1!s4~!s4b!#9n%3O2!#7`6!#9D'AO2pB1126f0!#6S0f5Q1PQ1Qf6!#47$3!v@%>O3f5Q1Rf3f0!t#23!t#$Q1R!#983!s@$:!s;7!#98/!s8$!#:F'!u'6!t`&8!t`%5O!#?E%A!sQ05!uV%6!tT45!tT75!tT45!tT-S1sO2!v8&!t'-!tV&9!tV%6!tV%g00UDS1t!sP&7O!#:X$!t:&f0Q19f8!tc0f0!t^1f0!tY-f0!tT-uO2i281zpB0128Q!#=M-!t6$!s,$!uP27!ue77!ue&S1v!s;2<O3S1w!t=%xQ!#=N'7!#=N$!vp&!#=S$91E!tW$!#?@%sg00UbS1y!sx,6!tJ&S1z!tM06!w446!w4+S1{!sR5!uO/zQ1{O2S1|O2S1}Q1zp,9vsnprintff:O1Q10g00V>O!#C>$!#>r$O1!#D]$S1~g00W\S2!x=-8!t2%9O1O3S21!tN08!u:'22!s>5!u:08!u:,2!s'$4Q1@Q22Q23f1O3O3i2:2H1pB212:!vX$7Q1{Q1yQ1vQ1w!wg5!y?+xO2S25Q1v!ua0;O1Q1~Q!u?/9!s]%:!u?%6!sy09!u?+7!s>5;O3S2!s;3<O3S29O2S2:O2S2;Q20Q27Q2:!uN$8Q29!uN%O3!#C;,:Q1w!tu:26Q!sk/20!sk=f0O!#D+$7!s0+!y}$n20!#55'11000!s'$!s`$3!#Db$!u:$4!#>r66Q1T!#8+$5Q!#AI$3!#9f56Q!#A2&!sL%;!sL;X!sL/<!sL;[O2Q!#@Q86Q!#@7&5Q1_f3!#:V56Q!#?n&5Q1a!sI;b!sI+cQ1d!tW;e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+nQ!#=x&!sQ:p!sQ+q!u\;r!st/D!st05f5f3!#=E~!#=E~Q1>O3Q1U!uh$!#J;?8!zt&6O2S2<!vB49!zw$S2=!sR,;f6!w669!zz+!sL%<!sL;!zz=9!zz+8Q1_f6!wy69!zz+8Q1a!sI;b!sI+!zz$!tW:e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!zz,!sQ:p!sQ+q!u\;r!st/D!st05f8f6!zz~!zz~!#E3'5!#>Y$}!#Dp97!zv&5!uh%!sY$4O2S2>O3f7Q2<f5!#Ds3!#B?%2<!#;G$sO2!#>S5!s~&7!#D/&|Q25!#C+-7!sL/8!sL'!#Bx$:!s+$!#Bt/:!sF%u!#Xj%8!#<H,:!#>]'!tU-:!#<=%?!s:1!#>R,:!#>N'@O2Q1@Q2?Q2@!#B4&:O2O3!#B2$8!#B2$!#B,-xQ1y!#>{$Q18Q21Q2!vR$AQ22!#<M/<O!#>D3:!un$f;!#>D$B!vX0!sB$!u,$C!s>5!#@]/!s8$!u5&DO2S2E!u8$CQ2D!#=H$!#@W/23!t~$8Q29!t~$6Q2;O2S2FQ28!t~0=!t~5;!t~%!xZ$S2G!tf0;!t~+H!s>5;O3S2I!s;2<O3S2JO2S2KO2S2LQ20Q2HQ2K!u5$IQ2J!#@D729!tu:2GQ!sk/20!sk=!#@Dv8!#?v'!|V%;!|V'!sL3X!sL/<!sL;!#7z<8!#7z'7Q1_f5!#4y58!#7z'7Q1a!sI;b!sI+cQ1d!tW;e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!#7z+!sQ:p!sQ+q!u\;r!st/D!st05f7f5!#7z~!#7zpQ2>O3Q2=!uZ$!#?h?:!z@&8O2S2M!v44;!zC$S2N!sR,<f8!w$6;!zF?;!zF+:Q1_f8!wE6;!zF+:Q1a!sI;b!sI+!zF$!tW:e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!zF,!sQ:p!sQ+q!u\;r!st/D!st05f:f8!zF~!zFs!#>Y$7O2O3Q2A!#?49!#=f$;!sM$!#?4&6O2S2OO3f9Q2Mf7!#?43!#>G%2M!#SU'!#Ty4!s~'9!#>f%24Q2Ff!#Sb3!sL&:!#?40;!s+$!#?4/<!#?4<;!#=4'!tU-;!#;,%P!s:1;O3S2Q!s7-<O3S2RO2S2SO2Q20Q2PQ2SQ1@Q2QQ2R!#?C&;!#?C$!#?E$:!#?E32;Q1y!#=c$Q18Q2BQ2EO2S2TQ2C!#;N/>O!#=E3<!v#$f=!#=E$U!vi0!sB$!u>$V!s>5!#?E/!s8$!#?E%WO2S2X!u:$VQ2W!#?E6D!t~$IQ2J!t~$GQ2LO2S2YQ2I!t~0?!t~5=!t~%>!t~%Z!tf0=!t~+[!s>5!wB$\!s;2!wF$]O2S2^O2S2_!wI$[Q2^!u5$\Q2]!#?E8J!tu:2ZQ!sk/20!sk=!#?Ev:!#>w'!{A%<!|g'!sL3!#7W<:!#7W'9Q1_!#aa$!sI5`!sI+a!sI;b!sI+cQ1d!tW;e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!#7W+!sQ:p!sQ+q!u\;r!st/D!st05f9f7!#7W~!#7WbQ2OO3Q2N!uL$!#>i?<!yd&:O2S2`!u~4=!yg$S2a!yj:=!yj+<Q1_f:!vi6=!yj+<Q1a!sI;b!sI+!yj$:!w}6=!yj+!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!yj,!sQ:p!sQ+q!u\;r!st/D!st05f!wK$!yj~!yjc!#=Z$9!#>5$T!#>59;!yf&9!#>5,8O2S2bO3f;Q2`f9!#>53!#=H%2`!#=g$;O2!#RQ4!#5L&;!#>5&EQ2Yf!#QS3!sL&<!#>50<!s+$!#>5/>!#>5<<!#;|'!tU-<!#9u%c!s:1;O3S2d!s7-<O3S2eO2S2f!#>5%cQ2f!s/$dQ2e!#>5&<!#>5-<!#>54LQ1y!#<S$Q18Q2UQ2XO2S2gQ2V!#:>/@O!#<53>!v#$f?!#<5$h!vi0!sB$!u>$i!s>5!#>5/!s8$!#>5%jO2S2kQ1@Q2iQ2j!#>56W!t~$\Q2]!t~$ZQ2_O2Q2\!t{0A!t{5?!t{%@!t{%l!tc0?!t{+m!s>5!w?$n!s;2!wC$oO2S2pO2S2q!w=$mQ2p!u2$nQ2o!#>28]!tu:2lQ!sk/20!sk=!#>2v<!#=d><!#6x';Q1_f9!#3w5<!#6x';Q1a!sI;b!sI+cQ1d!}o'!sL3e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!#6x+!sQ:p!sQ+q!u\;r!st/D!st05f;f9!#6x~!#6xTQ2bO3Q2a!u>$!#=V=!y08?!y0$S2rQ15f>Q1_f<!v26?!y3+>Q1a!sI;b!sI+!y3$<!wF6?!y3+!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!y3,!sQ:p!sQ+q!u\;r!st/D!st05f>f<!y3~!y3W!#<D$;O2S2sO3Q2g!#<z7!y2'!sS$:O2S2tO3Q1?!sH54!s--p-0f0g00X6S2ug00XS!$Fz/!s#$pB0125g00XoQ2sf0O6Q!sR$YKQ2gf0O2!#5o,!#55=>!#4p'=Q1_f;!wb6>!zc+=Q1a!sI;b!sI+!zc$;!xv6>!zc+!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!zc,!sQ:p!sQ+q!u\;r!st/D!st05f=f;!zc~!zcHQ!yv$2r!u0$!#K:?@Q1_f>!u\6A!x]$S2v!sL&a!sL;!x`&@!x`&>!vs6A!x`+!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!x`,!sQ:p!sQ+q!u\;r!st/D!st05f@f>!x`~!x`I!#3b$=!$?Z&2hQ2k!$?G;?Q1_f=!u`%!s^$<O2S2wO3!s@%>O1f=!#J93!#[Z$!yF'1O3!#E/$!#F:3!sI$?!sI'k!t\$lQ2q!$=e0?!sQ+@!sQ&!$=V'AO!$=V5B!#JC2!$<x-!sX$!s,$!u&2!s?$:!s;7;O3S2x!s;2<O3S2yO2O2S2z!$<x+AO!$<x'@!#J>4qQ!$<n-@!t@&S2!$<B0@O!#IM2@O!#IM+|!sR5!uE-2{Q2|O2S2}O2S2~Q2{!#GK/DO!#IB3B!sh%CO1O3S30!t+0B!tp'31!s>5!tp0B!tp,32O2S33Q1@Q31Q32!#K?6|Q1yQ2xQ2y!w55!x/'2zO2S34Q2x!u90E!u95C!s]%D!u9%5!sy0C!u9+6!s>5;O3S37!s;2<O3S38O2S39O2S3:Q20Q36Q39!uH$7Q38!#KU8y!tu:35Q!sk/20!sk=!#KUv@!#<{'?Q1a!~%'!sI3b!sI+cQ1d!~{$!sL6e!sL/f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!#7A+!sQ:p!sQ+q!u\;r!st/D!st05f?f=!#7A~!#7A8Q2wO3Q2v!tz$!#<m?BQ1af@!uN6C!x+$S3;!sL&!x/$@!vB6C!x/+!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!x/,!sQ:p!sQ+q!u_;r!st/D!st05fBf@!x/~!x/;!#;\$?!#_F$~!#<49AQ1af?!#<4,>O2S3<O3!s@%@O1f?!#<43!#;>&a!#;>'2qO2!#8M5Q1afA!sI'}Q34!#<+-A!sI+B!#<+2CO!#<+5D!#<+>!#6h%C!sJ$3:!#;>+C!#;>+B!#;>4zQ1y!#8[$Q18Q30Q33O2S3=Q31!#63/FO!#8&3D!t@%E!#8&$>!ut0!sB$:O3S3?!s>5!#:=/!s8$!#:=%@O2S3AQ1@Q3?Q3@!#:=532!t~$7Q38!t~$5Q3:O2S3BQ37!t~0G!t~5E!t~%F!t~%!$7l0E!t~+D!s>5;O3S3E!s;2<O3S3FO2S3GO2S3HQ20Q3DQ3G!u5$EQ3F!#:&738!tu:3CQ!sk/20!sk=!#:&vB!#9_'A!#4V%?!~i6B!#4V'!sL%f!sL;g!sL/h!sL;k!sL/l!sL;m!sL+!#4V+!sQ:p!sQ+q!~2'!sI3r!st/D!st05fAf?!#4V~!#4V&Q3<O3Q3;!tl$!#9Q?D!wS&BO2S3I!uF4E!wV$S3J!sR,ffB!v:6E!wY+!sL%h!sL;k!sL/l!sL;m!sL+!wY,!sQ:p!sQ+qfB!wY6E!wY+D!wY/!st&5fDfB!wY~!wY,!#8K$AO2O3Q3=!#8{9C!wU&A!tl%!sY$@O2S3KO3fCQ3IfA!#8z3!#84%3I!#Ga'!#I#4!#~8&C!#pu%33Q3Bf!#Gn3!sL&D!#qC0!#4?%!#8|2F!#8|>!#5b%E!t<%H!#8|+E!#8|+D!#8|33:Q1y!#7B$Q18Q3>Q3AO2S3LQ3?!#5,/HO!#6|3F!t@%G!#6|$M!uz0!sB$:O3S3N!s>5!#8|/!s8$!#8|%OO2S3PQ1@Q3NQ3O!#8|6@!t~$EQ3F!t~$CQ3HO2S3QQ3E!t~0I!t~5G!t~%H!t~%R!tf0G!t~+S!s>5;O3S3T!s;2<O3S3UO2S3VO2S3WQ20Q3SQ3V!u5$TQ3U!#8|8F!tu:3RQ!sk/20!sk=!#8|vD!#8V'!{x%f!{x'!sL3g!sL/h!sL;k!sL/l!sL;m!sL+!#3{+!sQ:p!sQ+q!#UN$!sI5r!st/D!st05fCfA!#3{xQ3KO3Q3J!#8HDF!vw&DO2S3X!u84G!vz$S3Y!sR,h!~w$!sO6!v}&!sL%l!sL;m!sL+!v},!sQ:p!sQ+qfD!v}6G!v}+F!v}/!st&5fFfD!v}z!#79$C!#7l$L!#7l9E!vy&C!#7l,BO2S3ZO3fEQ3XfC!#7l3!#7#%3X!#H-%O2!#FV4!$6X&E!#7l&AQ3Qf!#EX3!sL&F!#7l2GO!#7l5H!#7l>!#4R%G!t<%W!#7l+G!#7l+F!#7l4HQ1y!#62$Q18Q3MQ3PO2S3[Q3N!#3u/JO!#5l3H!t@%I!#5l$\!uz0!sB$:O3S3]!s>5!#7l/!s8$!#7l%^O2S3_Q1@Q3]Q3^!#7l6O!t~$TQ3U!t~$RQ3WO2S3`Q3T!t~0K!t~5I!t~%J!t~%a!tf0I!t~+b!s>5;O3S3c!s;2<O3S3dO2S3eO2S3fQ20Q3bQ3e!u5$cQ3d!#7l8U!tu:3aQ!sk/20!sk=!#7lvF!#7F'!{x%h!{x'!sL3k!sL/l!sL;m!sL+!#3G+!sQ:p!sQ+q!#QV$!sI5r!st/D!st05fEfC!#3GjQ3ZO3Q3Y!#78DH!vC&FO2S3g!u&4I!vF$S3h!sR,l!~C$!sO6!vI&H!vI/!sQ:p!sQ+qfF!vI6I!vI+H!vI/!st&5fHfF!vIl!#6%$E!#6\$[!#6\9G!vE&E!#6\,DO2S3iO3fGQ3gfE!#6\3!#5o%3g!#Ef%O2!#D64!$Eh&G!#6\&PQ3`f!#C83!sL&H!#6\2!}w$!#6\2J!#6\>!#3B%!#I-$3f!#6\+I!#6\+H!#6\4WQ1y!#4z$Q18Q3\Q3_O2S3jQ3!$5+0LO!#4\3J!t@%K!#4\$k!uz0!sB$:O3S3l!s>5!#6\/!s8$!#6\%mO2S3nQ1@Q3lQ3m!#6\6^!t~$cQ3d!t~$aQ3fO2S3oQ3c!t~0M!t~5K!t~%L!t~%p!tf0K!t~+q!s>5;O3S3r!s;2<O3S3sO2S3tO2S3uQ20Q3qQ3t!u5$rQ3s!#6\8d!tu:3pQ!sk/20!sk=!#6\vH!#66'!{x%l!{x'!sL3m!sL+!~k,!sQ:p!sQ+q!#Nh$!sI5r!st/D!st05fGfE!~k]Q3iO3Q3h!#6$DJ!ug&HO2S3v!tt4K!uj$S3w!sR&!um,H!um6K!um+JQ1qfH!um6K!um+J!um/!st&5fJfH!um^!#4q$G!#5L$j!#5L9I!ui&G!#5L,FO2S3xO3fIQ3vfG!#5L3!#4_%3v!#CF%!#5L1!#BJ$!s~&I!#5L&_Q3of!#@p3!sL&J!#5L2!|g$!#5L2L!#5L>!~2&K!t<%u!#5L+K!#5L+J!#5L4fQ1y!#3j$Q18Q3kQ3nO2S3yQ3l!}U0NO!#3L3L!t@%M!#3L$!%:O0!sB$:O3S3{!s>5!#5L/!s8$!#5L%|O2S3}Q1@Q3{Q3|!#5L6m!t~$rQ3s!t~$pQ3uO2S3~Q3r!t~0O!t~5M!t~%N!t~$4!#},0M!t~'41!s>5;O3S42!s;2<O3S43O2S44O2S45Q20Q41Q44Q1@Q42Q43!#5L8s!tu:40Q!sk/20!sk=!#5LvJ!#4~'I!~7/G!~76J!~7+IQ1q!#Kz$!sI5r!st/D!st05fIfG!~7OQ3xO3Q3w!#4pDL!u3/JO2S46!tk4M!u6$S47!sW&qfJ!u96M!u9+L!u9/J!u9'LfJ!u9P!#3a$I!#4<$y!#4<9K!u5/I!#4A,HO2S48O3fKQ46fI!#4A3!#3T%4!%I4$3f!#4A1!#@/$!t'/K!#4F&nQ3~f!#>Z3!sQ/L!#4K2!{f$!#4K2N!#4K>!}1&!$nM$45!#4K+M!#4K+L!#4K4u!~K${Q3|!~K$zQ3}O2S49Q3!$0R0PO!~K4N!t@%O!~K%:!v+0!sB$!~K$;!s>5!#4K/!s8$!#4K$4<O2S4=!~<$;Q4<!#4K6|Q1y!}m%Q18!~0%O2S4>Q4!%-A0Q!t~5!~g$9fP!t~%!#v{0O!t~+@!s>5;O3S4A!s;2<O3S4BO2S4CO2S4DQ20Q4@Q4C!u5$AQ4B!#4K743!tu:4?Q!sk/20!sk=!#4KvL!#3x'KQ1q!#I>$!sI5r!sI+!}e,!|R&5fKfI!}eAQ48O3Q47!#3jDNQ1qfL!tR6O!tR$S4E!sL&!tU,L!tU'NfL!tUB!~N%K!{|$49!#3-9MQ1q!#=o$!sV&JO2S4FO3!s@%LO1fK!#3&3!~8'!u3%!#>e$!#3-1L!sI+M!sI'}Q4>f!#<43Q1q!~P$!~v/Q1q!|~$1S4G!~~5P!~~<4G!}`+!t[,4G!$>914G!}R/4G!}N&O2!#3S+O!#3S+N!#3S345!}S$;Q4<!}S$:Q4=O2S4HQ4;!{\0R!}S5P!}S%Q!}S%I!vQ0P!}S+J!s>5!#3S/PO!#3S+KO2S4L!}D$JQ4K!#3S54<!t~$AQ4B!t~$?Q4DO2S4MQ4A!t~0S!t~5!}o$9fR!t~%!#qR0Q!t~+O!s>5;O3S4P!s;2<O3S4QO2S4RO2S4S!~]$OQ4R!u5$PQ4Q!#3S8B!tu:4NQ!sk/20!sk=!#3SvN!#30'M!}Y/K!}Y'MfK!}Y3Q4FO3Q4E!~zEP!sy/NO2S4!%SH%PfN!s|4!}q%M!~I%H!~I:O!sx/M!#>Q,LO2S4UO3fOQ4TfM!~M4!}_&4T!#<c%!~I2!#;g$!t'/O!#=~%4=Q4Mf!#::3!sQ/P!#>Q2!y?$!~Q3R!#>Q>!zb&!|b$Q4S!}|,Q!}|,P!}|%S4V!~#/D!|#$JQ4K!|#$IQ4LO2Q4!%#V0T!{|5!~7$9fS!#3o0!s?'!{y$W!s>5!}y0RO!}y,XO2!{g$WQ4X!}v7K!tu$PQ4Q!tu$NQ4SO2Q4P!tu0U!tu5!|7$9f!w}$S4Y!t`0S!tx+Z!s>5!}s$[!s;2!}s$\O2S4]O2S4^!|}$ZQ4]!u2$[Q4\!}s9Q!tu:4YQ!sk/20!sk=!}s;S4_!}vR5fOfMO2Q!{U%fN!{T&4>!#7p'!zp%4?Q!yA1!t7Fi2;1bn0112;01020101f1O!%bS$;!sI%!sD~!sD~!sD~!sD~!sD=!s+$!&$j%i2<2I!&%@$<!s+$2i2=1c!s1$=f0O5!s;%o").
Qed.

Lemma gz_open_LS : forall Y path fd mode, ybound Y -> zlen path <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gz_open gops path fd mode) (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo).
Proof.
  intros Y path fd mode YB PL. pose proof (zlen_nonneg path) as PL0.
  assert (HN : forall s mo, QIp Y s mo -> exists md, rw_mode md /\ hinv Y md None s mo)
    by (intros s mo H; exists GZ_READ; split; [left; reflexivity|];
        apply hinv_intro; [exact H| exact YB| intros g E; discriminate E]).
  unfold gz_open. cbn [gbind gret gmalloc gfree LBHandle.gops gzops].
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; unfold GZ_STATE_SIZE; lia|]. intros s mo H. split; [exact H|].
    apply (room_of [] Y); [cbn; lia| constructor| unfold szsumG; cbn; lia| exact YB| unfold GZ_STATE_SIZE; lia]. }
  intros [p|]; cbn [optz app]; [| apply mspecLS_ret; exact HN].
  assert (HF : mspecLS LBUDGET (QIp ((p, GZ_STATE_SIZE) :: Y)) (mbind (g_free (Some p)) (fun _ => mret None))
                 (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo))
    by (eapply mspecLS_seq; [apply g_free_LS| intros _; apply mspecLS_ret; exact HN]).
  destruct (parse_mode mode mode0) as [pm|] eqn:Hp; [| exact HF].
  destruct (pm_mode pm =? GZ_NONE) eqn:EN; [exact HF|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end; [exact HF|].
  match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end; [exact HF|].
  cbv zeta.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
    apply (room_of [(p, GZ_STATE_SIZE)] Y); [cbn; lia| repeat constructor; unfold GZ_STATE_SIZE; cbn; lia|
      unfold szsumG, GZ_STATE_SIZE; cbn; lia| exact YB| lia]. }
  intros [q|]; cbn [optz app]; [| exact HF].
  set (L0 := (q, zlen path + 1) :: (p, GZ_STATE_SIZE) :: Y).
  eapply mspecLS_bind with (Q1 := fun _ => QIp L0).
  { (* zlib 1.4: a caller's fd takes O_NONBLOCK / FD_CLOEXEC by fcntl *)
    cbn [gbind gret gsys_fcntl LBHandle.gops gzops].
    destruct (fd =? -1); [apply c_open_LS|].
    eapply mspecLS_seq with (R := QIp L0).
    { destruct (pm_nonblock pm); [| apply mspecLS_ret; intros s mo H; exact H].
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros fl.
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros ?. apply mspecLS_ret. intros s mo H. exact H. }
    intros _. eapply mspecLS_seq with (R := QIp L0).
    { destruct (pm_cloexec pm); [| apply mspecLS_ret; intros s mo H; exact H].
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros fd0.
      eapply mspecLS_bind; [apply g_sys_fcntl_LS|]. intros ?. apply mspecLS_ret. intros s mo H. exact H. }
    intros _. apply mspecLS_ret. intros s mo H. exact H. }
  intros [fd'|e]; cbv beta iota.
  2: { eapply mspecLS_seq; [apply g_free_LS|]. intros _. exact HF. }
  set (g0 := mkGz p (mkX 0 0 0) (pm_mode pm) fd' (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None [])
               (if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm) 0 LOOK 0 0 0 0 (pm_level pm)
               (pm_strategy pm) 0 0 0 Z_OK
               None (mkStrm (SrcIn 0) 0 0 0 ZNone) : G).
  assert (H0 : forall md g s mo, hb g = hb g0 -> g_mode g = md -> g_msg g = None -> g_size g = 0 -> g_want g = 8192 ->
                 b_ptr (g_out g) = None -> s_z (g_strm g) = ZNone -> g_path g = (q, path) -> QIp L0 s mo ->
                 hinv Y md (Some g) s mo).
  { intros md g s mo HB EM EG EZ EW EO ET EP H. apply hinv_some; [rewrite HB; exact H| exact YB|].
    unfold hshape. rewrite EM, EG, EZ, EW, EO, ET, EP. cbn [snd].
    split; [reflexivity|]. split; [intros C; exfalso; apply C; reflexivity|]. split; [intros _; reflexivity|]. split; [lia|].
    split; [left; reflexivity|]. split; [intros _ _; split; reflexivity|]. split; [exact PL|].
    intros p0 bs E; discriminate E. }
  eapply mspecLS_bind with (Q1 := fun g1 s mo => exists md, rw_mode md /\ hinv Y md (Some g1) s mo).
  { destruct (pm_mode pm =? GZ_APPEND) eqn:EA.
    - eapply mspecLS_seq; [apply c_lseek_LS|]. intros _. apply mspecLS_ret. intros s mo H. exists GZ_WRITE.
      split; [right; reflexivity|]. apply H0; reflexivity || exact H.
    - apply mspecLS_ret. intros s mo H. exists (pm_mode pm). split.
      + apply Z.eqb_neq in EN, EA. unfold rw_mode.
        destruct (parse_mode_mode _ _ _ Hp) as [E|[E|[E|E]]]; [contradiction| left; exact E| right; exact E| contradiction].
      + apply H0; reflexivity || exact H. }
  intros g1. apply mspecLS_exI. intros md. apply mspecLS_pure_l. intros RW.
  eapply mspecLS_bind with (Q1 := fun g2 => hinv Y md (Some g2)).
  { destruct (g_mode g1 =? GZ_READ).
    - eapply mspecLS_bind; [apply frame_hinv; intros X; apply c_lseek_LS|]. intros r.
      apply mspecLS_ret. intros s mo H. hinv_conv H.
    - apply mspecLS_ret. intros s mo H. exact H. }
  intros g2. eapply mspecLS_bind; [apply gz_reset_LS|]. intros g3.
  apply mspecLS_ret. intros s mo H. exists md. split; [exact RW| exact H].
Qed.

Lemma gzopen_LS : forall Y path mode, ybound Y -> zlen path <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen gops path mode) (fun r s mo => exists md, rw_mode md /\ hinv Y md r s mo).
Proof. intros Y path mode YB PL. unfold gzopen. apply gz_open_LS; assumption. Qed.

(** ** gzclose_r *)

Lemma gzclose_r_LS : forall Y g,
  mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gzclose_r gops (Some g)) (fun _ => QIp Y).
Proof.
  intros Y g. apply hinv_pure. intros YB SH. specialize (SH g eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7). cbn [LBHandle.hbo].
  unfold gzclose_r. cbn [gbind gret gfree gi_end LBHandle.gops gzops].
  replace (g_mode g =? GZ_READ) with true by (rewrite EM; reflexivity). cbn [negb].
  eapply mspecLS_bind with (Q1 := fun _ => QIp (msgbl (g_msg g) ++ hpost g ++ Y)).
  { rewrite hb_app. unfold LBHandle.hpre, bufbl.
    destruct (g_size g =? 0) eqn:Z0; cbn [negb].
    - apply Z.eqb_eq in Z0. rewrite (S2 Z0). apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_seq with (R := QIp ((gbufz (g_out g) (outsz g) ++ gbufz (g_in g) (insz g))
                                         ++ msgbl (g_msg g) ++ hpost g ++ Y)).
      + destruct (s_z (g_strm g)) as [|d|is]; [apply mspecLS_munr| apply mspecLS_munr|].
        change (LBHandle.zbl ibl (ZInf is)) with (ibl is).
        rewrite <- (app_assoc (ibl is)). eapply mspecLS_seq; [apply I_END|]. intros _. apply mspecLS_ret. intros s mo H. exact H.
      + intros _. unfold gbufz. destruct (b_ptr (g_out g)) as [o|]; cbn [app].
        * eapply mspecLS_seq; [apply g_free_LS|]. intros _.
          destruct (b_ptr (g_in g)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS].
        * eapply mspecLS_seq; [apply g_free_none_LS|]. intros _.
          destruct (b_ptr (g_in g)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _. cbv zeta.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (gz_error_none_LS [] (hpost g ++ Y) g Z_OK S1)|]. intros s mo H. exact H. }
  intros g1. apply mspecLS_pure. intros HE. rewrite HE. cbn [g_path g_self g_fd set_msg set_err set_x].
  unfold hpost. cbn [app].
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  eapply mspecLS_bind; [apply c_close_LS|]. intros rc.
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** gzclose_w *)

Variable gfuel : nat.
Hypothesis HSEEK : forall Y g, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_seek_pending gops gfuel g)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).
Hypothesis HCOMP : forall Y g flush, mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_comp gops gfuel g flush)
  (fun r => hinv Y GZ_WRITE (Some (fst r))).

Lemma gzclose_w_LS : forall Y g,
  mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gzclose_w gops gfuel (Some g)) (fun _ => QIp Y).
Proof.
  intros Y g. apply hinv_pure. intros YB0 SH0. pose proof (SH0 g eq_refl) as (EM0 & _).
  apply mspecLS_pre with (P := hinv Y GZ_WRITE (Some g));
    [| intros s mo H; apply hinv_intro; [exact H| exact YB0| exact SH0]].
  unfold gzclose_w. cbn [gbind gret gfree gd_end LBHandle.gops gzops].
  replace (g_mode g =? GZ_WRITE) with true by (rewrite EM0; reflexivity). cbn [negb].
  eapply mspecLS_bind; [apply HSEEK|]. intros [g1 r1]. cbv beta iota zeta. cbn [fst].
  eapply mspecLS_bind; [apply HCOMP|]. intros [g2 r2]. cbv beta iota zeta. cbn [fst].
  apply hinv_pure. intros YB SH. specialize (SH g2 eq_refl).
  pose proof SH as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7). cbn [LBHandle.hbo].
  eapply mspecLS_bind with (Q1 := fun _ => QIp (msgbl (g_msg g2) ++ hpost g2 ++ Y)).
  { rewrite hb_app. unfold LBHandle.hpre, bufbl.
    destruct (g_size g2 =? 0) eqn:Z0; cbn [negb].
    - apply Z.eqb_eq in Z0. rewrite (S2 Z0). apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_seq with (R := QIp (gbufz (g_in g2) (insz g2) ++ msgbl (g_msg g2) ++ hpost g2 ++ Y)).
      + destruct (g_direct g2 =? 0) eqn:ED.
        * eapply mspecLS_seq with (R := QIp ((gbufz (g_out g2) (outsz g2) ++ gbufz (g_in g2) (insz g2))
                                             ++ msgbl (g_msg g2) ++ hpost g2 ++ Y)).
          -- destruct (s_z (g_strm g2)) as [|d|is]; [apply mspecLS_munr| | apply mspecLS_munr].
             eapply mspecLS_seq; [apply gm_d_end_LS|]. intros _. apply mspecLS_ret. intros s mo H. exact H.
          -- intros _. unfold gbufz at 1. destruct (b_ptr (g_out g2)) as [o|]; cbn [app];
               [apply g_free_LS| apply g_free_none_LS].
        * apply Z.eqb_neq in ED. destruct (S5 ltac:(unfold GZ_WRITE, GZ_READ; lia) ED) as [O0 T0].
          rewrite T0. unfold gbufz at 1. rewrite O0. cbn [LBHandle.zbl app]. apply mspecLS_ret. intros s mo H. exact H.
      + intros _. unfold gbufz. destruct (b_ptr (g_in g2)) as [i|]; cbn [app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros _.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (gz_error_none_LS [] (hpost g2 ++ Y) g2 Z_OK S1)|]. intros s mo H. exact H. }
  intros g3. apply mspecLS_pure. intros HE. rewrite HE. cbn [g_path g_self g_fd set_msg set_err set_x].
  unfold hpost. cbn [app].
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  eapply mspecLS_bind; [apply c_close_LS|]. intros rc. cbv zeta.
  eapply mspecLS_seq; [apply g_free_LS|]. intros _.
  apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** ** gzclose, on a read or write handle (or none): only [Y] is left *)

Lemma gzclose_LS : forall Y md f, rw_mode md ->
  mspecLS LBUDGET (hinv Y md f) (gzclose gops gfuel f) (fun _ => QIp Y).
Proof.
  intros Y md [g|] RW; unfold gzclose; cbn [gret LBHandle.gops gzops];
    [| apply mspecLS_ret; intros s mo (H & _); exact H].
  apply hinv_pure. intros YB SH. pose proof (SH g eq_refl) as (EM & _).
  apply mspecLS_pre with (P := hinv Y md (Some g));
    [| intros s mo H; apply hinv_intro; [exact H| exact YB| exact SH]].
  destruct RW as [->| ->].
  - replace (g_mode g =? GZ_READ) with true by (rewrite EM; reflexivity). apply gzclose_r_LS.
  - replace (g_mode g =? GZ_READ) with false by (rewrite EM; reflexivity). apply gzclose_w_LS.
Qed.

End WithCeiling.
