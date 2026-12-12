(*         (C, the arm budget;                    ): BudLift.bud_keep at THE instance (ZArmsModel's ZSTEP / ZKD / ZKI =
   z_stepD_allP / zkillD_defP / zkillD_infP; the serializers do not enter) for the arms that file no def stream
   (the BudKeepA.KR_op lemmas): info, compress, uncompress, the inflate arms 14 .. 24, end, checksum and mutate (k = 27, the
   spine's op_mutateD with the concrete destructors). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudKeepD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import BudKeepB. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Export BudLift.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BudConc () := KReplay.lz_vm "##njI89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslZlib2zt00I47Corelib7Numbers7BinNums1Z00I:!t,U8ZlibSpec6zmodel6ZIface5zstrm!syi<DeflateState=d!s3%_state!uH/4Init9Datatypes4list!tOjIn!tO-in!tO:!vq4N!tm45Logic2eq!u/?bool00C!u/V4D17b7DslSpec7BudConc6bud_ndK!t>A1I9!yrY!vF$D!v9$6d!v2&C!srV6Malloc8ProgDeps4bptr!{W_4zobj00!uNW4!uK$P!uK%!s,%00C56Stdlib6ZArith6BinInt1Z2leC!v[_BudDef5BUD_F!wL_7ArmSpec4dinv!z9:4Tru!wgZ!t~24dbud!zcl:tall_of_KR!tj_7DslRunD8dtD_step!ss_8!y_&D=zlib_targetDP!sy`ZArmsGen<z!tm$D_all!sx`6!sx$D;zkillD_def!suoinfP!{^,N!{^+Nat1N8eqb_specK!#5Y>2!sD=8positive01!sKG!spH3!#6V;7reflect!~$/!uH23eqb!xM`BudKeepD2!{,a!z8+7!y=&!#6Of:raw_m!s:$C!#5ja5ps_so!slc9set_so_psC!#4Y68eq_ind_r!sD86!sD%!w+cMonad2MD!~3h9op_mutate!wvg8raw_free!zPgA7KR_op27!zUh:!u_+D!#3se:!#4j+!stninf!xCh>!ub+_hand!zK83not!t;h;!#8e,!#6T?1!y'h6!y'$!#FA=!#6V+!#?585False00K!#?R<1!vP89!s_$!}xd!{D23!ssn15!uK82eq!wCj!t5&9!uwo!tho25!u]o7!tho2!tho4!tho6!tho8!tho0!sso!vRo16!#4zm2!srn!|[`7BudLift8bud_keep!#T~pdf!#T~<list01I4!#Fc%9micromega:ZM!s1';!#Qz$!tV$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Y+<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!#LH>1Z02!t:D3Op203!t6E2K!v8A1!sF<6option!#Mu>1Z01!w_<8B!v,&C!z0@CZ!sT$Checker_sound!sXA=!sX0C!zD<4f!#?,Y6Common5Keeps4tall!yu=prod!#[J=3ad!#@X_!#[K-WC!tT;3s!#EW3!sC-fst!#3kc!#5Y&B7kb_op11!sxm6!sx$7!sws9!sws5!sws3!sws6!xUt2!tqs8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** a KR program keeps every budget, one frame up *)
Lemma tall_of_KR : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z) d s B, KR m -> dbud B d ->
  tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p))) (m d s).
Proof.
  intros m d s B H BD. eapply tall_mono; [exact (KR_dbud m B H d s BD)|]. cbn. intros p Hp.
  eapply dbud_mono; [exact Hp| unfold BUD_W; lia].
Qed.

(** the arms that file no def stream *)
Definition bud_nd (k : N) : bool :=
  match k with
  | 0%N | 1%N | 2%N | 14%N | 15%N | 16%N | 17%N | 18%N | 19%N | 20%N | 21%N | 22%N | 23%N | 24%N | 25%N | 26%N
  | 27%N => true
  | _ => false
  end.

Theorem bud_keep_nd : forall zsd zsi k, bud_nd k = true ->
  bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_BudConc ()) [] "#%%ap%1p%2p%3p%4p'2g0000S10g0011S11g001OS12g002bg004CS13Q11O1pB1000!s+5Q10Q11Q!sY$4cQ!sTBg006DS14g006bS15g007<S16g007\S17f0O1g008lS18O3S19g009Lg00:XS1:Q!tw$;aS1;O3S1<g00<dS1=Q!u/$=mg00>If0O2g00?Rf3!sr$@]S1>g00A9Q1:f3f5O3g00BAg00CUQ1=Q!s~$Q1;g00Dbg00F5S1?g00GGS1@g00HVS1Af:f9O5f8O6S1Bf6f5f4g00Ief8g00JGS1Cg00JeS1DQ1Dg00KJS1E!s1&oS1FO1O1S1GO1S1H!s2%I!tu$LTS1JQ15Q14f8Q1I!tk$M7S1K!s5%2O2Q1Kf9!s2$Q16Q!sT+:!sT+TS1L!u?'1g00N\S1M!s7%g00OiS1Ng00Q8S1Og00R>S1PQ1?Q1@Q1Af<O9O4S1Qf1!s~&;!s~$S1Rg00SHQ14Q1I!s+$9Q!t5-Q!t0'Q1NQ1OQ!sy/1O9O4i202HkpB1120i211kpB012!t3%6Q17Q1IO1Q!xT%Sg00SfS1Tg00TB!wZ/Q11O5S1Ug00UJ!t?+g00VYS1V!tG%O6Q1U!tj/f0O4i221m!tA$2g00Wf!t{-!s]+g00Y3S1W!u?2g00ZC!sV/O4g00[Q!s91O7g00\_!s~7O6!vH1!t/3!vE%O7O4e!vqJQ1IO9O4e!uG$0f<f0f;O7i231!s9%3!|F&^3S1XQ1RO1!wx'X!xD&1!xD$O1!t?Ag00^L!uI7S1Y!xK&2!xK%43N27!xL$4!xR%f<!xI+g00_]S1Z!xN&!tS+Q1Z!tT&g00`;!t67!uD$4!u]%g00aGS1[!yI-Cf0O1!yM+\!t$-Cf!s>$!t+$S1]Q1[Q1\Q1]!w#C!uM&Q1Cf2O!zw$!uK02Q!tN1Q1D!tQ%!tS+^!tS/Q1Df!sC&!tX&_!sg$^Q1_!tXMQ1D!t[$!t]H!t`+S1`!te-a!te2!th+S1b!tm-c!sw$aQ1c!tmP!tp+S1d!tuK`O1S1e!tq-f!tq4bO1S1g!tm-h!so$fQ1h!tmRdO1S1i!tiKe!x@-!tc4g!x>-Q1T!s`1i!s`'6Q16p-0f!zt$lS1jQ1>i251bn0112500020000!}d%S1kg00bIS1lQ18f1O6Q1jg00beS1m!wOS!wU&3!wU%nO1S1o!yS'f0O2i261HpB212!|l0i271p!s1$7f0O1!yo8!s%$E!yu'pO1S1q!vI-S1r!y|5!sZ&!z&&sO1S1t!v`-S1u!t9$rQ1u!u`XE!z7'vO1S1wO!|5M!se%!|>-xO1S1yO1S1z!xo?!s_-!uL&{O1S1|O1S1}!y3?!s_-!u&&~O1S20O1S21!t@'kQ!xs/Q!xnZE!xq,22O1S23O1S24O!xv-!xq5!xlH!xo,25O1S26O1S27!vNH!xt'28O1S29O1S2:!vNH!xR'2;O1S2<O1S2=!vNtE!vN'>O1S2?O1S2@!vNM!vK;!#Co$2AO1S2B!s2%C!vG42C!#;N+cD!u$-!#;N7n01127010311127!s'$00f1!ts%!tmN!tj&D!s,%E!te5E!te,dQ!tew!y|2q!y[+S2F!y^1t!#38+2GQ1[Q2FQ2G!xZOw!~wHz!tQ-H!tQ1}!tQ-I!tQ$HQ2I!tQN2!#4JNE!#;h$2JO1S2K!|nBE!#;r$2LO1S2M!|bBE!#;U$2NO1S2O!|VnEQ1nO1S2PO1S2QO!#3r`EQ1pO1S2RO1S2S!uvEsO1S2TO1S2U!uvEvO1S2VO1S2W!uvqD!#3N'O1S2XO1S2Y!v#MS!uR-I!u8+!tXMI!t5%g00e^!sk%O2O1!}51!}]81!}]O!#8<$!|2&Z!wU02:!|2-[!|2$ZQ2[!|2O=!|2QxO1S2\O1S2]!y:E{O1S2^O1S2_!y:E~O1S2!}9$a!y:p!#<~$!}e$c!|2d!#<r$!~,$e!uvD!#<f$fO1S2g!uvD!#<Z$hO1S2i!uvq>O1S2jO1S2kO!#<N]EQ!#<N,lO1S2m!s2%n!u{42n!#:g+f8!tt-!#<Nv2BO1S2oO1S2p!tV3o!w912p!vr^2o!vX=!~CW!u9/DO1S2qO1S2r!u93q!u92r!u9_q!u9q!|32p!#4V,s!{y1s!{d+S2tQ1[Q2sQ2t!{5Ov!#4VGy!tQ-u!tQ1|!tQ-v!tQ$uQ2v!#6%N0!tQG!#>z$!~t52M!~_9!#>P$!~Ja2Q!#5,X!#=~$!vM&w!t}1U!vM-x!vM$wQ2x!tcOW!#9PJE!w~$S2y!#6P>E!x0$S2z!#6H>E!wk$S2{!#6@jEQ!#O0$|O!#90]EQ!#Nt$}!uVA!#N`$~!uVB<O1S30!uVn?O1S31O!#8hZEQ2AO1S3!#P@$33!uV433!#8[+gE!t_-!#N'wHO1S34O1S35!tV34!vt135!v]^34!#6H~26!}N,36!}N19!}N,37Q1[Q36Q37!}NO<!#4uG]!tQ-8!tQ1_!tQ-9!tQ$8Q39!tQOa!~yM2JO1S3:!|IBLO1S3;!|IBNO1S3<!|InPO1S3=!~ybRO1S3>!uVBTO1S3?!uVBVO1S3@!uVnXO1S3A!~y^1GO1S3!#Y~$3!#Y~43!#Y~,hR!~yw!{;2!#iu,3D!{;1!#im,3E!{;$DQ3E!{;Oi!{;N\O1S3F!xcB^O1S3G!xcB`O1S3H!xcnbO1S3I!{;bdO1S3J!uVBfO1S3K!uVBhO1S3L!uVnjO1S3M!{;^2lO1S3N!{;%O!{;5O!{;,i_!{;w!{8/mO1S3PO1S3Q!tV3P!#;61Q!#;6^P!#Lk|AO1S3RO1S3S!u93R!u92S!u9_R!u9|1!#f['3TO1S3U!u>3T!u>2U!u>_T!u>D0!#O']!#n+%!{=&S3V!}p1E!#|N03WQ1[Q3VQ3W!}@OE!#|NKx!tY-X!tY1{!tU-Y!tU$XQ3Y!tUO~!#A@GJ!tQ-!#_e1L!tQ-[!tQ$ZQ3!#_eON!u|HE!#{j>E!#{j>E!#{j,!#6;_EQ!#zu0!#8cOEQ!#zW03\!u94!#zC/3]!vk$\Q3]!trR!#z/JEQ!#yk=EQ!#yO=EQ!#y3iEQ!#xo]EQ!#xS=EQ!#x7=EQ!#wsiEQ!#wWZEQ!#wB%3^!u643^!#<,+jl!tO-!#P=wEQ!#w5%3_!tX5_!tX,l9!tXw!#3o1R!x=+S3`!#3o0T!|&-a!|&$`Q3a!#3oNV!#5BG!#^~,3b!tQ1z!tQ-c!tQ$bQ3!$3}N2{!}PJ!#v}=EQ!#vm=EQ!#v]iEQ!#vM]EQ!#v==EQ!#v,=EQ!#uuiEQ!#u\N!#5m1!$F]$3d!{v5d!{v,mF!{v~!{v'}!zK-e!zK1~!zK-f!zK$eQ3f!vBN30!zKK]!x;?_!x;?a!x;kc!zK_!#>w>!#tF=EQ!#t6iEQ!#s~ZEQ!#si%3g!zK5g!zK,nS!zKw!tX-32O1S3hO1S3i!tV3h!v\13i!#IQ^h!#Ki|GO1S3jO1S3k!u93j!u92k!u9_jO!#dG~5!~q-l!~q18!{/+S3m!~q$lQ3!zhO2;!#;iG\!tQ-n!tQ1^!tQ-o!tQ$nQ3o!tQO`!tQG!#d<$!~/53;!~&9!#cz$!}}a3=!#40X!#c`$!vM&p!t}1?!vM-q!vM$pQ3q!tcO@!#7kJy!#5[>z!#5[>{!#5[j!#sI\EQ!#sA=EQ!#s9=EQ!#s1iEQ!#s%ZEQ!#ry&r!u643r!#7k+o`!tO-!#7kwBO1S3sO1S3t!tV3s!#5X1t!#5X^s!#5X~2d!|^-!$$p02f!|^-v!|^$uQ3!$$pOh!#4,GF!tQ-!#~t03G!tQ-x!tQ$wQ3!#~tN3H!~1J!#rq=EQ!#ri=EQ!#raiEQ!#rY]EQ!#rQ=EQ!#rI=EQ!#rAiEQ!#r9ZEQ!#r1&y!u643y!~1+10m!~1w!zK2!#`+-z!zK1K!zK-{!zK$zQ3{!zKOL!zKKF!x;?G!x;?H!x;kI!zK_J!u6?K!u6?L!u6kM!zK\!#qA%|!zK5|!zK,2:!zKw!zH/NO1S3}O1S3~!tV3}!#9V1~!#9V^}!#JC{2lO1S40O1S4!vi340!u914!x`_40!u9|!$E:+42!x~442!x~,3G!x~J0!#b:ZF!|`:F!|[+g014S!tUui281n!s]$8!$i-$!sZ$f;f0O2Q1Q!$sy$4!sP%91rn10212512900021112!t8$8!wb$5!s+$!$1S1BO4ef0O6i2:2BD!su$:i2;3_H1!s3$;i2<3_H!ta%<i2=2_H!s2$=i2>1B!s1$>i2?1s!s1$?i2@1d!s1$@g015_!$z%+3f2Q1<Q1>pB0000f1O7e!ue-1i2A3zsi!s3$Ai2B3zs!so%Bo").
Qed.

(** arm 27 alone (the spine's mutate lift) *)
Theorem bud_keep_mut : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) 27%N.
Proof. intros zsd zsi. apply bud_keep_nd. reflexivity. Qed.

(** the deflate arms that need no stream fact (BudKeepB): def_new, tune, setdict, getdict, header, prime, query, copy.
    zlib 1.4 (      ,           ): reset (13) is no longer one of them: 1.4's deflateResetKeep sets block_start to the
    unsigned-word read of strstart, so its measure is 0 only for a stream whose strstart is a u32, a stream fact
    ([PSd], as push and params; bud_keep_13 below) *)
Definition bud_df (k : N) : bool :=
  match k with
  | 3%N | 5%N | 6%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Theorem bud_keep_df : forall zsd zsi k, bud_df k = true ->
  bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_BudConc ()) [] "#$+Dp%1p%2p'2g0000S10g0011S11g001OS12g002bg004CS13Q11O1pB1000!s+5Q10Q11Q!sY$4cQ!sTBg006DS14g006bS15g007<S16g016lS17f0O1g008lS18O3S19g009Lg00:XS1:Q!tw$;aS1;O3S1<g00<dS1=Q!u/$=mS1>g00>If0O2g00?Rf3!su$@]S1?g00A9S1@Q1:f3f5O3!s\$18<g018\S1AO1!u4$AO1g019HQ11f1O2g019f!uJ$g01:Dg01:hS1B!s8';SS1Cg01<2S1DQ1Dg01<RS1Eg01=2S1FQ!sQ&Q1CQ!sG$Q!sB%VS1G!tO%>AS1H!s1&dg00KJS1IQ!s%Og00KoS1JO1O1S1KO1S1LO1!s$=S1M!uN$?BS1Ng01?i!x0$JO2S1OO4g01@LS1PO7g01@lQ1DO1Q!u@9Q!u;$Q!u6'ANS1QO2Q1NQ1OO4Q1PO7O8g01Al!sd,E!tJ$BNf0f2g00e^Q16Q18O2Q15Q!xx$C@f0f2O2Q18O3dg01Cl!t4$Qf1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!so$>Q1Mf0O2!s0$Qf1O2!zb+123f0f5f4O2i247__arith!sp$4!sU&4!ys$Ief9g00JGS1Rg00JeS1SQ1S!wX$SQ!wS'T!w8'U!s[$LTS1V!u^$4f9Q1UO3g00M7S1W!s5%!uk$Wf:!s2$!v6$!sT';!sT&1DKS1Xg01EQS1YQ1Y!uG$<O2S1ZQ1=O2S1[Q1[Q!{N$g01F1S1\f!s0$NS1]!wB$GW!s[%g01H4Q!s^$f0O3O3S1^O3i251p!vK$5g00N\S1_Q1=!st$0OiS1`g00Q8S1ag00R>S1bg00F5S1cg00GGS1dg00HVS1ef=f;f:O!}a$ff1!u?&<!u?$S1gg00SHQ14Q1U!s+$9Q1XQ!u3-Q1\f<Q1]O2Q1^O3!t`%S1hQ!t^'Q1`Q1aQ1bQ1cQ1dQ1ef1f=f<O;O3i262Hk!x>$6i271k!se$7!yy%Q17Q1UO1S1i!yy$g00SfS1j!sA$i!s+$6p-0f0g00alS1kQ1?i281bn0112800020000i291e!s~$9S1lg00bIS1mQ18f0O6Q1kg00beS1n!uN'!u0?Q1U!u1'f0O2i2:1H!z3$:!t/$6f=f0f<O7!t=%!#5|%^3S1oQ1gO1!v_'o!w'&1!w'$O1!vq6=!vq5p!tg5g00^L!s:+g00VYS1q!sB%O6S1r!w7&2f>f=!w7%;3N27!w8$;!w>%f=!w5+g00_]S1sO1!w7$!tw+Q1s!tx+j!w`'!sL$lQ!vi%1!vi$Q!vd,!t{6Q!t]'Q1s!t^'f0O2!v_-;!ve%g00aGS1t!xv-Rf0O1!tf&S1u!ti-Rf!s>$!tm$S1vQ1tQ1uQ1v!vs6A!vs5w!tv@Rf2O1fBfAO;O3!vS02Q!tm1Q1S!tp%!tr+x!tr/Q1Sf!sC&!tw&y!sg$xQ1y!tw6E!tw5z!twAQ1Sf2O1O1fFfE!t|G!u#+S1{!u+-|!u+2!u/+S1}!u4-~!sw$|Q1~!u46I!u4420!u4D!u7+S21O1fJfI!u<I{!w;-!u24}!w9-!zy-!sC$2!#<U%!{'>!uJ-K!uJ52!uJGQ1Sf3!uM%!s,$fLfK!{_=!t%%f0O1!ww8Q1I!wz&24!z&/25!w|5Q1I!x#&26!u|-S27Q1tQ25Q27!u]6M!u]58!u]II!x+'9!u]$NfM!zDJ!#<y$!uN':O1S2;!xB?!sW'!uS&<O1S2=!xV>!sW+!tn&>O1S2?O!xjNO!v35@!v3J!xm-AO1S2B!v;$PfO!xr_!xu-CO1S2D!vME!xz+EO1S2F!vME!x=+GO1S2H!vMC!v/NI!v/'I!s{%!v+M!v%8!#CH$2!s,&K!u}42K!u_&g01HQ!tq-!#;m%fKfFfMfLfGO;!tG/n01125010311125!s'$00f1!tu%!toK!te$O1S2L!tg5L!tg,Ic!tg6GfBfIfHfC!tge!y^1!#3C$!#3A%M!yH026!#30,NQ1tQ2MQ2N!xT'!#7mB29!#7aJ!~B%!zq52=!zX9!}h%!z?>!#74B2B!#6{\!|p%!vO&O!t~1F!vO-P!vO$OQ2P!td'!#6;B2H!#6&NIQ!#5v$QO!~O>IQ!#5j$RO!~C>IQ!#5^$S!~7hIQ!#54$TO!#54aIQ!#5$$U!uWBEO1S2V!uWBGO1S2W!uWkIO1S2XO!#4_^KO!~i$Y!uO42Y!~i,K4!#4R~!#4R/2JO1S2Z!t]5Z!t],LE!#4H~!vA4!#7m%[!tb5[!tb,MV!tb6Cf>fEfDf?!#6+r!#<[&!ta&S2\!zP1I!#IO02]!~c$\Q2]!#?1&!#I1CI!#I1N2:!tZ-^!#4;0<!tV-_!tV$^Q2_!#7dK>!#HGKIQ1{O1S2`!}]:IQ1}O1S2a!}X:IQ2!xW$bO!#7|`1IQ2!ud$c!#H%]IQ24O1S2d!uC<26O1S2e!uC=9O1S2f!uCe1S!#AW'O1S2g!uLO!uI/TO1S2h!|T5h!|T,Ng!#?Z~!#?Z3C!zt-i!zt1E!zt-j!zt$iQ2j!ztLG!#?ZKQ!tR-k!tR1R!tR-l!tR$kQ2l!#=]KS!#=]KIQ!|C%!z$;aO1!y}=bO!#:lcIQ2cO!#==^IQ!|7%!u7;e!u7?f!u7hgO!#<u[I!|&$O1S2m!|+5m!|+,P8!#<u~!zX4U!zX-n!zX1V!zX-o!zX$nQ2o!zXLW!zXOQ!xG?R!xG?S!xGhT!zXcU!u7?V!u7?W!u7h!#DO]LO1S2p!zS5p!zS,QJ!#DJ~!#DJ/1KO1S2qO1S2r!t`3q!vb12r!vS>!#7d?2q!#7_&!vI9!u:81!u:M!#Uu+sO1S2t!u?3!#iL12t!#[V=!#CK?2s!#CB&!u?y!u<&u!{>6J!{932u!u<>!#ieA!su$!#if&!uAki2<1n!s]$<010201!sZ$f<f0O2Q1f!#qR$;!sP%=1rn10212812=0102111291112<!tY$8!s+$=!uE'!#`3,6!#`32g00CU!ub'0Q1;g00D!#t3,;f:O5f9f7f6O8O3ei2>2H0!t-$>i2?2BD!sn$?i2@3_H0!s3$@i2A2_H!s2$Ai2B2HB!s2$Bi2C1!s1%Ci2D1s!s1$Di2E1d!s1$Eg015_!tK,3f2Q1<Q1?pB0000f1O7e!vV-7i2F3zsi!s3$Fi2G3zs!so%Go").
Qed.

(** arm 13 alone (A13's lift).  zlib 1.4 (      ,           ): with the stream facts [PSd] (BudKeepC.kb_op13), where
    1.3.1 needed none; its citers pass the memory relation's PSd (ZdBudLiftU.MPS_U / ZdBudLiftP.MPS_P) as push does *)
Theorem bud_keep_13 : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 13%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 13%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 13%N d s).
  apply (kb_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

(** push (BudKeepC): every def slot's stream has its facts ([PSd], from the memory relation); the byte facts come
    from dinv *)
Theorem bud_keep_push : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 10%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 10%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 10%N d s).
  apply (kb_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

(** params (BudKeepC): the same facts *)
Theorem bud_keep_params : forall zsd zsi, bud_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 4%N.
Proof.
  intros zsd zsi d s B HB DI PS BD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 4%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 4%N d s).
  apply (kb_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.
