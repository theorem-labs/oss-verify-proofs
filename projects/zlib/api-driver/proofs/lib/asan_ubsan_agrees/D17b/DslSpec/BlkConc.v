(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                            re-pathed by tool (names moved under Orig: 4) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): BlkLift.blk_keep at THE instance (z_stepD_allP / zkillD_defP /
   zkillD_infP), for EVERY arm: the MIRROR of BudConc.
   - [blk_keep_nd]: the arms that file no def stream (BudConc.bud_nd: info, compress, uncompress, the inflate arms,
     end, checksum, mutate 27), by the budget's own KR_op lemmas and BlkKeepD.KR_dblk;
   - [blk_keep_df]: the deflate arms that need no stream fact for dblk: def_new 3, tune 5, getdict 7, header 8,
     prime 9, query 11, copy 12 (BlkKeepOps);
   - [blk_keep_13], [blk_keep_push], [blk_keep_params], [blk_keep_setdict]: the arms whose block-boundary row needs
     the slot's dsk_rdi: with the stream facts [PSd] (BlkKeepPs). Set-dictionary 6 is one of them here, where the
     budget keeps it with no stream fact.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslZlibD ZArmsD ZArmsGen ArmSpec VmRep BudKeepD BudKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BlkKeepPs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BlkLift.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BlkConc () := KReplay.lz_vm "##h5I89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslZlib2zt00I47Corelib7Numbers7BinNums1Z00I:!t2Z8ZlibSpec6zmodel6ZIface5zstrm!s~n<DeflateState=d!s3%_state!uR/4Init9Datatypes4list!tToIn!tT-in!tT:!w$4N!tr45Logic2eq!u4?bool00C!u4[4D17b7DslSpec7BudConc6bud_ndK!tCA1I9!z3^!vP$D!vC$6d!v<&C!sw[6Malloc8ProgDeps4bptr!{zd4zobj00!u]\4!uZ$P!uZ%!s,%00C56Stdlib6ZArith6BinInt1Z2leC!vodBudDef5BUD_F!wed7ArmSpec4dinv!z\:4Tru!x$_!u024dbud!ssflk!ss%lk!|$klkConc>tall_of_KR_blk!txd7DslRunD8dtD_step!sxd8!z{&D=zlib_targetDP!s~eZArmsGen<z!tw$D_all!s}e6!s}$D;zkillD_def!sztinfP!}+,N!}++Nat1N8eqb_specK!#7@>2!sD=8positive01!sKG!spH3!#8=;7reflect!#3N-!uH23eqb!x\eBudKeepD2KR!zQm7!yQ&!#86k:raw_m!s:$C!#7Lf5ps_so!sqh9set_so_psC!#6668eq_ind_r!sD86!sD%!w@hMonad2MD!~`m9op_mutate!x7l8raw_free!zxlA7KR_op27!z}m:!un+D!#4Rj:!#5N+!sysinf!xam>!uq+_hand!zs83not!t@m;!#9],!#7B?1!yIm6!yI$!#Hs=!#7I+!#AD85False00K!#Aa<1!vZ89!s_$!~Ri!{g23!sxs15!uU82eq!wRo!t:&9!v-t!trt25!ult7!trt2!trt4!trt6!trt8!trt0!sxt!vft16!#5hr2!sws!}:e7BlkLift8blk_keep!#ONp6blk_d!#</\6Common5Keeps4tall!#Z`<prod00C!sF;3s!#<^3!sC-fst!upi:BlkKeepOps7kk_op11!t#t6!t#$7!s~z9!s~z5!s~z3!x#{2!u#z8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** a KR program keeps dblk *)
Lemma tall_of_KR_blk : forall (m : MD PState bptr zt zobj Z) d s, KR m -> dblk d ->
  tall (fun p : (Z * DS) * PState => dblk (snd (fst p))) (m d s).
Proof. intros m d s H KD. exact (KR_dblk m H d s KD). Qed.

(** the arms that file no def stream *)
Theorem blk_keep_nd : forall zsd zsi k, bud_nd k = true ->
  blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  ltac2:(KReplay.run1z (kr_t_BlkConc ()) [] "#%%xp%1p%2p%3p%4p'2g0000S10g0016S11g001TS12g002lg004RS13Q11O1pB1000!s+5Q10Q11Q!sY$52Q!sTBg006XS14g0076S15g007PS16g0080S17f0O1g009ES18O3S19g009eg00;6S1:Q!tw$<DS1;O3S1<g00=LS1=Q!u/$>Zg00?6f0O2g00@Df3!sr$ATS1>g00B0Q1:f3f5O3g00C=Q1:f6!sQ$DJg00EgQ1=Q!t2$Q1;g00G9g00HQS1?g00IhS1@g00K<S1Af;f:O5f9O6S1Bf7f6g00LPf9g00M2S1Cg00MPS1DQ1Dg00N5S1E!s1&ZS1FO1O1S1GO1S1H!s2%I!tT$O?S1JQ15Q14f9Q1I!tu$ObS1K!s5%2O2Q1Kf:!s2$Q16Q!sT+;!sT'P?S1L!u='1g00QLS1M!s7%g00R^S1Ng00T2S1Og00U=S1PQ1?Q1@Q1Af=O9O4S1Qf1!s~&<!s~$S1Rg00VLQ14Q1I!s+$9Q!t5-Q!t0'Q1NQ1OQ!sy/1O9O4i202HkpB1120i211kpB012!t3%6Q17Q1IO1Q!x^%Sg00VjS1Tg00WF!wX/Q11O5S1Ug00XS!t?+g00YgS1V!tG%O6Q1U!tj/f0O4i221m!tA$2g00[9!t{-!s]+g00\KS1W!u?2g00]`!sV/O4g00_3!s91O7g00`F!s~7O6!vH1!t/3!vE%O7O4e!vqJQ1IO9O4e!uG$0f=f0f<O7i231!s9%3!|P&a_S1XQ1RO1!wx'X!xD&1!xD$O1!t?Ag00b8!uI7S1Y!xK&2!xK%43N27!xL$4!xR%f=!xI+g00cNS1Z!xN&!tS+Q1Z!tT&g00cl!t67!uD$4!u]%g00e=S1[!yI-Cf0O1!yM+\!t$-Cf!s>$!t+$S1]Q1[Q1\Q1]!w#C!uM&Q1Cf2O!zw$!uK02Q!tN1Q1D!tQ%!tS+^!tS/Q1Df!sC&!tX&_!sg$^Q1_!tXMQ1D!t[$!t]H!t`+S1`!te-a!te2!th+S1b!tm-c!sw$aQ1c!tmP!tp+S1d!tuK`O1S1e!tq-f!tq4bO1S1g!tm-h!so$fQ1h!tmRdO1S1i!tiKe!x@-!tc4g!x>-Q1T!s`1i!s`'6Q16p-0f!zt$bS1jQ1>i251bn0112500020000!}d%S1kg00f?S1lQ18f1O6Q1jg00f[S1m!wOS!wU&3!wU%nO1S1o!yS'f0O2i261HpB212!|l0i271p!s1$7f0O1!yo8!s%$E!yu'pO1S1q!vI-S1r!y|5!sZ&!z&&sO1S1t!v`-S1u!t9$rQ1u!u`XE!z7'vO1S1wO!|5M!se%!|>-xO1S1yO1S1z!xo?!s_-!uL&{O1S1|O1S1}!y3?!s_-!u&&~O1S20O1S21!t@'kQ!xs/Q!xnZE!xq,22O1S23O1S24O!xv-!xq5!xlH!xo,25O1S26O1S27!vNH!xt'28O1S29O1S2:!vNH!xR'2;O1S2<O1S2=!vNtE!vN'>O1S2?O1S2@!vNM!vK;!#Co$2AO1S2B!s2%C!vG42C!#;N+g:!u$-!#;N7n01127010311127!s'$00f1!ts%!tmN!tj&D!s,%E!te5E!te,hL!tew!y|2q!y[+S2F!y^1t!#38+2GQ1[Q2FQ2G!xZOw!~wHz!tQ-H!tQ1}!tQ-I!tQ$HQ2I!tQN2!#4JNE!#;h$2JO1S2K!|nBE!#;r$2LO1S2M!|bBE!#;U$2NO1S2O!|VnEQ1nO1S2PO1S2QO!#3r`EQ1pO1S2RO1S2S!uvEsO1S2TO1S2U!uvEvO1S2VO1S2W!uvqD!#3N'O1S2XO1S2Y!v#MS!uR-I!u8+!tXMI!t5%g00i^!sk%O2O1!}51!}]81!}]O!#8<$!|2&Z!wU02:!|2-[!|2$ZQ2[!|2O=!|2QxO1S2\O1S2]!y:E{O1S2^O1S2_!y:E~O1S2!}9$a!y:p!#<~$!}e$c!|2d!#<r$!~,$e!uvD!#<f$fO1S2g!uvD!#<Z$hO1S2i!uvq>O1S2jO1S2kO!#<N]EQ!#<N,lO1S2m!s2%n!u{42n!#:g+j!#R-7!|0D!#<NL2BO1S2oO1S2p!tV3o!w912p!vr^2o!vX=!~CW!u9/DO1S2qO1S2r!u93q!u92r!u9_q!u9q!|32p!#4V,s!{y1s!{d+S2tQ1[Q2sQ2t!{5Ov!#4VGy!tQ-u!tQ1|!tQ-v!tQ$uQ2v!#6%N0!tQG!#>z$!~t52M!~_9!#>P$!~Ja2Q!#5,X!#=~$!vM&w!t}1U!vM-x!vM$wQ2x!tcOW!#9PJE!w~$S2y!#6P>E!x0$S2z!#6H>E!wk$S2{!#6@jEQ!#O0$|O!#90]EQ!#Nt$}!uVA!#N`$~!uVB<O1S30!uVn?O1S31O!#8hZEQ2AO1S3!#P@$33!uV433!#8[+kJ!t_-!#N'wHO1S34O1S35!tV34!vt135!v]^34!#6H~26!}N,36!}N19!}N,37Q1[Q36Q37!}NO<!#4uG]!tQ-8!tQ1_!tQ-9!tQ$8Q39!tQOa!~yM2JO1S3:!|IBLO1S3;!|IBNO1S3<!|InPO1S3=!~ybRO1S3>!uVBTO1S3?!uVBVO1S3@!uVnXO1S3A!~y^1GO1S3!#Y~$3!#Y~43!#Y~,l\!~yw!{;2!#iu,3D!{;1!#im,3E!{;$DQ3E!{;Oi!{;N\O1S3F!xcB^O1S3G!xcB`O1S3H!xcnbO1S3I!{;bdO1S3J!uVBfO1S3K!uVBhO1S3L!uVnjO1S3M!{;^2lO1S3N!{;%O!{;5O!{;,mn!{;w!{8/mO1S3PO1S3Q!tV3P!#;61Q!#;6^P!#Lk|AO1S3RO1S3S!u93R!u92S!u9_R!u9|1!#f['3TO1S3U!u>3T!u>2U!u>_T!u>D0!#O']!#n+%!{=&S3V!}p1E!#|N03WQ1[Q3VQ3W!}@OE!#|NKx!tY-X!tY1{!tU-Y!tU$XQ3Y!tUO~!#A@GJ!tQ-!#_e1L!tQ-[!tQ$ZQ3!#_eON!u|HE!#{j>E!#{j>E!#{j,!#6;_EQ!#zu0!#8cOEQ!#zW03\!u94!#zC/3]!vk$\Q3]!trR!#z/JEQ!#yk=EQ!#yO=EQ!#y3iEQ!#xo]EQ!#xS=EQ!#x7=EQ!#wsiEQ!#wWZEQ!#wB%3^!u643^!#<,+o@!tO-!#P=wEQ!#w5%3_!tX5_!tX+10R!tXw!#3o1R!x=+S3`!#3o0T!|&-a!|&$`Q3a!#3oNV!#5BG!#^~,3b!tQ1z!tQ-c!tQ$bQ3!$3}N2{!}PJ!#v}=EQ!#vm=EQ!#v]iEQ!#vM]EQ!#v==EQ!#v,=EQ!#uuiEQ!#u\N!#5m1!$F]$3d!{v5d!{v,1d!{v~!{v'}!zK-e!zK1~!zK-f!zK$eQ3f!vBN30!zKK]!x;?_!x;?a!x;kc!zK_!#>w>!#tF=EQ!#t6iEQ!#s~ZEQ!#si%3g!zK5g!zK,36!zKw!tX-32O1S3hO1S3i!tV3h!v\13i!#IQ^h!#Ki|GO1S3jO1S3k!u93j!u92k!u9_jO!#dG~5!~q-l!~q18!{/+S3m!~q$lQ3!zhO2;!#;iG\!tQ-n!tQ1^!tQ-o!tQ$nQ3o!tQO`!tQG!#d<$!~/53;!~&9!#cz$!}}a3=!#40X!#c`$!vM&p!t}1?!vM-q!vM$pQ3q!tcO@!#7kJy!#5[>z!#5[>{!#5[j!#sI\EQ!#sA=EQ!#s9=EQ!#s1iEQ!#s%ZEQ!#ry&r!u643r!#7k+4H!tO-!#7kwBO1S3sO1S3t!tV3s!#5X1t!#5X^s!#5X~2d!|^-!$$p02f!|^-v!|^$uQ3!$$pOh!#4,GF!tQ-!#~t03G!tQ-x!tQ$wQ3!#~tN3H!~1J!#rq=EQ!#ri=EQ!#raiEQ!#rY]EQ!#rQ=EQ!#rI=EQ!#rAiEQ!#r9ZEQ!#r1&y!u643y!~1,5Z!~1w!zK2!#`+-z!zK1K!zK-{!zK$zQ3{!zKOL!zKKF!x;?G!x;?H!x;kI!zK_J!u6?K!u6?L!u6kM!zK\!#qA%|!zK5|!zK,6l!zKw!zH/NO1S3}O1S3~!tV3}!#9V1~!#9V^}!#JC{2lO1S40O1S4!vi340!u914!x`_40!u9|!$E:+42!x~442!x~,8>!x~J0!#b:ZF!|`:F!|[+g019O!tUui281n!s]$8!$i-$!sZ$f<f0O2Q1Q!$sy$4!sP%91rn10212512900021112!t8$8!wb$5!s+$!$1S1BO4ef0O5i2:2KD!su$:i2;3_H!t`%;i2<3_H1!s3$<i2=3_H!tn%=i2>2_H!s2$>i2?1B!s1$?i2@1s!s1$@i2A1d!s1$Ag01:`!$z6+3f2Q1<Q1>pB0000f1O7e!ur-1i2B3zsi!s3$Bi2C3zs!so%Co").
Qed.

(** arm 27 alone (the spine's mutate lift) *)
Theorem blk_keep_mut : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) 27%N.
Proof. intros zsd zsi. apply blk_keep_nd. reflexivity. Qed.

(** the deflate arms that need no stream fact for dblk (BlkKeepOps): def_new, tune, getdict, header, prime, query,
    copy. Set-dictionary (6) is NOT one of them (its row needs dsk_rdi): blk_keep_setdict below *)
Definition blk_df (k : N) : bool :=
  match k with
  | 3%N | 5%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Theorem blk_keep_df : forall zsd zsi k, blk_df k = true ->
  blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi (fun _ => True) k.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_BlkConc ()) [] "##uEp%1p%2p'2g0000S10g0016S11g001TS12g002lg004RS13Q11O1pB1000!s+5Q10Q11Q!sY$52Q!sTBg006XS14g0076S15g007PS16g01<2S17f0O1g009ES18O3S19g009eg00;6S1:Q!tw$<DS1;O3S1<g00=LS1=Q!u/$>Zg00?6f0O2g00@Df3!sr$ATS1>g00B0Q1:f3f5O3g00C=S1?Q1:f6!sT$LPf9g00M2S1@g00MPS1AQ1Ag00N5S1B!s1&ZS1CO1O1S1DO1!s/%E!se$O?S1FQ15Q14f9Q1E!t1$ObS1G!s5%2O2Q1Gf:!s2$Q16Q!sT+;!sT&1=GS1Hg01>RS1IQ1I!vs$<O2S1JQ1=O2S1KQ1KQ!u'$g01?2!sG%g01?OQ!sJ$f0O3O3O2i201ppB0120S1Lg00QLS1MQ1=!s`$0R^S1Ng00T2S1Og00U=S1Pg00HQS1Qg00IhS1Rg00K<S1Sf=f;f:O!w5$Tf1!u'&<!u'$S1Ug00VLQ14Q1E!s+$9Q1H!tt$LQ!t@'Q1NQ1OQ1PQ1QQ1RQ1Sf1f=f<O;O3i212HkpB1121i221k!u+$2!t4$6Q17Q1EO1S1VQ18!vp$VjS1W!sA$V!s+$6p-0f0g00ebS1XQ1>i231bn0112300020000i241e!s~$4S1Yg00f?S1ZQ18f0O6Q1Xg00f[S1[!u0GQ1E!u1'f0O2i251HpB2125!t/$1f=f0f<O7!t=%!{2&a_S1\Q1UO1!vA'\!ve&1!ve$O1!tI>g00b8!s:+g00YgS1]!sB%O6S1^!vq&2f>f=!vq%63N27!vr$6!vx%f=!vo+g00cNS1_O1!vq$!tY+Q1_!tZ+W!wB'!sL$YQ!vK%1!vK$Q!vFB!t]&Q1_!t^'f0O2!vA-6!vG%g00e=S1`!xX-@f0O1!tf&S1a!ti-@f!s>$!tm$S1bQ1`Q1aQ1b!tXI@f2O1fBfAO;O3!v502Q!tO1Q1A!tR%!tT+c!tT/Q1Af!sC&!tY&d!sg$cQ1d!tYJQ1Af2O1O1fFfE!t^G!ta+S1e!tf-f!tf2!ti+S1g!tn-h!sw$fQ1h!tnM!tq+S1iO1fJfI!tvIe!vW-!tl4g!vU-!yw-!sC%i!s`'!z%Z!u+&Q1Af3!u/%j!w%$LfK!z?=!#5u$f0O1!w;8Q1B!w>'k!y$0l!w@5Q1B!wC'm!u^-S1n!t%$lQ1n!u?RB!wH'o!u?$NfM!yBJQ1B!yH-pO1S1q!w^?!sW'!u5&rO1S1s!wr?!sW'!tn&tO1S1uO!x-jB!x1-vO1S1w!uu$PfO!x6_!x9-xO1S1y!v/E!x>+zO1S1{!v/E!ww+|O1S1}!v/nB!v/'~!s{%!v+M!v%8!#@L$2!v-%2!u}52!u_'g01?l!tq-!#9i%fMfLfFO9!tC/n01120010311120!s'$00f1!tq%!tkK!th$O1S22!tc52!tc,AE!tc6IfHfB!tce!yV2k!y=+S2!y@2m!~D,24Q1`Q23Q24!xLLo!#6WKq!zi:s!zP:u!z7cw!#67]y!vO-5!t~1{!vO-6!vO$5Q26!tdL}!#5\NBQ1pO1S27O!~G>BQ1rO1S28O!~;>BQ1tO1S29!~/hBQ1vO1S2:O!#5+aBQ1xO1S2;!uWBzO1S2<!uWB|O1S2=!uWk~O1S2>O!#4W^B!#4W-?!s,%@!u\42@!~r,B]!#4W~!#4W'20O1S2A!tY5A!tY,D5!#4M|!vF2!v@&B!t^5B!t^,EM!t^6EfDf>!#6,sB!#Gb02C!zQ1B!#Gb02D!~d$CQ2D!yyLB!#GbOp!|&:r!{u:t!{hcvO1fHfG!~4Xx!vW-E!t~1z!vS-F!vS$EQ2F!tdL|!#9bJ!#6-$!tR&G!tR028!tR-H!tR$GQ2H!tRK29!#7eK!~[%!#Jj%!x,8!sH%gO!yd/!x71!sH%i!sj,!xA]!sq%jO!#BYQ!uK8k!uKDm!uKDo!uKmA!#E2'!uTS!uQ2DO1O1S2I!uO42I!#46+Fe!#7I|!{,2;!w&+S2J!{,1<!{,-K!{,$JQ2K!{,L=!{,N!#?d=BQ!#?\=BQ!#?TfBQ!#?LaBQ!#?D=BQ!#?<=BQ!#?4fBQ!#?+^BQ!#>w&L!zT5L!zT,H>!#>w~!#>w+?O1S2MO1S2N!t\3M!vc12N!vT[2M!#85&!vJ9!u:81!#?XL!#Br+OO1S2P!u?3O!u?2P!u?\O!#=w&!u?y!u<&Q!{?6C!{:32Q!{'_C!#bV+!uAki271n!s]$7010!sY$120f<f0O2Q1T!#i^$6!sP%81rn10212312800021112411127!tY$3!s+$8!uE+g00Eg!uG'0Q1;g00G9!#k|+;f:O5f9f7f6O8O3ei292KD!t@$9i2:3_H!u'%:i2;3_H!u+%;i2<3_H0!s3$<i2=2_H!s2$=i2>1B!s1$>i2?1s!s1$?i2@1d!s1$@g01:`!tM,3f2Q1<Q1>pB0!}4$O7e!v=-2i2A3zsi!s3$Ai2B3zs!so%Bo").
Qed.

(** reset 13: with the stream facts [PSd] (BlkKeepPs.kk_op13) *)
Theorem blk_keep_13 : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 13%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 13%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 13%N d s).
  apply (kk_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** push 10 *)
Theorem blk_keep_push : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 10%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 10%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 10%N d s).
  apply (kk_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** params 4: THE ARM THE CARRIER IS FOR *)
Theorem blk_keep_params : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 4%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 4%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 4%N d s).
  apply (kk_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

(** set-dictionary 6 *)
Theorem blk_keep_setdict : forall zsd zsi, blk_keep z_stepD_allP zkillD_defP zkillD_infP zsd zsi PSd 6%N.
Proof.
  intros zsd zsi d s B HB DI PS BD KD.
  change (dtD_step (zlib_targetDP z_stepD_allP zkillD_defP zkillD_infP zsd zsi) 6%N d s)
    with (z_stepD_all raw_malloc raw_free ps_so set_so_ps 6%N d s).
  apply (kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.
