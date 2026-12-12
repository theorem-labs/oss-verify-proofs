From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pRep2 () := KReplay.lz_vm "##V=C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU9A_j2pFldC:pfact_find!s}e=MainFactsAsan?!sO$pure_factsK!t-`2AS:MainExport5!u,$01K47Corelib4Init9Datatypes3nat02!sEA!sd-7Numbers7BinNums1Z!sDB2!sD=8positive03!wpo5j_pfc!uH25Logic2eq01I!ub;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!xCu0!vTo9!{F%eqbC!txn8!s|%ok!{:v2!szo4zexp03!syu4!syu1!|aG!v<v2!~G@3!tdG1!zqkBase4j_V6I!tb?0C5!}H&6ZArith6BinInt1Z3div!sC<6moduloC45stdpp9bitvector;definitions;bv_unsigned!v7>N02C4ELinuxProcessSemantics?!s<23Run5en_sp!vDo3j_V!#4a73and!v@>2le!sB>t!vx=powC!t>78eq_ind_r!sa=mul!sC<7div_mod!t&83no!t`>add!sC<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:,;:comparison!wm>7!sL%eC9!yIZ6Common7RunDraw:atop_rang!sy]3Lib8RunConst4ATOP!u5<>pow!wE$nonneg!zg84True!uy>:pow!sf&!#=R<list02I!#=8&9micr!w]$:ZM!s1';!t#%!ua$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!u>N1!v^B!#Ar=!sF$!vR76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'!#CO+!su35eKind!u|=uni!t\?4kind!wX8!t|35!sJF3!sJF4K!ulL1!y`>5PExpr!zTF3Op2!u38!sp2!z$>!vb$!sF=6option!tZK!vCG7!sqI!v?F3!sIE5!ys<8B!t_&!sH6!}h-CZ!sT$Checker_sound!sXA=!sX0!sR6!|X&4f!{C5!#7%$5False!#5jO3!vsD!#4p%5!sOK7!tLN!#5mC2!sGC3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition jX : ARep.aconc := ARep.mkAConc (fun _ => ARep.mkXClass [] []) [].

Lemma rw_zeros_sub : forall segs (m : mem) A n k len, rw_cells segs m A [CB (Z.to_nat n) (zeros n)] ->
  0 <= k -> 0 <= len -> k + len <= n -> rw_cells segs m (A + k) [CB (Z.to_nat len) (zeros len)].
Proof.
  intros segs m A n k len [[_ B] W] H1 H2 H3.
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  destruct B as (B0 & B1 & B2). destruct W as (W0 & W1 & W2). unfold zeros in *. rewrite repeat_length in B1, B2.
  split; [split|].
  - cbn. split; [rewrite repeat_length; reflexivity | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite repeat_length. split; [lia|].
    intros i Hi. rewrite ?repeat_length in Hi. rewrite nth_error_repeat by lia.
    specialize (B2 (Z.to_nat k + i)%nat ltac:(lia)). rewrite nth_error_repeat in B2 by lia.
    replace (A + Z.of_nat (Z.to_nat k + i)) with (A + k + Z.of_nat i) in B2 by lia. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    specialize (W2 (k + i) ltac:(lia)). replace (A + (k + i)) with (A + k + i) in W2 by lia. exact W2.
Qed.

Lemma u32s_zero : forall n, u32s (repeat (Z_to_bv 64 0) n) = repeat (Z_to_bv 8 0) (4 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat u32s]. rewrite IH.
  replace (4 * S n)%nat with (S (S (S (S (4 * n)))))%nat by lia. reflexivity.
Qed.
Lemma u64s_zero : forall n, u64s (repeat (Z_to_bv 64 0) n) = repeat (Z_to_bv 8 0) (8 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat u64s]. rewrite IH.
  replace (8 * S n)%nat with (S (S (S (S (S (S (S (S (8 * n)))))))))%nat by lia. reflexivity.
Qed.

Lemma zeros_u32arr : forall segs (m : mem) A n, rw_cells segs m A [CB (Z.to_nat (4 * Z.of_nat n)) (zeros (4 * Z.of_nat n))] ->
  u32arr segs m A (repeat (Z_to_bv 64 0) n).
Proof.
  intros segs m A n [[_ B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  assert (E : u32s (repeat (Z_to_bv 64 0) n) = zeros (4 * Z.of_nat n)).
  { unfold zeros. rewrite u32s_zero. f_equal. lia. }
  split; [rewrite E; exact B|]. rewrite repeat_length. replace (4 * Z.of_nat n) with (Z.of_nat (Z.to_nat (4 * Z.of_nat n))) by lia.
  exact W.
Qed.

Lemma zeros_u64arr : forall segs (m : mem) A n, rw_cells segs m A [CB (Z.to_nat (8 * Z.of_nat n)) (zeros (8 * Z.of_nat n))] ->
  u64arr segs m A (repeat (Z_to_bv 64 0) n).
Proof.
  intros segs m A n [[_ B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r in W.
  assert (E : u64s (repeat (Z_to_bv 64 0) n) = zeros (8 * Z.of_nat n)).
  { unfold zeros. rewrite u64s_zero. f_equal. lia. }
  split; [rewrite E; exact B|]. rewrite repeat_length. replace (8 * Z.of_nat n) with (Z.of_nat (Z.to_nat (8 * Z.of_nat n))) by lia.
  exact W.
Qed.

Section JR2.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  Lemma j_v344 : 0 <= 16 * V 6%nat + -4096 * V 344%nat + 3935 <= 4095 /\ 0 <= V 344%nat <= 1.
  Proof using J rc usp.
    ltac2:(KReplay.run1z (kr_t_A_j2pRep2 ()) [] "#$88p%1p%2p%3p'2g0000S10p,1Vg001GS11g002gg004;S12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%>g004ZS13O1O1S14O1S15!s2%6O1S17O1S18O1S19O1S1:O1S1;!sF%<O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$<S1=g0059S1>g005WS1?g0065S1@O1O3S1Ag006Zp,2enp,3inpp,1wp,1Vp,1mp,2mop,1JO7S1Bg007lS1Cg008FS1Dg008fS1EO2S1Fg009FS1GQ!s>$9`S1Hg00:<S1Ig00;PS1JQ1AO1Q11O3Q1EO3dO5g00<fS1Kp,1VQ1AO2Q!#=9$Q11g00>;g00?OS1LQ1Lg00@bS1Mg00B5S1NQ!u?$CHS1OQ!s%,@!uj%PO1S1QO1S1RO1S1SO1g00CmS1TQ17O1O2Q1MQ1Ng00E@S1UQ!sj0!s%/R!sv%V!s,%W!vt,XO1S1YO1Q1TQ1=O1O2O2Q!td'E^S1ZQ!s%0O!s+-!s%%!ty&[O1S1\!x#7]!tw%>Q1?Q!su3!s%+!s`+S1^O1S1_!s4'`O1S1aO3S1bQ1BQ1FQ!wb$Q1HQ1IQ1JQ1b!wS2Q!wN'bO2g00FC!y'EQ1Gg00GTS1c!sa%7O1S1dg00H2S1eg00HOS1fg00Hog00IYQ1V!wR$J7!t'$O1O2S1g!uX$!vp$hO2S1iQ1SO2S1jO3g00Ji!tVCQ17O8g00L9S1kg00LTS1l!vW$d!u@$M0S1mQ!te$ML!t:$!y@,n!s6$VO1S1oO2S1pO2!sZ%iQ1cQ1j!s+$lg00NGS1qQ1Sf0O2Q1aO2i201zpB0120g00NdS1rQ!u1&g00OES1s!w9$cQ1SQ1>O3S1tO1!s9'ig00O^S1uQ!s|$Q1jO2Q1f!sh'S1vO2O3pB1000g00P;S1w!sC'Q1m!uT$!sN$xQ1kQ!ue&v!sB&v!sB$O2!se,bS1y!se0!ta$2!sb$!s4%!sb$l!sb$>!sb0QIS1z!sb,t!u8'j!uK$!sM,oS1{!sM6vQ1i!sM'!vn'v!s+$rQ1gQ1hO2Q!vH,h!vH&|!vH,gQ!vC&hQ1e!sY'S1}O2Q1i!vC,Q1w!sv,!v>%!sN$~!v>-i!sB&i!sB$!uZ'Q1y!s`0h!v90h!s]&l!s]$!v9-Q1z!s],|!t|'}!v4-Q1{!sH6iQ1g!sH,}!s:'!v/%uQ!y$,dO2S20!s4$Y!|l%=O1S2!#3q%]O2S22Q1p!v^0p!v^%23!v^+22!sy'pQ1eQ!sY&S24O!z-$!s6+5!vi1!t%+!vi%!sI$6!vi,25!sB%25!sB$!vi/!s`/p!vi0p!s]&l!s]$!vi2!s]'23!u/'4!vi2!sH55Q2!u',24!s:&1cf5Q1Cg00RUS27g00S;S28!u>'O2Q26eO1!uC+f0O2S29Q1mf0!sH&f=Q1CQ27Q!s]&!yD$Q1~!s]08!u[$f8!sE&fE!sZ1!}8$Q1x!sZ0@!sZ%@!sE&g00S\p,2rc!sK,?!#:+<!s%P!#9$:!sA/`!#8|%2:!#9w4!s$Sg00ToS2;!uE&!xW&!s5'!uN~!uN&ZQ!u<g!w{%C!#4$$O2!z$%p,3usp!}n$S2<eQ2<g00V:Q1nQ1o!|3,n!uj%1>!s<%26!zX%!{$'l!sK'S2=g00VbS2>g00W>!sn%f1O3pB0000i212HapB0121Q2=Q2>!sc'p!|@'pB1121p-0p-0!tz$cQ1cg00WbS2?g00XBS2@g00XnS2Ag00YZS2B!sI%ZCS2!uV%5O2S2DQ!s?$Q!s:&4O2S2EQ!sS+lS2F!s1%[US2!#3k$U!#<+$2S2H!s]'2Q13!s9%IO3!s;'3O2S2JO3O3O3g00\6S2K!{Z$\bS2LQ2@O1!s?$]BS2M!s5$g00]bS2N!t_$!s+,g00^@S2OQ1cf!s{$Pf3g00^^S2QQ1cO1O4f3Q!s2,1!sc'!s8%f3Q!sb%2O2O4O4g00_<S2R!sC$g00_ZS2Sg00`>S2T!s;'`iS2Ug00aHS2VQ2Vg00ahS2Wg00bHS2XQ!sQ&Q2UQ!sG$Q!sB%lS2Y!sB7f5O6g00cPS2Z!sb:d4S2[!ue%d_S2\!vc$[O2S2]g00eBg00eiS2^!s>$hO2!u@$fLS2_O7O7g00flS2`Q2VO1Q2S!t37Q!u-9Q!ta9Q!t\$Q!t?&>O2S2ag00gNS2bQ!tm&QO2S2cO4Q2_O7Q!uq:6O6S2dO7Q!tlCS!v8:h5S2e!u0\SO2S2fg00hYS2gQ2a!t}&O6!t_,!sm@]Q2gg00i@S2h!wf%icS2i!sB$f!v$'@O2S2jO3S2kQ2cO3!t3'8!t3JkQ2b!u$'aO2S2l!sh&S2mO8O8O8g00jF!si,WO2S2ng00jhf0f2!#IY'g00kZf0f2O2!#IQ$g00lF!x2%f1O3O4S2oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__p!sP%8i294__p!sP%9!#4^1Q1kf3Q1mf1!#<P'!#;n&!~D$pf5O2Q1tg00leS2q!#6G&GQ1cf4!#A`'!sS%rf!#@P/lQ2r!vf$!#7&-!#6:,5!s+$6!s+$7!s+$8!s+$9f0Q1mfF!#FE%!t[$?O2fFf?fGf6f5fLO8i2:7__arith!v=$:i2;7__sat15!s7$;i2<!s7&6!s7$<i2=7heq_us!w#%=i2>3H14!s3$>i2?2H0!s2$?i2@2H!sm%@i2A3H1!s?%Ai2B2r1!s2$Bi2C2q!s2%Ci2D3H13!s3$Di2E3H12!s3$Ei2F3H1!sM%F!sk'G2H9!s2$Gi2H2r!t'%Hi2I2q!s2%Ii2J2H8!s2$Ji2K2H7!s2$Ki2L2H!uF%L!tn'M2H!u:%Mi2N1r!s1$Ni2O1q!s1$Oi2P2H!tj%Pi2Q2H!ti%Qi2R2H!th%R!s+$?i2S1H!s1$SQ1df1O6!x4$0!x4$Q1rQ22!#?'l!s%zX!#?GE!s$jS2sO!#Ip,2s!#Ip%t!#Ip42s!#Ip%2sO2S2uO!#Ip&!s6%v!#Ip3!t%%mQ1>!sI&w!#Ip,!#Ps%2v!sB$!#Ip1!s`'!t]%!#Ip&2s!s]&lQ2v!#Ip6!s]$2!#PB&2u!#Ip4!sH2v!#Ip/u!s:&!#Ip%!#HS+!tp%Q2w!#HS%!#I\&!u0&-0!#4@3cQ2?Q2@g00mBS2x!#AS08O2Q2F!s7$!#A0'7O2S2yO3O3S2zQ2xQ2IQ!s^'g00mnS2{!s1%nWS2|!sZ$?Q1_O1O2Q!#Ad$JO3!sY$Jg00o@g00ol!sM$!#[k$g010M!tB$G!sc'O!s%~!s%`_!zvE!s$iS2}O2Q1@Q!#Ei+^O1O2O4!vj&!wc%;O2Q2A!x3'J!s/'{!s+$!wR$!sn$!wM%!sB%E!sE01?Q1W!#FW$~!s{'9O2S30!#FU$O3Q2K!yz%!tC+6O2S31!tF-!sv/SO2S32!xb&!t\5sO2S33!t_0!s{%<O2!s1':O2!tI0O3!s+$!tS$?Q2@!tY$z!zC+!tN1hO2S34!tN&!s?%~!t=$O3!u$333!tu/30!sC12Q2y!sC,1!s='4Q2D!v9'!tp,2Q!#If'O3Q!#Ic%!#IX-!#Ho%4O2f2!#I?0PO4Q!#Hy%!#FSoaQ!#FC+!#ed%2S35!#FH'!#F,[Q!#F$\!xm%6Q!#E{Wh!s+-kQ!#Et%!#D}$YO2!ua'O!ua+7!wR%!sH%]O2O3S38!tI$!sj%!sg$36!s_'PO2O3Q35!#FW7!v#:mQ!#KUv!x$%j!#K:A7O6!x0F!tN:!sy98O6!tiA35!ti$!#I/&!tN]!uvE37!uv+!t`@7!#Jt,?!xj&!tm+S39!tp,X!tps8!tpI8!vR339O7!#L_$!s$%Q2nQ2opB212!#Dk$!#D}$4!#KR$!#KJ$!#KB&T4__x!s@%T!#KH$!#K@$i2U4__p!#Kj$U!#>78!#KC'2O2S3:f4!#?X$!#K>0!#ey-!sO%;!#ex$f3O!#en&!#BU'f5O2f4!#K]03;!#FO%kQ2p!#az$kf:Q1lf6!s?$!#Lt-6O2!s?&!x%+!sD%!#iH'!t[-!sS$!tX$7!tX+S3<!#BU$3<!t'47!t'%7!t'/!#ME9!#MWHT!#M]-!s+$Uf0Q3:Q1mQ1d!#DI&f!#CR$f3f2Q21Q1df1f8f9f:f<f=O=!xI$:!#J0$!#Jk$!#Jf$!#J`$!#JZ$!#JT-!#JO$i2V3B6'!s3$Vi2W2B!#Km$Wi2X2E!s2%Xi2Y2P!yX%Yi2Z2P!#KE$Zo").
Qed.

  Lemma j_top :ABase.al_top L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat.
  Proof using J U rc usp.
    pose proof (j_usp en inp w V m mo J) as (R & M16).
    unfold ABase.al_top, L. rewrite jL_sp0 by exact M16.
    pose proof (pfact_find V _ (PVar 344 0 1) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P1.
    pose proof (pfact_find V _ (PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935))
                                  0 4095) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P2.
    cbn [pfact_ok zv] in P1, P2. unfold two64 in P2.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_V6 _ _ _ _ _ _ J) as E6.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia).
    fold usp in SP, E6. unfold page_round_up_Z, page_size.
    assert (Q : 0 <= 16 * V 6%nat + -4096 * V 344%nat + 3935 < 2 ^ 64).
    { clear - P1 P2 B6 B6'. change (2 ^ 64) with 18446744073709551616 in *. Z.div_mod_to_equations. lia. }
    rewrite Z.mod_small in P2 by exact Q.
    rewrite <- SP. clear - P1 P2 B6 B6'.
    Z.div_mod_to_equations. nia.
  Qed.

  Lemma j_bot : ABase.al_bot L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat - 8388608.
  Proof using J U rc usp. unfold ABase.al_bot. rewrite j_top. lia. Qed.
End JR2.
