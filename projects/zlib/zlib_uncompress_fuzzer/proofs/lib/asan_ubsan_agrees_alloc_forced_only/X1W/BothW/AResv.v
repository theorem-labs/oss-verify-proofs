(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X1W.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanPlan MainExport MainFactsBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase AMalloc_iface ARepInit_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AResv () := KReplay.lz_vm "##_5I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc24bool!sF?lis!t+05Lists7ListDef6Forall00I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS:MainExport5pfact00C!t;~!t;+8!t;$_ok!t<}=MainFactsBoth?both_pure_factsC:!tFx3X1W4Spec?AsanHandoffBoth:!ug%findK!x<~!x<31K!{?@2!sEA!sd-!{^62!sD=8positive!si?!sK,!spH3!tz25Logic2eq!u[>!}7%1I!s`;0C46Std!}0+4List7existsb!y9~!y989!y9%eqb!u`83and01!|>z5BothW=AM!s@%iface4pcov!u{~!u{87resv_of!u^~hW5ABase7AIMG_HII!w4<0C5!y5&6ZArith6BinInt1Z3mul!sC=add!vV~!u:'Resv8!vM$img!t[<2le!sB>t!{g+!sB&:!s,%_dec;Z_lt_le_dec!vB26Specif7sum!#;%7!|p'x!#;C>prod!}892InC!#4G;fst!sC=sn!w@~!w@6litK:!#7uz8AsanPlan2AP5mkind!#7W3!w/&or02!#>c~!#>c'6lentry00K!t<~!t<41!t<~!t<,4zexp04!t:~!t:3!uN~!uN42!zf~!zf5!#<a9or!yP~!yP7!ul~!ul64!ul85False00!}q<1!#G'~!#G'-;both_ledger!#Aj<list01I!#7>&9micromega:ZM!s1';!#8u$!tz$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'!#9E+!su35eKind!#:+<uni!t\?4!{=%!t|F4K!t|L!su77EnvRing5PExpr!#HQA1!t:D3Op2!#Ga3!um3!smJ5!t}E7!t}>N02!wd<8B!v2&C!z5@CZ!sT$Checker_sound!sXA=!sX0C!zI<4find!#CX<pow!usE3C!~]8proj1!sA=2!#@?~!#@?,:resv_named!}f@2!{JF8!v'E!#Pi<6option!t78!sk25!#I}~!#I}%4al_VK!#K5~!#K5%alayout!#O&~thW<ARepInit_kit2LV!#P?~!#P?18a!#N{$k".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AP.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma resv_named : forall V k n kd lo hi,
  In (LMap (ZMul (ZLit 4096) (ZV k)) n kd) both_ledger ->
  0 <= V k <= 34359738368 -> 0 <= n < 2^62 ->
  4096 * V k <= lo -> hi <= 4096 * V k + n ->
  pcov (resv_of V) lo hi.
Proof.
  intros V k n kd lo hi HIN HV HN LO HI x Hx.
  exists (4096 * V k, 4096 * V k + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZMul (ZLit 4096) (ZV k))), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZMul (ZLit 4096) (ZV k)) n kd). split; [exact HIN| left; reflexivity].
Qed.

(* [comment removed for export] *)
Lemma resv_lit : forall V b n kd lo hi,
  In (LMap (ZLit b) n kd) both_ledger ->
  0 <= b < 2^62 -> 0 <= n < 2^62 ->
  b <= lo -> hi <= b + n ->
  pcov (resv_of V) lo hi.
Proof.
  intros V b n kd lo hi HIN HB HN LO HI x Hx.
  exists (b, b + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZLit b)), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZLit b) n kd). split; [exact HIN| left; reflexivity].
Qed.

(* [comment removed for export] *)
Lemma resv_img : forall V, pcov (resv_of V) 0x10000 AIMG_HI.
Proof.
  intros V x Hx. unfold AIMG_HI in Hx.
  assert (SEG : forall b n, In (b, n) (map uns2 (segments_reserved bsegs)) -> In (b, b + n) (resv_of V)).
  { intros b n Hin. apply in_map_iff in Hin. destruct Hin as ([a m] & E & Hin). unfold uns2 in E. cbn [fst snd] in E. injection E as <- <-.
    unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. right. apply in_map_iff. exists (a, m). split; [reflexivity| exact Hin]. }
  rewrite reserved_eval in SEG.
  destruct (Z_lt_le_dec x 241664); [| destruct (Z_lt_le_dec x 839680); [| destruct (Z_lt_le_dec x 864256)]].
  - exists (65536, 65536 + 176128). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (241664, 241664 + 598016). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (839680, 839680 + 24576). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (864256, 864256 + 5947392). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
Qed.

End CANSEC1.
Local Ltac inled := cbn; repeat (first [left; reflexivity | right]).
(* [comment removed for export] *)
Local Ltac pv PF k lo hi :=
  let H := fresh in pose proof (pfact_find _ (PVar k lo hi) PF ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok] in H.

Section CANSEC2. Context {rc : runConstT}.
Theorem aresv_ok_handoff : forall V (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts ->
  aresv_ok (mkALayout (LV V) w U) (resv_of V).
Proof.
  ltac2:(KReplay.run1z (kr_t_AResv ()) [] "#&6Vp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000OS10pB1!s4&mS11g001MS12Q12Q10O1O!s8$mg002NS13g004;S14f2!s?$5iS15O3g007aS16f3g009\S17g00;IS18Q!s%~!s%~!s%Sg00;hO1!s$~!s$bS19g00<GS1:g00<eS1;Q!s%4g00=JS1<Q1<!s4&oS1=!se%>!sz7?Q1:Q!sV&!s\&!s%7!s>;!s%P!tV&@!s,%A!tS,B!tb1C!ts3D!s,%EO1S1F!s2%G!sD,H!sQ/IO3S1Jf0g00>TS1KQ!{v$>nS1LO2S1Mg00?NS1N!s>%?hS1OQ!{z$@DS1PQ1JO1Q15O3Q1LO3dO4Q14f3Q1JO2Q16f4Q17!yrV!s%~!s%~!s%~!s%d9!y91!s$/S1Q!sC=!s$~!s$~!s$;S1RQ!}x,;!}x4!~2+F!sf;SO3S1Tf1Q1MQ!{{$Q!{v$Q1PQ1T!{q64Q1T!{q%5!{q'RO1S1U!#3M0;!s%R<!s%I=!u,'V!u<1W!s/'XO1S1YO1!s$GS1ZO1S1[!u0$!t[2!tp8;!s%I<Q!#4~0!s$MS1\O3S1]f2!wU7]!wU65Q1]!wU%6!#4H]U!t_=^O1S1_!s8/`Q!#9&5!s%8E!s}=aO3S1bf3!u^7b!u^66Q1b!u^%7!u^'`O1S1c!tX$=O1!x34!#8c/dO3S1ef4!t=7e!t=67Q1e!t=%8!t='cO1S1f!ur$IO3S1gf5!st7g!st68Q1g!st%9!wk[f!vg;hO1S1iO1S1j!s;,k!v4,!up$lf6!tz7l!tz69Q1l!tz%:!#;1~!#;1~!#;12k!vZ9!vI%m!sC=!s$qS1n!w\2of7!w\7o!w\6:Q1o!w\%;!#?g~!#?g~!#?g8n!vO?p!sC=!s$uS1q!#5/&!#7p-!#8#1<!s2-D!suArO3S1sf8!xR7s!xR6;Q1s!xR%<!#E;~!#E;~!#E;Sq!va?!s$AS1t!sKE!s$_S1u!#;0BG!s\7vO3S1wf9!xf7w!xf6<Q1w!xf%=!xf'uO1S1x!tL$aO3S1yf:!st7y!st6=Q1y!st%>!y\[xO1!s$CS1z!#4{1{f;!tq7{!tq0S1|!tt%>Q1{!tt%?Q1{f<Q!s?'?!s?$g00B>S1}g00BYS1~g00DIS20f@!#>#%!wH+!#Cq%S2!s'$2g00FAO3S23g00GlS24Q1~Q!s_7!s%>!~N/CO!v&E25!t%LZ!sm?6O3S27Q!u&/g00HGS28!t/$XO1S29f@!#C6$2S2:g00HdS2;Q2:!uTO!s28<Q2!tZ-<!tw=!s$,S2=O2S2>O3S2?!u-0Q28Q!ty%`!ty%@Q2;Q2@!tt0!t3'S2AO1S2BO2S2CO3S2D!sr:c!sr%E!sr$EQ29O2S2FO3S2G!sX:f!sX%H!sX$HQ22O2S2IO3S2J!sX:u!sX%K!sX$KQ1:!tu$S2LO2S2MO3S2N!s`:x!s`%O!s`$OQ!uF%PO3S2Q!sX:q!sX%R!sX$R!x0U;!s>4!s8%=O1!s$QS2SO2S2TO3S2U!t{:n!t{%V!t{$V!wC&WO3S2X!sX:9!sX%Y!sX$Y!wC&ZO3S2[!sX:R!sX%\!sX$\!v/L!#RP7@!umE!s$%S2]O2S2^O3S2_!tg:k!tg%`!tg$`!us&aO3S2b!sX:z!sX%c!sX$c!sX&dO3S2eQ2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2g00IA!#5%$}Q27Q2qQ10Q24g00K1S2rQ25f0!sM$KMS2sf0Q26O2!s7%iS2tf!#5bX;!s%FV!w6E!s$;S2u!tq$LPS2vQ2sf1Q2uO2Q2rQ2uf1O2O2Q!s?%2!s?/!uN%M0S2wg00MJQ10Q10O2S2xQ2x!v4%MjS2yQ2xf0Q20fEO1O3Q24Q2rg00NA!sX%f0O3S2zf4O2Q2sf4g00N^!sA/{O2O2O2i202ivpB0120O2f0Q2sf3Q!u2&O;S2|fEQ!#8a72A!uc/}O1S2~g00PkS30Q25Q2ug00RYS31Q1Ng00S3S32g00TaS33g00VOS34g00X;S35Q29O1S36g00YgS37!z0&Q29g00[SS38O3S39Q33Q35Q25O1Q2~Q30O3S3:O3g00]AS3;Q1NQ32!sL$4Q36Q37!#4w%Q2B!sT&<Q3:O3S3=Q!sU9u!sU%LQ!tA%>!sU&?!sU+g00]!#Y[$Y!uq$3@!sI&AQ3;Q!s+%!s~6q!s~%S!s~&B!s[&C!sU:n!uu&!sU&D!sU&E!sU:k!sU1F!sU&G!sU:f!sU%2!sU&H!sU&I!sU:c!t+1J!sU&K!sU:`!w8&g00_IS3LO3S3M!sZ&N!sZ:U!sZ%=!t1&O!sU&P!sU:R!sU%]!sU&Q!sU&R!sU:9!uf1S!sU&T!sU15!#3N{!s_/WO1!s$cS3U!#D/P<!s%O;!s%I>!tvE!s$US3V!}^&W!wj&X!wj32u!urN<Q2}!t03!#d~1S3ZQ!zb%[!tA&\!tA-:!s:&]g00a7S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2Q31Q3=Q3m!s/$?Q3l!s/$AQ3k!s/'j!s/$CQ3i!s/$EQ3h!s/$GQ3g!s/$IQ3f!s/$KQ3e!s/$NQ3d!s/$PQ3c!s/$RQ3b!s/$TQ3a!s/$XQ3`!s/$\Q3_g00aTS3nQ3]Q3^Q1K!uq%O2O3!s$CQ2y!sS%g00anS3oO3eg00cbS3pg00dBS3qO1Q12Q3qO1g00dnS3rQ10!s3$eLS3s!s3+jS3tg00fNS3u!s;'g9S3vg00gXS3wQ3wg00h8S3xg00hXS3yQ!sQ&Q3vQ!sG$Q!sB$i<S3zQ10g00igS3{!s1%jJS3|O2S3}g00jhS3~Q!sA$Q25O2S40O4g00kOS41O7Q!t&9Q!s}$Q40g00koS42g00lVQ10!sp&!zW&!#xi$43O2g00m9!s:$AO1S44O1O3S45O4Q41O7O7g00mW!t8,xO2S46g00n9f0!#jW,g00nkf0f2O2!#Q3$g00oW!tF$|f1O3O4S47i214__ffpB2121i228__varmap!s8$2i235__wit!s5$!#>s%Q3|!uv$Q2sQ25g0106Q43Q1:Q!t{$2S48O2O2f0i247__arith!sf$4Q3pQ!xL/Q!xG&Q!xB&Q3t!va9!vx?3}Q!w],~O2S49!vJ&!wXB9Q42Q!vw-Q46Q47!v%%!uu%!ul4~!ul&~Q!uZ'!uOK!y2AQ3~Q40!u,'!tV<rQ25!z9&:!tI+4:e!tMa!vY&uO2S4;Q3~g010SS4<!ti&49O3!thGuQ2;!tn$~O2O2S4=!tp,=ef4Q1}!u7%f4O2S4>Q2sf4!#Df%116Q!s8+6O2f3O3f0O4O=i251lpB0125f0O1!#Fr%3O2Q2tf4Q3UO!#G;&!s3'rQ3Uf4!#GT,5!s?/!zu$wQ!#GB&Q!#G=,H!#G=+Q2zf7!xY$f7Q!#Fw&!#Fq06!s|&|fHQ2uQ3ZQ3L!s/$UQ31!#8Z&9Q3[O3!#8k,<!s7$S4!#DK+Q3>!s:&@!s:-@!s:&AQ3;Q4!#DP-B!s@&B!s:-D!s:&!#DI-F!s:&D!s:-H!s:&!#DB-J!s:&F!s:-M!s:&!#D;-O!s:&H!s:-Q!s:&!#D4-S!s:&J!s:-W!s:&!#D,-[!s:&L!#<%0!vM$^O2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[!#;y$4?Q4[!s/$@Q4Z!s/$AQ4Y!s/'X!s/$BQ4W!s/$CQ4V!s/$DQ4!x=$4EQ4T!s/$FQ4S!s/$GQ4R!s/$HQ4Q!s/$IQ4P!s/$JQ4O!s/$KQ4NQ3nQ4LQ4M!#;k&[!#;kD!#;i&[Q3oO3e!#64}4;!#6%H;!#6%Tu!#6%%u!#6%S!#8Ra3!xg$\!uOI\!uOT3Z!uO%3Z!#8Rp;!wV1!#6hAuO2S4]!#6`+]!#8Rg3!|[$^!tX$<!xg'\!#8MG3UQ2;!#5`$!#8M$_!tk,_ef7!#8M&u!#6W+3UO2f!#86'62l0pB0126!#87&3Uf6!#6a&3UQ3VQ30!t6$6!#6a0W!#6a2WO3S4`!#6a0!s:$a!#6a0!s:$bQ3;Q!s+%!#6a+!s@$c!#6a0!s:$d!#6a0!s:$e!#6a0!s:$f!#6a0!s:$g!#6a0!s:$h!#6a0!s:$i!#6a0!s:$j!#6a0!s:$k!#6a0!s:$l!#6a0!v91:!s7&^!wh%mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4!z&$vO2S4wO2S4xO2S4yO2S4z!#6[%`Q4z!s/$aQ4y!s/$bQ4x!s/'w!s/$cQ4v!s/$dQ4u!s/$eQ4t!s/$fQ4s!s/$gQ4r!s/$hQ4q!s/$iQ4p!s/$jQ4o!s/$kQ4nQ3nQ4lQ4m!#6R&W!#6RB!#6P&W!#6P~!#6P$^!#4#H^!#4#TU!#4#%U!#6P~!#6P7VO2S4{!uOI{!uOUV!uO&V!#6Pp^!wV1!#4k@!#5Q$|!#4c+|!#G|h6O2!#6M,^Q4{!#GtH6Q2;!#5L$!}c%}!th,}!#6M+3U!#E~,6O2S4~f0g011Q!#H:%7O2Q4~f6O3O4O=!#6^+i271sn2111127000211125!s'$!t5$7!#HB+!sL?i282Hx!sR$8i291!s1%9Q27e!tp$?Q2pg011lS50f@Q1U!#`?$Q2:Q2>!#7l0O!#7l2OO3S51!#7l0!s:$2!#7l0!s:$!sb$53!#7l0!s@$4!#7l0!s:$5!#7l0!s:$6!#7l0!s:$7!#7l0!s:$8!#7l0!s:$9!#7l0!s:$:!#7l0!uU1S!s73W!s73[!s73:!s7&^!#KT$!y+$5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5E!#7Z$51Q5E!s/$2Q5D!s/$3Q5C!s/'B!s/$4Q5A!s/$5Q5@!s/$6Q5?!s/$7Q5!x-$58Q5=!s/$9Q5<Q3nQ5:Q5;!#7?&O!#7?<!#79&O!#79%10!|~3g013^Q10f1O2S5F!},'g014<S5G!}29!#5AV!#Y~$[!}`$g014`!s6$!vp$H!#5KG5H!#6'+1\O2!#5S'g015CS5IQ3w!#7-_!tVW:Q3YO1S5J!t^-S5KO8!#3~:i2:4__x1!}z$:Q10!#7I%1[f0O2Q2rf!uT&2!#7b'f1!s?%1Q!t5$2S5L!$_1$pB112:f0fAQ1UO1S5Mf;O2!#7}J!#[Lb!x%$N!vQIN!#LIT=!#LI%=!#:N2!{&5Q!zv,!tV@g015e!zK,29O2S5OQ5HO3S5P!xq$P!#9,A!w}%S5Q!sg$r!#|y%0O2S5RQ5RO2!wZ%S5Sf0Q5MO1S5T!u-d!#:w%5PQ5NO3S5U!ty$U!tyH!tv';Q5R!wz&VQ5V!tw'Q!tm+2rQ2>Q2>O2eO;Q1}Q2DQ2oQ!#9I$`Q2BQ3LQ2@Q2C!#9I0M!#9I2MO3S5W!#9I0!s:$X!#9I0!s:$YQ3;Q!s+%!#9I+!s@$Z!#9I0!s:$[!#9I0!s:$\!#9I0!s:$]!#9I0!s:$^!#9I0!s:$_!#9I0!uA1Q!s73S!s73W!s73[!s73:!s7&!#9F,O2S5`O2S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2S5i!#9C%WQ5i!s/$XQ5h!s/$YQ5g!s/'f!s/$ZQ5e!s/$[Q5d!s/$\Q5c!s/$]Q5b!s/$^Q5aQ3nQ5_Q5`!#9:&M!#9::!#98&M!#98;!{+/!#9#t?!#Ca$!#7B'S5j!#7EMa!#7=,Q!#8p&!#7E>!~>'kQ!#7@+?!~>%l!#7C%aO2O2Q!#7&0S5m!#7,$`O1S5nf:!#7,~!#7,0BO2S5o!#7,Ho!#7,TB!#7,%B!#7,1S5pQ5QQ!#5>$nO1S5q!#5>noO3S5r!xh$r!#79Is!#5A0!v6$tQ5t!#7:+uQ!ts+2rQ2CQ2C!#5D+GQ2n!#5D%c!$&3$Q2EQ2F!#5D0J!#5D2JO3S5v!#5D0!s:$w!#5D0!s:$xQ3;Q!s+%!#5D+!s@$y!#5D0!s:$z!#5D0!s:${!#5D0!s:$|!#5D0!s:$}!#5D0!u,1O!s73Q!s73S!s73W!s73[!s73:!s7&!#5A/O2S5~O2S60O2S61O2S62O2S63O2S64O2S65O2S66O2S67!#5>%vQ67!s/$wQ66!s/$xQ65!s/'4!s/$yQ63!s/$zQ6!s\%{Q61!s/$|Q60Q3nQ5}Q5~!#55&J!#558!#53&J!#53~!#53=!$Kc$!#581!#55Md!#55Y68!#55,!tS%!#ET,d!#57669!#57$cO1S6:f9!#57~!#57%5O!v0IO!#5+T9!#5+%9!#5+26;!#5+'6:O1S6<!#5+nOO3S6=Q3~Q6=!#5+H6>!#5+09O2S6?Q6?!#5+'6@Q!ts+2rQ2FQ2F!#5++JQ2m!#5+%f!$6$$Q2HQ2I!#5+0H!#5+2HO3S6A!#5+0!s:$B!#5+0!s:$CQ3;Q6C!#5+0!s@$D!#5+0!s:$E!#5+0!s:$F!#5+0!s:$G!#5+0!tq1M!s73O!s73Q!s73S!s73W!s73[!s73:!s7&!#5%1O2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6O!#4~$6AQ6O!s/$BQ6N!s/$CQ6M!s/'L!s/$DQ6K!s/$EQ6J!s/$FQ6IQ3nQ6GQ6H!#4u&H!#4u6!#4s&H!#4su!#BKOI!#4<ZP!#4<%!#BA'I!#407Q!#40$fO1S6Rf8!#BA~!#BA0!x`$S!#4;G6S!#4;T2!#4;%2!#4;3T!#4;+RO1S6U!#4;m6SO3S6VQ3~Q6V!#4;IW!#4;0!v6$XQ6X!#4;+YQ!ts+2rQ2IQ2I!#4;+NQ2l!#4;%u!$HZ$Q2KQ2M!#4;0>!#4;2>O3S6Z!#4;0!s:$[!#4;0!s:$\Q3;Q6\!#4;0!sy1D!s73F!s73H!s73J!s73M!s73O!s73Q!s73S!s73W!s73[!s73:!s7&!#4/3!#4;0]O2S6^!#3u%ZQ6^Q3nQ6[Q6]!#3?&>!#3?&!#33&>!#33~!#33Fv!#33X!#302v!#305!#3,$uO1S6_f4!#3,~!#3,0LO2S6`!#3,H`!#3,TL!#3,%L!#^O2!#3&'_O1S6a!#3&n`O3S6bQ3~Q6b!#3&G!#3#0!v0$cQ6c!#\]'!tm+2rQ2MQ2M!~|,QQ2k!~|&x!$U/$Q2OQ2P!~|1<!~|3<O3S6d!~|1!sK1@!sK&e!~y$e!~y1<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~y3<!~yDO2S6fO2!~m$dQ6f!~m'<!~m%!~k'<!~k&5kQ!#Wn&xO1S6gf3!|L+!#UE,6gO1S6!$D\&5sQ5uQ!s5+2rQ2PQ2P!xF,UQ2j!xF&q!$Xx$Q2RQ2T!xF1B!xF3BO3S6i!xF1!s:$j!xI1!s:$k!xI$k!xI1!s@$l!xL1B!xL3B!xL3B!xL3B!xL3B!xL3B!xL3B!xL3B!xL3B!xL3B!xL3B!xL>S6mO2S6nO2S6oO2S6pO2S6q!#8P%iQ6q!s/$jQ6p!s/$kQ6o!s/'n!x|$lQ6!$'_'B!#E+0!y+'B!#8q~!#8qFr!#8qhrO!#8q:qO1S6rf5!#8q~!#8q0SO2S6s!#8qHs!#8qTS!#8q%S!#8q;rO1S6t!#8qnsO3S6uQ3~Q6u!#8qU!v0$vQ6v!#8q+t!#3Q,TQ2T!#3Q+XQ2i!#3Q%n!#`2&VQ2W!#3Q0D!#3Q2DO3S6w!#3Q0!s:$x!#3Q0!s:$yQ3;Q6y!#3Q0!s@$z!#3Q0!s:${!#3T0D!#3T2D!#3T2D!#3T2D!#3T2D!#3T2D!#3T2D!#3T2D!#3T2D!#3T2D!#3T;S6|O2S6}O2S6~O2S70O2S71O2S72!#3W%wQ7!s/%xQ71!s/$yQ70!s/&6~!s/$zQ6}Q3nQ6{Q6|!#3`&D!#Qf2!#3b&D!#3b%68Q!#\G&nO1S73f6!}C+!#Z%,73O1S74!s?'>Q6@Q!s5+2rQ2WQ2W!y=,[Q2h!y=&9!#XC&YQ2Z!y=1S!y=3SO3S75!y=1!s:$6!y=1!s:$7Q3;Q77!y=1!s@$8!y=1!s:$9!y=1!s:$:!y@1!s:$;!yC1!s:$<!yF1!s:$=!yI1!s:$>!yL1!s:$?!yO1!s:$@!yR1S!yR3S!yR3S!yR-S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7M!yg%75Q7M!s/$6Q7L!s/$7Q7K!s/'J!s/$8Q7I!s/$9Q7H!s/$:Q7G!s/$;Q7F!s/$<Q7E!s/$=Q7D!s/$>Q7C!s/$?Q7BQ3nQ7@Q7A!zN'S!$?i@!z\'S!z\'PQ!#Vs&9O1S7Nf=!z\,!#TJ+7NO1S7O!s?'WQ6YQ!s5+2rQ2ZQ2Z!z\,_Q2g!z\&R!$oR$Q2\Q2^!z\1Q!z\3QO3S7P!z\1!s:$Q!z\1!s:$R!z\$R!z\1!s@$S!z\1!s:$T!z\1!s:$U!z\1!s:$V!z\1!s:$W!z\1!s:$X!z\1!s:$Y!z\1!s:$Z!z\1Q!#5,2Q!zY3Q!zY3Q!#5,/S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7f!zV&PQ7f!s/$QQ7e!s/$RQ7d!s/'c!s/$SQ7b!s/$TQ7a!s/$UQ7`!s/$VQ7_!s/$WQ7!x=$7XQ7]!s/$YQ7\!zM$ZQ7[!zM'Q!zM?!zK'Q!#Be~!#BeFS!#BehS!#Be;RO1S7gf<!#Be~!#Be0!y3$h!#BeG7h!#BeT]!#Be%]!#Be:7gO1S7i!s<&!#Bef7hO3S7jQ3~Q7j!#BeU!v0$kQ7k!#Be'!tm+2rQ2^Q2^!#4p+bQ2f!#4p%k!#Be&`Q2a!#4p0F!#4p2FO3S7l!#4p0!s:$m!#4p0!s:$nQ3;Q!s+%!#4p+!s@$o!#4p0!s:$p!#4p0!s:$q!#4p0!t]1J!s73M!s73O!s73Q!s73S!s73W!s73[!s73:!s7&!#Bh5S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7x!#4R%lQ7x!s/$mQ7w!s/$nQ7v!s/'u!s/$oQ7t!s/$pQ7sQ3nQ7qQ7r!#3}&F!#3}4!#3s&F!#Bv4kO1S7yf7!#Bv7yO1S7z!s?'!#Bv$z!yN-aQ2a!yN,eQ2e!yN&z!yN'cQ2dQ3n!yN-9!yN3!s71>!s73@!s7$S7{!yH${!yH1!sQ1D!s73F!s73H!s73J!s73M!s73O!s73Q!s73S!s73W!s73[!s73:!s7&!#Z}AO2!xC'9O2!x5,9!x55zO1S7|f2!x58|O1S7}!x51}!x5-dQ2d!x5$S7~Q7~O4!s$=Q24Q!#5c%!%I\0!$@y$g016HS80g01!s'$9]f@O1f?f>O3S81Q1_!{r$82Q2;Q82Q2=!uN%!so4Q80Q81Q1h!sV%3!sV$3Q2B!sVBi!sV%4!sV$4Q29!sVBj!sV%5!sV$5Q22!sVB!%Q8Lz!%-/0!%-=186!tG%7!tG$7Q2L!tGD86O1S88!s^%9!s^$9!v/Et!sV%:!sV$:Q2S!sVBp!sV%;!sV$;!v_EQ!sV%<!sV$<!v_E!$c~$8=!sV$=Q2]!sVBm!sV%>!sV$>!t^E8!s%T88!wp?!wv'?!tV%@!tV$@!tV'!tSl!s%~!s%~!s%,8?!vcE!s$~!s$I!x0$A!x0$A!x0&O!#6z=eg01;JQ81!xR&O2ei2;3H1!#BM$;i2<3H1!#D'$<i2=2H9!s2$=i2>2H8!s2$>i2?2H!#C+$?i2@2H6!s2$@i2A2H!$`P$Ai2B2H!#X>$Bi2C2H3!s2$Ci2D2H!#7w$Di2E2H!tG%Ei2F2H!tF%Fi2G1H!s1$Gi2H2PFpB012Hi2I1U!s1$Ii2J1w!s1$Ji2K1V!s1$Ko").
Qed.
End CANSEC2.
