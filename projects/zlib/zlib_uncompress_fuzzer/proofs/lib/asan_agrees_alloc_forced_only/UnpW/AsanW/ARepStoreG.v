(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase ABytes ASecFacts AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepKit ARepFrame AKit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts APrimFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_aalloc2 F_aalloc F_amalloc_icpt F_amalloc_arep F_amalloc_tailg ARepStore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepStoreG () := KReplay.lz_vm "##IyI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!t6@1!u6,4Init5Logic2or!u2>3add!tHG!t&93and00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW5ABase7AIMG_HIC<!t8}:ARepStoreG7CANSEC16KindsG7kfactsGC9!tLr3Lib8RunConst4ATOP!wn=sub!z?=ge!tjt4Spec9AsanEmbed4shad!yv9eq00!v9x5Frame=disjoint_fromK!tQ19Datatypes4list02I!sF<prod00K!sFA1!wG=mul!tKB1K!|2<!|M94True!v[v6Common7RunDraw:atop_rangeI4!uU&9micromega:ZM!s1';!uj%!tQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!w2<3nat!sEC1!u2N1I!xDA!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<6option!yF8!tW24!t7F6!smE3!x}<8B!sm&!sH6!|R-CZ!sT$Checker_soundK!#8n:!|r>bool!#7=>!sF$1!tZA=!tZ0!sR6!|d&4find!y%D!#40%5!sOK7!w4E5!zFI4!tAK4!tA>3Pol!#:%-!#DW53!t]I!{:G1!#D'~!#D'$4sclr!t5~!t5'iclr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Notation Wn sp t c AB UB PGE n nodes store :=
  ([(sp - 4096, sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2792); (t + 2800, t + 3169);
    (UB - 16, UB + n); (AB, AB + 16); (shad UB, PGE);
    (ADEPOT_LO, ADEPOT_HI); (nodes, nodes + 1048576); (store, store + 8388608)]%Z) (only parsing).

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->      (* [comment removed for export] *)
  exists k, 0 <= k <= 1 /\ 6807552 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma aobj_int : forall a n, aobj a n -> 0x10000 <= n ->
  6807552 <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ 6807552 * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.
Section KindsG.
Variables (sp t c AB S UB PGE n nodes store res ctx lo grz ssz : Z).
(* [comment removed for export] *)
Definition kfactsG : Prop :=
     (ATOP <= lo /\ lo <= sp - 4096)
  /\ (sclr t 4096 /\ iclr t 4096 /\ 4096 <= t /\ t + 4096 <= ATOP)      (* [comment removed for export] *)
  /\ (1 <= c <= 30)
  /\ (17594333495296 <= res /\ res + 137439023104 <= ATOP)
  /\ (res + 4096 <= AB /\ AB + S <= res + 137439023104 /\ UB - 16 >= AB /\ 1 <= n /\ UB + n <= AB + S)
  /\ (2201439137792 <= shad AB /\ shad UB = shad AB + grz /\ 2 <= grz /\ shad UB + 1 <= PGE /\ PGE <= shad AB + ssz
      /\ shad AB + ssz <= 17594333495296)
  /\ (sclr nodes 1048576 /\ 6807552 <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ 6807552 <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ 6807552 <= ctx /\ ctx + 65536 <= ATOP).
Hypothesis KF : kfactsG.

Ltac kind := pose proof KF as KF'; unfold kfactsG, AIMG_HI in *; unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF';
  destruct KF' as (F_lo & F_t & F_c & F_res & F_slot & F_sh & F_ns & F_ctx);
  cbn [disjoint_from]; repeat (split; [lia|]); first [lia | exact I].

Lemma KG_img : forall A k, 0x10000 <= A -> 0 <= k -> (A + k <= ADEPOT_LO \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI)) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#$ifp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Og001mS14O1O1S15!s,%6O1!s$'S17!s/'8O1S19!s4':O1S1;f1O2Q!tQ$2RS1<f1O2g0030S1=!s=%3JS1>f3f2O2S1?Q12!tH/3gS1@!s7'@Q!s20!s//!s+2!t{&A!s,%B!t{,!s$;S1C!tf$4LS1DQ11!tU/!t>1!t;2!s5/!s%23!tV+EO1S1F!tRC!s$'S1Gf3!vS$Q1?g004gO2O2O2p,2KFg006QQ1D!s%$1g008OS1Hp,2rcO1p,2lo!s`$!s0$g00:2S1Ip,2sp!uH$!wg$JO2S1KO!w6$L!sq'=!t=$>p,1tQ!sH%M!uz4!s%;!uh/@!s%L4!ud'N!u};O!s1,P!sJ9!sC%Q!vK&!t}J!u-5!s%J9!tS=!s$IS1Rp,1t!wA%S!x4+Q1J!s=%S1T!wP'MQ1;!uMT!u%53Q1AO1S1U!tkE!s$%S1V!tq'O2!tm$T!t^'!y|'!u5%W!s,%X!u<-2!xC$p,1c!zB&1c!u4'!xR$S1Y!s[%Z!s[-Rp,3res!ub&>!s4%!z9O!s283Q1:!uI,[O1!s$F2S1\!u\/S1]O2S1^!t{-!tm+J!}E$AB!vB&!sA%2ABp,1SO2S1_Q1\O2S1`Q1Dg00:OS1aQ!}@$UB!uS$6O1S1bO2S1c!so2!vd+n!v2,2UB!s7%S1dQ1_!vd%e!s,%fO2S1g!wM1!vYJ!y:+@!s%F!s_/7!vmF!s$BS1hg00:kS1i!uw%1!uy$g00<PS1jQ10Q!s@$UBO1Q1>Q!sM+p,3grzO2O3!ug1!#6j%k!sF'!w_+!sn/!v{%O2p,3PGE!sK'!s4%!t43sszO2S1l!wM&lQ1R!{}%S1m!s/'n!w>'!#6>'5nod!{#&[!y\%oQ!#4P'R!sF'!sd%p!tr'V!s>,S1q!s<'o!zL1r!t72store!x]1!{O,2S1s!tF1!sU$!tF%t!tF/!s>&!s6$s!t@1u!u]'v!s,%w!tP13ctxQ1;O2S1x!t:03ctx!#3F'!t5%!s9%!s4$x!#3Q0O2S1yO2S1!w4${O2S1|O2S1}O2S1~O2S20g00<jS21g00>SS22g00?3!y8$0O2S23g00?SS24!s9%Q1Kp,2spO4Q22Q23Q!s?,>!#;%'!vT/!#>^'S25O2g00@3S26!#4m-!s%+EO1S2!{d+S28!u6$29Q1>Q29!sU$5O1S2:O2S2;!tP7!tM5!}E1!t+'S2<O1S2=!|@-2>O2S2?!sk8@Q!sQ1@O2S2A!tOL@Q2<!se,O1S2BO2S2C!sV/@!u#73Q!#9R6S2DO2S2E!tN6cQ1d!s=4!}'$!#6B&Q1bO2S2F!sc6!~#'!}u&!sG5CQ1G!t+6!}K'o!sB7!|V&sO4g00@PS2GQ23O1O3!s$5S2Hf6f5O3f0Q1LQ20!{H$XQ1~Q21Q2Hf:f9!sC%!s:$1DQ1ZQ1}!sC&>f=!sC%!s:$1DQ1^Q1|!sC&BfA!sC%!s:$1DQ1gQ1{!sC&FfE!sC%!s:$1DQ1nQ1z!sC&JfI!sC%!s:$1DQ1wQ1y!sC&NfM!sC%wQ1yg00A0S2I!}z+fQfPO2S2JQ1K!#=J%2spfQ!}s+!sN$2JQ29!}s%2;!sC%S2K!sF1?!sF&A!sF'L!sF1C!sF&E!sF'M!sF0!#>q%Q1d!sF'N!sF/!#;i'1Q2F!sH'O!sh1!y2'!u>&3PG!t:+P!sP1!tZ&1G!sF'Q!t:1!#71&!sK$o!sK'R!sK2!#66/!sK'Sg00AKS2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2g00AgS2]!#5i%!#62&!#FKR!s%;!#=\1!#Go=!s$CS2^!#7`-!tt$!s5'!t~|!s%/O!trE!s$D2S2_O2S2`p-0!s%%!#3A&!s%'22g00CRS2ag00D>S2bg00DjS2c!#SX$ESS2d!s1%F<S2eQ!s%'g00F[S2fO!vJ$gO1S2hO1S2iO2S2jQ!sf$Q!sa$Q2hO2S2k!s:1gO2S2l!s:1eQ!sv$2S2m!s9'fO2S2n!#4<$oO3S2pO3g00G:S2qO2S2rQ22Q2aQ2rQ2GQ2a!#4x$S2sg00GfS2t!s:$g00HFS2u!sy$u!uE%HdS2vQ10f4O2S2wf2g00IBS2xQ10O1O4S2yf1!sT%Q!sO%5O2S2zf3Q!sJ+O4g00I`S2{!s7$g00J>S2|g00JbS2}!s;'KMS2~g00KlS30Q30g00LLS31g00LlS32Q!sQ&Q2~Q!sG$Q!sB$MPS33!sB:N4S34!u?%N_S35!tt$^!|n$OBS36g00OiS37!xU$5O2S38!t{$PLS39O7g00PlS3:!t+7f7O6S3;!sK$QPS3<Q3!sH$|!sS7Q!u49Q!u/9Q!u&$Q38Q36Q!tk&EO2S3=O4Q39O7!s^B=Q!uP$R2S3>!s7$!si%!#Sf%2S3?Q!v%%1JO2S3@O3S3A!t%&O7Q!uAAg00RUS3B!uFTg00S9S3C!t`-4O2S3D!s4'!#H~%2O3S3E!uq$!ts%CO2!tk&S3F!vh<!wk98O6S3G!vNB!t;/VO2S3H!t>+IO7O7S3J!v3+!uoV!t/'!w%'!tz;9O6S3KO7O8O8O8g00S\!sN+3!w~$Lg00T>f0!}<$U0g00UJS3Mg00UjS3NO2Q1jQ!s6$VJf0f2O2Q3NO3dg00W6!uU$<f1O3O4S3Oi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8i294__p!sl%9i2:4__p!sl%:!#71;!#;Q$2^f3O2f5!#Jn&f4!s2%1f5Q1If3!{A$!#@@$!#@e&2f3O2S3P!yg$S3QQ1Df8Q11Q3P!xe&RO2O2S3S!sZ,3f!za$TQ1If5!sz&f:O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0!#B8'S!#?a'SO2S3UQ2_p,2l!#OP,!sN%RfSf1fKfOO;i2;7__arith!we$;i2<2H2!s2$<Q2IQ2KQ2\Q!#?#+!#:z:!#8e%bQ!#:h&WUS3V!s1%X>!sH$8O2S3W!#9s,eQ2iO1S3XO1S3Y!}f%Z!#:A/3XO2S3[!s:'jQ!#::%3\O3Q2qO2!tF2Q!tA$Q3WQ3[O3!s]-!s/%l!sf+]!sf;Z!s[4kQ2mO3S3^O3S3_!tFC!uT+3Y!#41$!sG'[Q!sh%`!sh+!#<-+O3O3Q!#<&%!#;I&yf1!#;N%!z+$aO4Q!#;=%!#8io!#4[$!#W`&Q36Q38!#8kH8!#5C,Y!#6X'!#8EC!#6vQ6O6S3b!s[<!s=:;!#6]X!#9I$?Q3@O3!uT-;O2S3c!v4IH!s^$?!#8F'dO7S3eO7Q3G!v;H!u,:F!xL_G!xG&D!td+fQ!#:/&g!t`D!t/@c!t#2h!#:~fC!wS1!#BK$5O2O3g00Xg!z<'!s>%8O2!~1%i!wgI!s}%i!se':!}Z$!u;/!#;~&O8Q3LQ3O!#:v$!#:j$!#:a$!#:Y$!#:Q$!#:I$!#:A$!#:'$!#9{$!#9s?!#eb-!#qD%f3!|T%2Q1Df5!sI$Df6!#97,!#BB%j!#l%+Vf3!#:9$f7!#:?&3Q!t''G!#=K$R!s@%1Q1;!t7%!sv'!#;,%>Q1>f6!v|$Q26f7!vn%2S3k!s]&>Q3k!vD$f4O2!#:N9!#:TB!#:N3WQ1TQ1Sp,1cp,1tfRfSfCfGfOfQO;!#9~$!#9x,LQ2[!#9xB!#75'3`!#7F13_!s73]!s73\!#777S3l!#7:2vQ10f!v=$mf1Q3aO4S3n!#7=Z!#5F85O6S3o!#5FRbQ!#3j$;!~3%p!~3D!~UE!~$n!}z+>!}b$!}]N!s`+@!}]<!}[R!}UDDf!#li$Df4!#Cy,!}4$!}1/!xt$q!}4$5!|@%r!sU,1!sE%s!#DP%!#j0'Gf1O2S3uQ11Q3s!#D[%!#iu$3w!}\&!s3$x!sr&3TQ1>f5!vX%!}G&f5!v,$!~[%!}@L!}:>!}6%!}4%9S3y!}74MQ2Z!}7C!|;-!{yF!z_~!z_`B!z_\D!z_~!z_03rQ3wQ!y85B!y81D!y8aQ!xu6NQ2Y!xu9!#Mw82s!#6>2!s+%!#Zl$f2!s6'wf5!#[%-!#[L+!sO&3!s6'z!sO/S3zO4!#G;y!#VY,27O2S3{!#DA+!#Va$FO2S3|!y@+!#E]<!tMW!#Yb$!#YR'b!#M0$}g00YJQ!tD-G!y{$!#H?[!#DhERO2S3~!un${!tE+K!#FEv!#;T8:O6!#F$&40!~Ng}!#Y1A;O6S41!}qZ!#D/$7!}}5i2=4__p!sR%=i2>4__p!sZ%>!|SB!#90$3jf4!#DI-aQ1If2!y1$f4O2f6O!$/y+1Q1Rf4O2S42f8!#DE,f:!#D='!#3@'If5!yv%2f<!#W3f!s+$=!s+$>f0!tZ$dfSO2Q3UQ1]Q1eQ1`!$-I%3resp,2UBfRfSf;f?fOO=!#3z3OQ2X!#3z;!vG0!#T?+pQ2qO2S43!s:&43!#Ca-!#4B13mf!#4M1wf4!#3l+!#hL0!#3s~!u=$@Q15O1O2S44!#3x+!#P[&Q3b!~Kz!~@$44!t6+;!t6F!#cPg!#S-'45Q!#c8$S46!#N9i!|z$!|i=!|f'2!|Q%Q1DQ4!|W$Q!#`F'3Tf5!#`5W!{z6!{t%2F!{t/f!{l+A!{l/!#Lp4PQ2W!#_jE1!#_m2!#]\'g00Z1!s-&Z!s-%[;!#[:&2kO3Q2o!|'%!|H$7!|H'7!|H>!s+/3!#=1/f2!s2-!#=d;!s6&5Q2wO4!|l|!#:f$h!#XP%!|t%NO2S48!#=SB!s}@?g00[Y!}s&48!t$'6O2S49!#Dq,!u%]k!u%%49!}L/!#>,/46!#:@l!#9vA1h!#V<$DQ1jQ10f2Q3T!$;%+kf4!#Lu&!#9f%tQ1Df7Q!#LJ$!|\'P!#:4$:f9!|_4!#ihV3PGE!|\+m!$<G$!$;i+!$'9+!|h$7fOO:!|f4QQ2V!|f3!un&!{^&!#8|7!{B'!zoD!#A<Sf!#?~:4O6!xj0!t%>fO7!y-N8!xb-!#Qu&0!$Ru$C!#?7+Gf0O2f!xN/3u!x3-!x,18!#>8%>fSfRO2Q1VO2!wK$OO4!wI4RQ2U!#=wE!#5-+o!#4R%;!#4R&;!$#p/4<!#Q>N!wM:!#Yv<dQ3b!#fFx;!#Fg%!xQC45!#Io$!#PhbB!#;e=!#XR%3q!#a'$!~1,6!~1-4:f8!~#H!#;T;1o!}v+vQ1p!$52&!yB$3fOO9!yD4SQ2T!#Q9>!u@3!x|~3!#_]$!#O`SG!yr?K!#81$!yxG!#L~D45Q!#L9&!y@fB012>i2?4__p!#9=$?i2@4__p!#9E$@!wQB!yk&f4!#L4&f6!yz&7!#9/$!z$19!z$1;!z$[!s+$>!s+$?!s+$@!z:&s!z:+uQ1tQ1rQ1q!zC%store!zC+<!zC1!z:-!#8r4!#8g$Q!$3e+\@!w`7O5!wV;Q2Tf0!t?/!#AP$!s$1!$As%QfPO3ei2A5F_ctx!wK$Ai2B4F_ns!s4$Bf1f0O2n211100001012!s/$00!sF$<i2C4F_sh!s4$C!sTED6F_slot!s6$D!sVEE5F_re!t[%E!sUEF3F_c!s3$F!sS'0!sS<G3F_!tW%G!t$EH4F_lo!s4$H!t%=!vw&5f4!vw$I3KF'!wM$IpB!st&!s++i2J1k!sw$Ji2K1A!s1$Ko").
Qed.

Lemma KG_low : forall A k, 2147450880 <= A -> A + k <= 2148301824 -> 0 <= k ->      (* [comment removed for export] *)
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma KG_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma KG_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= shad UB \/ PGE <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#%#np%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Cg003gS14Q!s%&3Q!s2,!s%Bg001mS15O1O1S16O1S17O1!s$7S18!s1,9!sJ9!sC%:f1O2Q!u>$3JS1;f2!s7%2Q!uBF!s%-4!s%R!s}J!ub&<O1S1=O1S1>!u3/?!s/'@O1S1AO1!s$aS1B!v&'2RS1Cf2O2g0030S1DQ11Q1;f4f3!s:$:kS1Ep,2UBO!v^%p,3PGEf4O2O2p,2KFg006Qg004LS1FQ1F!s~%8OS1Gp,2rcO1p,2lo!sc&2log00:2S1Hp,2sp!wG$!uL$IO2S1JO2O2S1KQ!sq&!t]&p,1tQ!sH%LQ1:!sr$Q1Bp,1tO2O2!sT'1Q1I!s:%S1M!sc'L!xR1!v[&S1NO1S1O!sq&!xtM!xP;4!x2+PO1S1QO1!s$IS1R!u='!u?&M!u,'!v^'!sB%S1SO2S1T!uc-2!tB$p,1c!v|&1c!uA'!|>$S1U!s`%V!s[-Bp,3res!uo&;!s4%!uxL4!s2:3Q1N!uI,WO1!s$F2S1X!u\/S1YO2S1Z!t{-!tm+I!z+$AB!vB&!sA%2ABp,!v5%[Q1XO2S1\Q1Fg00:OS1]Q!yz$UB!uS$>O1S1^O2S1_!so2!vd+n!v2,2UB!s7%S1`Q1[!vd%a!s,%bO2S1c!wM1!vYJ!yG+4!s%F!s_/?!vmF!s$BS1dQ!~%$A!~%&Fg00<PS1eQ10Q!~C+Q1;!sM,p,3grzO2O3!ub1!{P&f!sF'!wZ+!sn/!vv%O2!#38$!sK'!s4%!t43sszO2S1g!wH&gQ1B!w3%h!{c%O2S1i!w9'!~s+5nod!zz&WO1S1jO2S1k!#3#/!sI%!sg%l!tu'R!s>,S1m!s<'k!zJ1n!t:2store!x[1!{M+S1oO2S1p!tI1!sX$!~5+!tF&!s;&!s6$p!~B1S1q!ub'rO2S1s!tP13ctxQ1OO2S1t!t703ctx!t52!s9%!s4$t!#3O4uO2S1vO2S1wO2S1xO2S1yO2S1!wK${g00<jS1|g00>SS1}g00?3!y;$0O2S1~g00?SS20!s9%Q1Jp,2spO4Q1}Q1~Q!s?,;!#7a'2!{q4PO1S21O1S22!vd+2!#9j$@3S24!#4{-!s^/!z<+25O1S26!sc,7!uS$28Q1;Q28!sb$<O1S29O2S2:!tm7!tj8!}T-!t+'S2;O1S2<O!|[,2=O2S2>!sk84Q!sQ1?O2S2@!tOL4Q2;!se,O1S2AO2S2B!sV/4!u#73Q!#9m6S2CO2S2D!tN6_Q1`!s=4!}K$!#6]&Q1^O2S2E!sc6!~G'!~=&!sG5!v11!tx33!s/44Q!xy,!s$=S2F!y,:!sr1!s53!s%-!yP%G!t:E!s$%S2H!vC6!#4&&k!sB7!#32%pO4g00@PS2IQ1~O1O3!s$5S2Jf7f6O3f0Q1KQ1{!}|$TQ1zQ1|Q2Jf;f:!sC%!s:%FQ1VQ1y!sC&?f>!sC%!s:%FQ1ZQ1x!sC&CfB!sC%!s:%FQ1cQ1w!sC&GfF!sC%!s:%FQ1iQ1v!sC&KfJ!sC%!s:%FQ1sQ1u!sC&OfN!sC%sQ1ug00A0S2K!#4V'fRfQO2S2LQ1J!#?|%2spfR!#4O'!sN$2LQ28!#4O$2:!sC%S2M!sF1>!sF&@!sF'N!sF1!#FB$Q2D!sF'O!sF01_!#5W%`!sF'P!sF/!#>C'1Q2E!sH'Q!sh1!#Fw6!sP&R!tZ1F!sp&H!sF'S!t:1!#9e&!t_$k!sK'T!sK2!#8j/!sK'Ug00AKS2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2g00AgS2_!#8E%!#8f&!#LYR!s%;!#@619!|QE!s$;S2`!#:<-!tt$!s5'!t~|!s%/8!trE!s$D2S2aO2S2bp-0p-!#5U'!s%+}g00CRS2cg00D>S2dg00DjS2e!#Sd$ESS2f!s1%F<S2gQ!s%'g00F[S2hO!vG$iO1S2jO1S2kO2S2lQ!sf$Q!sa$Q2jO2S2m!s:1iO2S2n!s:1gQ!sv$2S2o!s9'hO2S2p!#4;&qO3g00G:S2rO2Q2IQ2cO1O3S2sg00GfS2t!s8$g00HFS2u!sh$u!u4%HdS2vQ10f4O2S2wf2g00IBS2xQ10O1O4S2yf1!sT%Q!sO%5O2S2zf3Q!sJ+O4g00I`S2{!s7$g00J>S2|g00JbS2}!s;'KMS2~g00KlS30Q30g00LLS31g00LlS32Q!sQ&Q2~Q!sG$Q!sB$MPS33!sB:N4S34!u?%N_S35!tt$`!|Z$OBS36g00OiS37!xA$<O2S38!t{$PLS39O7g00PlS3:!t+7f7O6S3;!sK$QPS3<Q3!sH$|!sS7Q!u49Q!u/9Q!u&$Q38Q36Q!tk%25O2S3=O4Q39O7!s^B=Q!uP$R2S3>!s7$!uV%!#R'%2S3?Q!v%%1IO2S3@O3S3A!t%&O7Q!uAC!tJ>g00S9S3B!tD-!u/$C!s4'!#Co%2O3S3D!uU$!tW%BO2S3E!tR&S3F!tS'g00RUS3G!v\V!t,%!uN'Q!x4:8O6S3HO7O8O8O8g00S\!sN+3!vK$Ig00T>f0!{a$U0g00UJS3Jg00UjS3KO2Q1eQ!s6$VJf0f2O2Q3KO3dg00W6!uS$Cf1O3O4S3Li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8i294__p!sl%9!#549FQ11Q2`f3O2f5!#KJ&f4!s2%1f5Q1Hf3!yU$!#>@$1Q1;f2f3O2S3M!x<&N!#>|+3f4O2S3OQ1Hf5!s]&f9O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9f0!#?m'TO2Q2ap,2loQ!#]6-spfSfTf1fKfQO:i2:7__arith!v|$:i2;2H3!s2$;Q2KQ2MQ2^Q!#<O+2b!v97!#8S/Q2cQ2dQ!#8D&WUS3P!s1%X!}0$27O2S3Q!#7O,!s%%kO1S3RO1S3SO1S3TO2S3UO3!#7}/3RO2S3V!s:'mQ2oO3S3WO3O3Q2rO2S3X!tQ&!s/+!tZ'Q!tU$Q!tH+3SO2S3Y!t0+!s},nQ2pO3S3Z!s}-[!s}'[!#8z+!s$%Q!#8x%Q!#8s,!s+1vQ10f8O2S3\f9!#8Q+f4!s2-2!sS'!s8%f9!s]&6O2S3]O4O4f1!t&<9O2!t#09Q2zO4f3!sz:!wG$^O4O4O4Q!#9w%!#7Ko!#4n$dO2S3_!#7V,1O2S3`!#5#'a!t'Y!#63'6!#7_$bg00[YS3cQ!#6b%`!sJ'!u^$dO3!t@+e!uE_fO2S3f!uE$d!sx+g!sxY!tw%b!t%'!#\/&S3hO3!vO,1>O2S3i!t;+j!t;Yi!sx$!v:24Q1=!tA%kO3S3l!#<4Hl!sq$!#:2&!s$,Q!#>%vh!t;$8!thI8!#<#,UO2!#=PL!th:G!xD\?Q3@!x4&!t]%:O2S3m!u=IE!s^$?!xa+nO7S3o!#=?:;O6S3p!u[F!#>j\b!u-I!yz%C!w=MF!#B1^Q3m!t>0S3q!su+!ub^B!x41!#G@$3O2O3g00Xg!y~'!s>%7O2O3O3S3r!v@I!s}%r!se'9O2!y;&!vS,!#BN$!s$%Q3IQ3L!#AJ$!#A>$!#A5$!#A,$!#@}$!#@u$!#@m$!#@e&<4__x!s4%<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?!#A=$!#=qB!#Sc$df4!#A4%eQ10f5!#vC$6!#jZ-ff6O!#jI+f5!#58+f7!#Ap'7!s_%8O2S3!#V/%3s!#j,%!s$'S3t!#U&,5O1!tJ%1f4!~D%!#Y_,1;f4Q1IO2!#gX,!#BA$uO2f;O2!sN&3Of!#Z-$f:f3!#C0,4f5O2S3vQ!#y%%Q1:!#Ca$!t+'6!u2%;Q1;f8!y-$Q24f9!xx%2S3w!sq'Q3w!xN$!v2$!#CV8!#ChT<!s+$=!s+$>!s+$?!#D$$f0Q1S!#mo$!#ZW$!#ni$!#n^-!#n=+1cp,1tfSfTf7fCfGfOfQfRO@!#D'$!#C},NQ2]!#C}2!y5=!#BF02lQ3Z!#Ao%!sB7W!sB'!#B#,S3x!#A~C3^f7!#@s,7!#At=7Q2z!#Aj6!sE,w!#AV57Q!#BH$O4S3y!#AOZ!#@d<!#?d<!#?+<j!#8I:9O6S3z!#<n&S3{!#;/Z!#9S;:O6S3|O7S3}!#7te!#7Gm!#7A'=O2!#Cc'!#=1J!s`%?!#6|=!#6xX!#6p$!#6h$!#6L%B!#P[=!#6O03!#6O-4!#P+$5!#6O05!#6O-4!#6O,6!#6S$!#6-&~!#5h/!#QF$S40!#5k-3!#Py&S41Q3N!#5B%3O2S4!#5{'vQ1;f6!w%%!#5x&6!vV$!$/7%!#4xh!#Qn,SQ1h!#4oE!#4k&GfQfRO=S43!#4j3OQ2\!#4jK!#3~,!~RF!|tE!|:~!|:`A!|:\C!|:~!|:M3~Q!zl%!zb5A!zb1C!zbyQ!z$6PQ2[!z$6!u>92s!#;$8!#9s%!#:a'wf5!#gM-!#:a+!sO&!#:T'z!sO1!#Tzy!#c>,26O2S44!#LN+!s<%GO2S45!yr+!t3:;!tMY!#f'$!#es'^O2O3S46g00YJQ!tD-H!#Q?}EQ36Q44!t:+z!#LNO!}z]46!tA+|!}&'!}$^!|t&i2@4__p!sR%@i2A4__p!sZ%A!z~?!#9t$40!#Iu%f5!s8$]Q1Hf2!w_$f4!#Fr&!#:J$3uf8O2Q!#c{'!#cr'^O2!#Ha$!}RX!}F&!s+$@!s+$Af0!~]$`fTO2Q1YQ1aQ1\!$;<%3resp,2UBfSfTf;f?fQO<!~$4QQ2Z!~$9!uz1!#FL'q!#FA1!~:3vQ10f2O2!#EX2w!#a+/!#ro/!}u~!}u$14!$2F$47O2S48!}},!#Vm&!#D8:6O6!|h~Q4!#[%+;!|h~!|h/!#YX+49Q!#oQ+!|kX!#:[&!|]$!yM:!|I'2!|4%!|+&6!|+1f5!#lpW!{v0!{p%2E!{p+b!{h+A!{h/:!{h4RQ2Y!{h0!u80!{N&!{L3yf1!{Q&3O2!{$F!ww949!wzB8!#?e1S4:!xs+4:!w~U!wc1!#GS&0f1O2f!#?2$f3f0!#4v$!sD'1!x'$3!sD%4f1!#?H/!wd8f0!$CI&!#FH&!wG$OO5!wC4SQ2X!#pt6!w=4!w2$1O2!w0D!#DrD!~J93O6!wSB!#DD$HO2!#DB3!wMF!#\R'1Q1:f0!w#$f2!zr$H!vr:8!#8+%;fTfSO2Q2FO2fTfRO!#Bn4TQ2W!#t[L!#W@1!#t=1gQ3T!$-x,4;!#s,&U!s/'Y!#s?3lQ2o!$:O+!#XO74;!#XO,!sB6!#Y/&S4<!sE&4<!#sx2S4=!#X{D]f8!#9_,8!#X{6!sO%\!sO3w!#st;3^!s{<!#YB28!#Yx%O4S4>!#:xZ!#kK_!#D_$j!#D_$?!zk$!#kK+n!#B3%!#:tw!#uJ$b!#G8B!sj@dQ!#u#+bQ3i!#N{,!suW!#tf$i!sj`B!tg'!#tS&k!su`k!#Q],b!#w}+47!$/2%4@!#QeG4@!sn$!#tB4S4A!xLD!#?#\d!tkH!u[&!#:X-B!#Uw~!#Uw&!#<@B!{v&!#n96!#U%i>!#8=0!s%8!#]?,2!}`$!#]<-2O2S4CO2!#Jb$t!#A\&M!#mq$1f8f!#^0$4!#Jz'BO2S4E!#9Q%4O2S4!t/-5!#^g&S4G!s9&7!tB$f5!#klG!#kfT8f0Q1r!#k`J!$Fv$fSfTf3f7!#k^%>!#;$3UQ2V!#VpK!s%+!#8~,!#73\|!s@<p!s@<!#?J8<O6!#8A~o!#3E$H!#8A6!t_9=O6O!$$XI!#3[D!~@~!~@OH!~@~!~@0B!#Ll,B!#VCC!~[,f8Q1Ff9Q1Ff:!~j3o!~j'!~`$;!#iU&Q3tQ4DQ4EQ!~9%!~%/o!~%~!#Vq9qQ1nQ1mQ1l!~DLstore!~D2A!~D1!#NA-!#Iv3!#B<$Q!$Il+\@!xs7O5!xS;Q2Vf0!t?/!#C'$!s$1!$Wf%RfQO3ei2B5F_ctx!xL$Bi2C4F_ns!s4$Cf1f0O2n211100001012!s/$00!sF$;i2D4F_sh!s4$D!sTEE6F_slot!s6$E!sVEF5F_re!t[%F!sUEG3F_c!s3$G!sS'0!sS<H3F_!tW%H!t$EI4F_lo!s4$I!t%=!vw&6f5!vw$J3KF'!wM$JpB!st&!s+2i2K1k!s}$Ki2L1A!s1$Lo").
Qed.

Lemma KG_ctx : 
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#'z;p%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,3ctxg000jS13g001HS14Q!s%Og001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;!s4'<O1S1=O2S1>p,1tO2Q11Q12p,1tQ13Q!sT%?O2S1@!tx%O2O2Q10!sM$>p,3res!s[,3res!s]$!u'H3gS1A!s:-A!sI1<!u3,B!u@,!s$=S1CO2S1D!tv85nod!tx/!s6%!tz$BO1S1EO2S1F!sa9store!sa-!s6$!u]1!to+S1GO2S1H!sp,g0000S1IQ1IQ11!s>%f1!su'f2!s2%>!s7$g002RS1Jf2O2p,2KFg006Qg004LS1KQ1K!sJ%8OS1Lp,2rcO1p,2lo!sc$!s0$g00:2S1Mp,2spQ!x$%NO2O2S1OQ!si&!uP%@!woJ!w^$A!wd'A!s%L!zM&PO1S1Q!wx;R!s1,S!sJ9!sC%T!vN&!u$J!u15!s%J;!tS=!s$IS1U!|V%O2!w5'1Q1?!s:%S1V!wD-=!uJT!t~5!s>+!w4&WO1S1XO1!s$IS1Y!t{'!t}&V!tk'!yu'!yQ%ZO2S1[O2S1\!uL-3!tE$p,1c!z>&1c!uD'!x_$S1]!se%^!s[-U!#3:/D!t8/S1_O2S1`!sT-!#3Z'?!{w$AB!tv&!sA%2ABp,1SO2S1aQ1D!sB$g00:OS1bQ!{j$UB!t`$8O1S1cO2S1d!sl2!u:+nO2S1e!t$+UB!s:'fQ1a!v@%!uC%g!ux1!w~P!zPJ!s_/9O1!s$cS1hg00:kS1i!ut%1!vH'<PS1jQ1IQ!s@$UBO1Q12Q!sM+p,3grzO2O3!ug1!z'&k!sF'!wY+!sn/!vx%O2p,3PGEO2S1l!sN%!s7%!t73sszO2S1m!y/&mQ1U!w<,O2S1n!w>'!|O%FQ!~s+U!#8,+!tZ,Y!s;,S1o!s<'F!z-1p!sw-H!sw1!#8C%!sw1!#8X-H!sq1qO2S1r!t},s!t%->!t%0!#9Y+!t#+!s9%S1t!sU'!t$/uO2S1vO2S1wO2S1!sO$yO2S1!vO${O2S1|O2S1}g00<jS1~g00>SS20g00?3!xL$IO2S21g00?SS22!s9%Q1Np,2spO4Q20Q21Q!s?,2!#>@-!{/2W!xj$23!ys+24O2g00@3S25!~a/!s[/!yJ+26O1S27O1S2!#@+%S29!vO$2:Q12Q2:!se$!sL$;O2S2<!tm7!tj8!|j-27!t&'=O1S2>!{q-2?O2S2@!sk8AQ!sQ1AO2S2B!tOLAQ2=O!},/2CO2S2D!sV/A!u#74Q!#7Y6S2EO2S2F!tN6dQ1f!s=4!|Y$!#5m&Q1cO2S2G!sc6!}X'!}N&!sG5!v11!tx34!s/4AQ!x|,!s$=S2H!y0:!sr1!s53!s%-!yS%I!t:E!s$%S2J!vC6!#D#&F!sB7!#C`%HO4g00@PS2KQ21O1O3!s$5S2Lf6f5O3f0Q1OQ1}!~,$\Q1|Q1~Q2Lf:f9!sC%!s:%KQ1^Q1{!sC&>f=!sC%!s:%KQ1`Q1z!sC&BfA!sC%!s:%KQ1gQ1y!sC&FfE!sC%!s:%KQ1nQ1x!sC&JfI!sC%!s:%KQ1sQ1w!sC&NfM!sC%sQ1wg00A0S2M!#4Q&2fQfPO2S2NQ1N!#=e%2spfQ!#4X'!sN$2NQ2:!#4y$2<!sC%S2O!sF1@!sF&B!sF'P!sF1D!sF&F!sF'Q!sF01d!#6%%f!sF'R!sF/!#=V'1Q2G!sH'S!sh1!{I'!u>&3PGE!sP'T!tZ1H!sp&J!sF'U!t:1!#JU/!u#+V!sK2!#8e/!sK'Wg00AKS2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2g00AgS2a!#8K%!#8o&!#FsR!s%;!#?L1S!|QE!s$;!#:?-!tq$!s5'!t{|!s%/R!toE!s$D!wi$bp-0!s%>!#5g&!s%-20g00CRS2cg00D>S2dg00DjS2eQ1Ig00ESS2f!s1%F<S2gQ!s%'g00F[S2hO1O1S2iO1S2jO1S2kO2S2lQ!sf$Q!sa$Q2jO2S2m!s:1iO2S2n!s:1gQ!sv$2S2o!s9'hO2S2p!#4N$qO3O3g00G:S2rO2Q2KQ2cO1!s:%fS2s!s5$g00HFS2t!se$!s+,g00IBS2uQ1IO1f4!s;+HdS2vQ1If6O2S2wf6Q!sJ&O4O4f2!s4,f1!su'!sU$5O2S2xf3!sU/g00I`S2y!s7$g00J>S2zg00JbS2{!s;'KMS2|g00KlS2}Q2}g00LLS2~g00LlS30Q!sQ&Q2|Q!sG$Q!sB$MPS31!sB:N4S32!uE%OiS3!#AY$6O2S34g00OBS35Q!s<%2!s<$6!ty$PLS37O7Q!s}9Q!sx$Q36Q35g00R2S38!s7$!t+%!#N`%2S39g00N_S3:!s>$?O2S3;O3S3<O4Q37O7O7g00QPS3=Q2}O1Q2z!t=9!tT>g00S9S3>!tN-5O2S3?!s4'!#Bm%2O3S3@Q35Q!sR/28O2S3AQ!tp&=!sM%B!tm&S3CQ!tiC!wZ;PlS3D!sB7f8O6S3E!s`:Q!s[:9O6S3F!s[R:O6S3G!s[R;O6S3H!s[R<O6S3I!s[R=O6S3J!s[R>O6S3K!s[R?O6S3L!s[R@O6S3M!{iBB!yh$4!{6+!s$3!yV'g00RUS3N!sr9!t1@!zs%!|A'!t|;AO6S3OO7O8O8O8g00S\!sN,~O2S3Pg00T>f0f2g00U0g00UJS3Qg00UjS3RO2Q1jQ!s6$VJf0f2O2Q3RO3dg00W6!|,$Jf1O3O4S3Si204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>i2?4__p7!s4$?i2@4__p8!s4$@i2A4__p9!s4$Ai2B5__p10!s5$B!#<JS1KQ11f3f4O2Q11f4Q1Mf2Q1?!#SX$Q!#E|$1!wK$12f6Q1=O2S3TO2Q1Kf8Q1Kf9Q1Kf:Q1Kf;Q1Kf<Q1Kf=Q1Kf>Q1Kf?Q1Kf@!sn&7!se&Uf5O2!s$5!#G=+!t^&Mf5!tY&fBO2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#Ha'SO2Q1tg00\dS3V!#V;$!uD&WQ1KQ3V!#LT+E!v<$Q!#XO%p!sE+!#LW%GO2Q!#W[,3XQ1nQ1gQ1`Q!#`C$3V!#Qq$?O!#[x%^K!s7-Z!s\%YQ1O!tU%p,2loQ!#hj-spfRfSfKfPp,2KFOCi2C7__arith!{o$Ci2D2H6!s2$DQ2MQ2OQ2`Q!#G'+!#C+3!yQ7!#B{%Q2cQ2dQ!#Bl&WUS3Z!s1%X>!sH$9O2S3[!#Aw,!s%+kO1S3\O1S3]O1S3^O1S3_O2S3`O3S3a!#BX/3\O2S3b!s:'nQ!#BQ%3cO3Q2rO2S3d!t\2Q!tW$Q!tJ/3_O1S3eO2S3fO3!t/1]O2S3g!t/-o!t/%h!t/+i!t/&!s/,d!s/4!sJ~!sJN!uy+!w<23eO1S3jO1S3!wC$lO2S3!#Fu03^O2S3!#Fu'lQ2n!u~%o!u~+p!tO=p!uc~!uc;!sJ~!sJ}!vb~!vb3!x{;2gQ3lO1S3qO1S3rO1S3sO1S3tO2S3u!|R'mQ2lO3!xj+v!t+'!s/=!}6,!sk+!~&'!yn+3b!}w$S3wO3S3x!t/-y!su'!s/b!woky!s/~!s/W!wGF!uN~!uN5!w-e!#S&&!s$~!s$~!s$kQ!#Us%Q!#Un3Q2x!#Ud&!#U0%8O2S3zf8!#U_2!sZ/w!sE/!sQ2!t3+!#Vj%3!sa1!t2$7O2S3{!sk=O4Q!#VE%!#QKPQ!#KDW!#LO$!#R}$TO2S3|!#KO'!s^@!sX%UO2S3}!si$A!#M:'S3!tq=!szFYO2S40!sz0S41Q3G!#N--!v9~!v9+!#Vr-!#`S$6O1S42O1O2S43!t~'EO2S44O3S45!u'$!v_J!vT$43!vT,46!vTX!vI%!so+S47!sm<H!v=|AQ!v5'8!v5'GO2S49O3S4:!v5U8!uD+;O7S4<!v8_!sr,=Q3I!#Ti4!yaS!u5E!v3&7O2S4>!tL+?Q3J!tDz!w8%!$$3&S4@!#W\/!scB4!~`-]O2!zO+!|y~!|y:9Q3;O3S4A!yGT39!w,+BO7S4CQ3K!u8F!#a5D!tI@!tv%?!tI+D!suD!#7H[!{+-E!{\B:!#7524F!tf~3!wlH!#5q%!tc/G!tc}!x|-H!tfBA!tf4I!tf+!#`\]>!{<1!|k$24O2O3g00Xg!}-'!s>%9O2O3O3S4J!{XI!s}$4J!se';O2O3!zH0!#a\&!s$1Q3PQ3S!#``$!#`T$!#`K$!#`C$!#`;$!#`3$!#`'$!#_{$!#_s&E4__x!s4%Ei2F4__x!#^w$F!s+$!#^u$:!s+$;!s+$<!s+$=!#X>J!#y{'3U!$3#,f7O2S4KO!$2~+!s8%Lf8O!#}b/!#_'$EO2!sc/6O2S4MO2S4N!sf,!s;$O!#_C&!se,7!#\0%TO2Q!t@'4Lf;!#_--KQ4Mf=O!$;w1f6!t@$f6!#6>$!td4?O2S4P!t$&!t]$Qf!$#>%12f5!t`%RQ12f<!#^9$4S!sw%=!t$%!sq'>!sD&Tf!$Ad&2f=!u+$f>!#`v0?!sP&U!sP1EO2f?!sP1!$BY$S4Vf;!sP+;!u%&Wf@!sS1:f;O2S4X!$5k$f<!{9$Q25f=!{'%2S4Y!sl'Q4Y!zY$f:O2!#bB9!s+M!#blHE!s+$F!s+$!#bx;f0Q1[Q1_Q1qQ1pQ1u!#`{&!#a}$!#bL&!$BI$p,1cp,1tfRfSf2f3f?fCfGfPfQfTfUfWOG!#a,$!#a#,PQ2_!#a#T!#Nr$2dQ3c!#T\$4Z!s:-h!s:&[!s:&!s/,Z!s/4!sJ~!sJr!#Y413jO2S4\Q!#^M+4]!sk=]!u#~!u#;!sJ~!sJ5!ur~!ur3!wO3!wB$^Q3x!wO+_!sY'!s/a!t7+4^!s/'\!#^C/4`!sY'!s/>!ulG!u#j!x`~!x`5!urG!uN~!uNX!t^e!#]:~!#]:~!#]:pS4a!#]=>vQ1If4O2f7!s8&3{f7!#[z+S4b!#]=4x!sH1c!s5/!#]@Dw!sd1d!sd1O4S4e!#]<Z!s@<41Q3F!#HS$f!#Q3Y!#Y:<!#Xe=!$/h;!#Vv<4=Q3H!#VE$S4g!s,%h!u&[?Q3IO7S4i!sg[CQ3JO7S4j!#ROd!#QzD!#P\D!#OAD!#M{n!#Mu'?O2O3!#MXM!s`,A!#MXG!#MV^!#MN$!#M@f!#M='T!#Jo+Q1KQ4Of7!#HQ$k!#KF/5!#M+35O2S4l!#L3+Yf5!s3$f9!#L#2!#L~+!t3,:!$&=%4m!s,%n!s>$lf<O2S4o!tI3?!sh+l!#Kl$S4p!sD&4!tW%qQ12f:!#KL%rO2S4sQ11f;!sD%t!st&4S!#Kf0GO2S4uf<!tR%v!tB,=!sp&w!sV1EO2S4xf=!sV%y!s|'Tf:!sL+:!t|$!#M`$S4z!sy,9f:O2S4{!sq%2!#MW%!t$&2AO2f9!#LQ_!#LKN!#LEk!#LA-!#L?-ES4|!#LB3QQ2^!#LBT!#:q,!#8{D!#8@D!#6^D!#6?D!#5x~!#5x~!#5xiC!#5x[E!#5x~!#5xp4kQ4nQ4oQ4pQ4sQ4tQ4vQ4yQ!~1+!~$+C!~$1E!~$~!~$NQ!}76RQ2]!}7?!#9$?!s%-!#HE$!$+u+m!#NE,!s8%!$6e'm!$+u$4}!#Eu$~!#Na&50!sl&!s/+!#PM2qO2S51!s:1kO2S52!$-&22mQ2oO3S53O3S54O!#On'55!t3'!s/>0!s/F!snj!$0G5`Q2nO3S56!u&+7!t1=7!u&O!snk!vb~!vbW!v>~!v>Y!wv~!wv~!wv~!wv~!wvg!v>~!v>X!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!snG!#dP~!#dP~!#dPp!s$~!s$~!s$m!$E\N;O2S58!$DD-S59!#gH4!sR$9O2S5:!$ti-f;!s^/;!$ElI:O2S5<!#g\/5=!sq/!$Eo^~!#cg$5>!#dPZ!$AQ<!$mA<L!#g=>M!$>D&S5?!tcZ!#T/F!$t3$7O2S5@Q3;!#T2%!s<%IO2S5!$4$&!t3^5A!$?W&XO2S5BO3S5C!#V=+5@!$=s&CO2S5DO3S5E!tD`!$xZ$!#VZ&1cO2S5FO3S5Gg00YJS5HQ!uNEO!#WgJ4O3S5IQ35Q5C!#Wb+!$@0_!tG@}!t9$@!$98&5J!$qH:BO6S5K!$A^~!$A^94>!$A^$5LQ!$A^/4?O7S5M!t~;CO6S5N!$ALf!#_%~!#_%+!$>>\!x++!sSA5E!$>;1!t`}!$I}'!t`BL!$?u25O!#a~e5G!tLII!$?+E!#a\kFi2G4__x!#ad$Gi2H5__x!$vo%Hi2I!s5$!$xM$I!#b6AB012>!s+$?!#_@Y!#o^'4r!#pz-:O2S5PO2!#=%$Q!#p,/9!#nU$5R!sW/9!#br$!$wQ,!$<,,!#qH,!s{$!$x\%O2S5S!#r+&2f7!$<m$5Tf8!#rC+2f8!#>%$U!sI&!#d'%KQ1bQ1Mf4Q1cO2!sX&fA!u@$qQ5!%PE,!sp'Uf8O2S5VfCO!$@808!#rM,5VO2S5WfE!uO%4RQ4UO2S5XQ11f@f6O2S5Y!sa,AQ1=O2!$@c,@!$?}$A!uS%Z!sP,B!#r>$5[!sS1E!$z%$O2S5\!sS,C!sS&]f>!sS+>!uq$f!uu&!sP'D!sP&^!sP1?O2fD!sP1;f<O2S5_Q1Mf=!vS$!sW+=f>!xX%!$@>c!#guT!$@D$G!s+$H!s+$I!#h5@!s+$!$|P%!#sC+eQ1rQ1pQ1oQ1v!#sI:1S!%[t%!#sR&p,1np,2UB!#s[';!#s]/VfWOM!#iK3SQ2\!#iKA!}-E!#M=$!#ev'!#hF'!#iQ'52Q4~!#Gi&rO2S5!$5c&!s/+!$9M-54!sN+a!sN'!s/>`!s/F!snj!$s343tO1O2Q!#hQ,b!t0=b!u%O!snk!va~!vaW!v>~!v>Y!wv~!wv~!wv~!wv~!wvg!v>~!v>X!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!snG!#hQ~!#hQ~!#hQ~!#hQ~!#hQ~!#hQx!#g@%;Q!#h7%!#g^0!#hu&!#g5,!#gk'5=f4!#gLP!#g,D!#ej~!#ej$42O2S5c!#ej+9!#e_d39Q5@O3S5d!#eT,cQ!#eI$e!#eId5AQ5FO3Q5H!t}b!$~^$5B!#[\HC!sS$d!#eR~!#eR0c!#eR'fQ3OO!%1j~!%1j?PO2S5g!#eB%h!#eB0!u>Gg!#`U,iQ5K!#eQ~!#eQ~!#eQOc!ykIe!#eQ~!#eQ/!wM+!t`Bh!#eQ3j!#eQe!%#q+5k!#3JJF!$}eG!#e_l!s+$G!s+$H!s+$!#eEH!#[4U5QQ!#cp'4P!%\;$!#cf&4f7O2S5lQ!$Vz$!#cf18!#cf$!sX-!$|j%9!#`M$5UQ5l!#cs04KfB!#ci-5T!$}s+fDO2Q5XQ5YQ5ZQ!#bR'5]!${w0!#bH25^!sF1!#b>'S5m!sI'_!sI1c!#b1~!#b1v!#b'+!#b$En!&=t&S!#b+-2A!#b$>L!#b$3TQ2[!$LMf!#b-4!$KE%sO2!$LX3f!s/'bQ4}O3S5n!#A\&rO2S5o!#Ge&o!sz3!$Iz'!sr/3w!sd0!%V$&!s/?o!s/<!$K55n!$K5%q!t1+r!s\'r!t1=!sJ5o!tgF!s/Y!t^Y!sJ}!s/bo!t^a!xK=!tLQ!y;O!#j[&g00Z1!s-&!%fp%[;!%Cb%Q3mO3S5s!#j|+!sk&g!%e,%!{,0t!t:3!|M6nQ3c!s[0u!tx'!s/+t!uMW!#ly'!t{6nQ3h!ty2v!t;4!s/+v!tD=u!uW4^!u`=!%iZ'l!%iZ&5!~T1x!s}'x!uy4u!tm=u!u#=!uK5x!s/F!snG!sJG!u&G!sJG!w=5!u&G!yBF!t^?x!s\7!%]g~!%]g~!%]g~!%]g0!s+$3zf5!#U@,!$?C0<O2f<!%#1/!$?=05<!$?3/<!%#\8!sW/:!sK/!s20!$?O058!sO23{!$?=c!$6~\!$?:=!&+x<M!st<<Q3O!#Sb~!$<[%hO2Q!$?%'1QO2S5y!#W@_9g00[Y!#X<&y!t$'8O2S5z!$n+,!u%]k!u%%5z!srB5K!t4Y4!#ZL,y!&9Z,7!&7|%5{!#POH{!sn$}!#Xv1!x<\5JQ!$<\G!sd:!$=];DO6!#W/~!#W/p!$:]D!#S]C4!#SRE!#SP|i2J5__x1!sq%J!s+$!$9~~1I!$7:/;!&j8%!$9W+;O2S5|O2f<O2!$9T2!%+W'5P!sC$!&2I+!$:{&u!sF&|!$7T$O!$8h/h!$9g'jQ1If4Q5U!&cs+k!#TX$KfB!s8%f5Q12f8!$;h$}!#Ts%}!&c/1Q1KQ5Vf!&h[$Q5WfFO!$9F'V!s1$fA!%RB,5[fA!#T&'A!$99$B!#Tm-]!sF1E!#U5'!#Tm'4X!v7%1f=!%Q0~!%Q0=!#T_4J!s+$!$7pQl!#TnF3ssz!&hF$!&ge/!#Tw'!&h&$!&UX&!#U&'7!%+c1!$8&4UQ2Z!#U$D!{>3!#C/$2dQ2qQ2!&M|/!#nyE2!#@4/2O2!&MW-!&Me4!s2'!%,oCD!#<|Z!#6}84O6!sXR5!sXT6!sXT7!sX>!&Ji<!&JN<!&J3<!%sJ;41!%pl/!#<+3!#eZ:J!#?'F2J!#A-%!#8V0!#8FK!#7YHB012@!s+$A!s+$!&C=I1f1f0!#5s$3Q1Kf4Q1Kf5Q1Kf6Q1Kf7Q!&Bq3Q11Q1Y!{K$!%b>,!#64+0f=Q!&_p$2!#4r5!#4B0!&Az^Q12fSfRO2!&a3%uQ3WQ!&A/1!&@`,fSfQ!&@H$>!#383VQ2Y!%^6]5n!#T2%~!#OU&~!#3U,!#X1&5!#TZ'6!$k$&!s/>!sr5!s/5!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn[!#\a~!#\a~!#\a~!#\a0!#CF%7Q!%\t&!#C,-!sI$4c!#[P'4d!$342S61!%J;d!#@<:!$+q\9Q44O3S62!$+f04B!#X[Y!&:0%!$#5'63Q!%\#$!#UwZf!%[|$64!sg[i!$w;$65!#VK~!#VKL!wr:!&'HB!wg&!$,`L!$+ED!#W9B62!#W9C!%Lx~!%LxN!#Uw-3!%[P33O2S66O!#UW'Y!s8%7Q!%Z{$Q!&$~$<O2S68!s3$Qf>O2S69!%Mo+!#S|%w!$'N'R!%Y[$!s?'T!%Y~&4W!%YQ%6:!sB'{f;O2S6;!s3$x!%Y<~!%Y<k!#Sa+!#T1$!%Y<:!#GE3WQ2X!#GE^w!#Fu%<!#:K&!s/=!#GW-!#uG+oO!#Gb+=!sY'!s/b<!s/j!t^~!t^~!t^~!t^~!t^B!#|77!$/C$!yS&>!sY'!s/~!s/O!u07!$05+6?!sN'?!sW?!|?&mQ2m!ua-@!sb4!s/+!w+>@!s/4!xRG!vu~!vu`!zVl!vb><!sJ=<!#HP~!#HP~!#HP{!#GU~!#GU[48!#GU%!&N914;!#GU<4=!#b]U!#IG_9O3S6B!#IGL63!%}|'!#E0F!#HYD!#H:~!#H:+!#GpZBQ!$NRg!&PoB6A!#I$~!#I$8B!#I$~!#I$r!&K4$!&K&$9!#I92!%2`'!#I/&67!%}&&O2O2Q68Q!#Hn'!#H6%S!#w~$!sh$8!#vT$<!#Hr-w!#v1%Q!&J`$EO2!#I:%!#Hy$!#Ho%u!#Ho~!#Hod!%z}1!#I%&!#HoH!#Hf,!#9f&!#X@+!#WS$Q!'B9+\@!z%7O5!yY;Q2Xf0!t?/!#XG$!s$1!'Pf%QfPO3ei2K5F_ctx!yR$Ki2L4F_ns!s4$L!#n+$n211100001012!s/$0!%;A$Di2M4F_sh!s4$M!sTEN6F_slot!s6$N!sVEO5F_re!t[%O!sUEP3F_c!s3$P!sS'0!sS<Q3F_!tW%Q!t$ER4F_lo!s4$R!t%=!vw&5f4!vw$S3KF'!wM$SpB!st&!s++i2T1k!sw$Ti2U1!#rd$U!sN5!s+%o").
Qed.

Lemma KG_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 208 + c * 80 \/ t + 208 + c * 80 + 4 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#'{^p%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI3gS1=!s:-=!sU=!tB$>!tP'?!td,@!tq,!s$=S1AO2S1Bp,1tO2O2Q10!u$$<p,5nod!u8/!s6%!u:$@O1S1CO2S1D!s_7store!s_-!s6$!us1!tk+S1EO2S1F!sn'g0000S1GQ1GQ11p,1tf1!sq'f2!s2%<!s7$g002RS1Hf!tL-2f4f3O2Q12!tH$1t!w94=!s+'!xA&I!s,%J!t^,K!tS$@3S1Lp,1c!sh:!se&MO1S1N!sc,OO2O2S1P!u%'Q1P!sg$!yP$QO2S1Rf4!vN/2f5f4O!t}<!t>%!s%%!t5&S1SO1S1TO!x3-UO2S1V!w9,!sp3=Q!sV1WO2S1Xf5!tX16f5O!vW?S!si,O1S1YO2S1Z!tC4=!u57!s2%IO1S1[!sl/!sr'\O2S1]f6O2O2p,2KFg006Qg004LS1^Q1^!x_%8OS1_p,2rcO1p,2lo!tL$!s0$g00:2S1`p,2spQ!}<%a!wT%bQ!si&!za&!}>J!wA-!s2/!s%D!y1&cO1S1d!uc5!sD%e!s1,f!sJ9!sC%g!v~&!u$J!u15!s%J>!tS=!s$IS1h!}z'S1i!w8'1Q1;!s=%S1j!wG1?O1S1k!uUT!u15[!tkE!s$%S1l!tq'O2!tm$j!t^'!yk'!u5%mO2S1nO2S1o!u?-3!xI$p,1c!z4&!~{,!xU$S1pO2S1qO2S1r!s^-h!#8Z/B!t;/S1sO2S1t!sT-!#8z';!{p$AB!ty&!sA%2ABp,1SO2S1uQ1!sB%g00:OS1vQ!{c$UB!tc$8O1S1wO2S1x!sl2!u=+!uW$y!t$+UB!s:'zQ1u!vC%!v,%{!u{1!wlP!zIJ!s_/9O1!s$cS1|g00:kS1}!ut%1!vH'<PS1~Q1GQ!s@$UBO!#7L$!sM'p,3grzO2O3!ug1!~2%20!sF'!wY+!sn/!vx%O2p,3PGEO2S21!sN%!s7%!t73sszO2S2!zJ$1Q22Q1h!w<,O2S23!w>'!|E%DQ!~l+h!#=5+O2S24!t]'l!s>,S25!s<'D!z1026!sz-F!sz1!#=P%O2S27!sz/!#=h-F!st18O2S29!u',:!t+-2p,3ctxQ1kO2S2;!t:03ctx!}>+!t5%!s9%!v'$;!}I22<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2Cg00<jS2Dg00>SS2Eg00?3!xZ$GO2S2Fg00?SS2!#?B$GQ1ap,2spO4Q2EQ2FQ!s?,PQ1R!s=6VQ1X!s=6ZQ1]!s=6xQ1z!s=4!xl$!~$'Q!}W$2H!sc6!yk'!ya&!sG5!#=t1!}+/!s;5!s+%JO!|FE2I!#>764!sr4!s52!s%/MO1S2!t:F!s$%S2K!vC6!#EB&D!sB7!#D}%FO4g00@PS2LQ2FO1O3!s$5S2Mf9f8O3f0Q1bQ2C!z+$oQ2BQ2DQ2Mf=f<!sC%!s:$1^Q1rQ2A!sC&Af@!sC%!s:$1^Q1tQ2@!sC&EfD!sC%!s:$1^Q1{Q2?!sC&IfH!sC%!s:$1^Q23Q2>!sC&MfL!sC$!s:%1^Q2:Q2=!sC&QfP!sC%:Q2=g00A0S2N!#C%+TfSO2S2OQ1a!#9{%2spfT!|W+!sN$2OQ!#EX'R!sC%S2P!sF1!#D[&X!sF'Q!sF1!#C^&]!sF'R!sF1!}_&1z!sF'S!sF/!#9i'1Q2H!sH'T!sh1!{I'!u>&3PGE!sP'U!sP02I!sp&K!sF'V!t:1!#Kp/D!sK'W!sK2!#4r/!sK'Xg00AKS2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2g00AgS2b!#4M%!#4n&!#C#R!s%;!|\2f!|QE!s$;!#6A-!tq$!s5'!t{|!s%/e!toE!s$D!wi$cp-0!s%2!#5[&!s%-2Eg00CRS2dg00D>S2eg00DjS2fQ1Gg00ESS2g!s1%F<S2hQ!s%'g00F[S2iO1O1S2jO1S2kO1S2lO2S2mQ!sf$Q!sa$Q2kO2S2n!s:1jO2S2o!s:1hQ!sv$2S2p!s9'iO2S2q!#4F&g00G:S2rO2Q2LQ2dO1!s:%fS2s!s5$g00HFS2t!sb$t!u-%HdS2uQ1Gf4O2S2vf2Q!s5%6O2S2wO4f1!sQ%!s=&5O2S2xf3g00IBS2yQ1GO1O4O4g00I`S2z!s7$g00J>S2{g00JbS2|!s;'KMS2}g00KlS2~Q2~g00LLS30g00LlS31Q!sQ&Q2}Q!sG$Q!sB$MPS32!sB:N4S33!uA%OiS34!x$$6O2S35g00OBS36Q!s<&MO2S37!ty$PLS38O7Q!s}9Q!sx$Q37Q36g00R2S39!s7$!sn%!#NL%2S3:g00N_S3;!s>$;O2S3<O3S3=O4Q38O7O7g00QPS3>Q2~O1Q2{!t=9!tT>g00S9S3?!tN-5O2S3@!s4'!#Dv%2O3S3AQ36Q!sR0IO2S3BQ!te%C!te&S3DQ!taC!wR;PlS3E!sB7f8O6S3F!s`:!s=<!sr99O6S3G!s[R:O6S3H!s[R;O6S3I!xwBC!vv$5!xD+O7O7!sw;<O6S3J!sH%!w&%g00RUS3K!xjTQ!x?&!ye'!tA;=O6S3LO7O8O8O8g00S\!sN+30O2S3Mg00T>f0f2g00U0g00UJS3Ng00UjS3OO2Q1~Q!s6$VJf0f2O2Q3OO3dg00W6!y_$Hf1O3O4S3Pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>!#8_G1^Q11f3!#_C$1f4Q1`f2!~X$!#Ac$1Q12f1f2O2S3QQ12f6!~u&RO2Q1^f8!sh$^f9Q1^f:Q1^f;!s[&7!sO&S!#^~$O2O2f<O!#_0/!tE$S3TQ1`f5!tC&f>O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0!#D<'V!#D:%!#W&$!#VZ${Q!#E[$!uJ$g00\dS3U!#H6+C!sY%!#PA$!#P/$!sE$!#H9%EO2Q!#OJ+!sD'!#OA'Q2<O!#Qo,Q1jg00^K!#aH$;O2!sT$!s2'1bp,1tp,2loQ!#`Z-spfUfVfKfSp,2KFO?i2?7__arith!z]$?i2@2H8!s2$@Q2NQ2PQ2aQ!#Bg+2c!xo0!#<G%Q!#<@%Q!#<;,Q!#<+$!#;Y&f1!#;y%3O2S3VO4Q!#;c%!#6q;!#3#\!#8@$!s+%:Q!#:,%KO2S3WO3g00XgS3X!sD$5!sD'OO2S3YO3O3S3Z!#3f'!t:@!t-%Z!sh'QO2S3[O3!tP$@!#5r'S3\!#9S'3\O8Q3MQ3P!#33$!#3#$!~v%!~n%!~f%!~^%!~V%!w50!{b+0f1O2S3]!#kK$f2!uU$Q1Lf3Q!#j=%3^!}7'Q3^!tl$f0!|N-!}E$!|T$!sa+4!sa+_!sa,_!sa%1O2!|g-!|[8f0p,1cp,1t!yz$QO5!yh%!yb-QQ2`!yb:!y_:!yH$2O2f1Q3VO4S3`!yM~!yM%!yG+UO2S3aO3!x|O!sc+WO2S3b!x|6c!x|,c!x|O!xs3!xj$f2!tu$!#6i'2!tG$!xW5f3!sN13!sN%!xD@!x>$!x:%PO4!x:4RQ2_!x:J!w{~!w{4YO2S3d!w{Z\O2S3e!w{6f!w{,f!w{hY!w{1\!w{;Y!w{1\!w{NO!w{6SQ2^!w{0!#=|4!#>#9!s%12EQ2dQ2e!#NP3!s%5lO1S3gO1S3hO1S3iO1S3jO1S3kO1S3!sD$mO2S3!#OX03kO2S3oQ2oO3S3pO3Q2rO2S3q!tIE3mO1S3rO1S3sO1S3tO1S3uO2S3v!t11sO2S3w!s:&!tN+3!#Pu03hO2S3xQ2pO3S3y!#8o$zO3!t`+{!t`&!s/,q!s/4!sJF!uG+!tt+!tiEiO2S3|!ti&}O3S3~O3S40!tl,41!t,&!s/+!tH5!sJG!tlWjO2S42!tl$O3S4!s'$4!ti-5!tE'5!ti=!sJ~!sJ&!y_23tO2S46!s:1!t}$7!s:1gO2S48!s:'oQ2qO3S49!ub%:!u[+;!v_Fx!sl-pO3S4<O3S4=!vI->!u5'!s/+;!s/4!sJ~!sJ&!u:+!v>+!v3+42Q49O3S4?O3S4@!u/+A!s|=A!s/4!sJ~!sJ&!}HG!#3`43uO1S4BO2S4C!{[32mQ2o!xc%D!ul+E!sq3!s^,!|M>x!sy-!xu$F!s~%G!#]d$!t&&H!uJ'!s/+E!s/3!tEQ|Q!t7'I!t70J!s}'J!t-3!#3@O!}1>!u#Y42!u#+K!u#0L!s}'L!v8<!sJ>!u#H!|WG!t:F!sJH!t:G!{}G!sw+!x?=!s/,!yt>!~%~!~%W!sJH!#5s~!#5s1!sJG!#:v~!#:v2!sJQ!#>ei!#ACa!{6Q!#5`E!{Z?!yVk!~N~!~N3!xBG!t^k!yVk!#4-j!yVB!#r>&S4MO3!s$~!s$~!s$~!s$~!s$~!s$X!#bh8!s+%xf4!#\@%9O2S4NO4f2!sH1!sC$:O2S4Of7!#cB,;!s2,S4P!#xT-!s+%w!sH1Qf3!s~6;O2S4Rf8!sP/S!s_/O4!#dDE1!#Y7l!#uo-!$#N$6O1S4TO1O2S4U!#Xd&CO2S4VO3S4WQ36!s<'gO2S4X!#Y]H!sX%hO2S4YQ36Q4U!#YR+4Z!uJ<L!#tjQ>O6S4[!vA|=Q!v9'\!uI'EO2S4]O3S4^!uN$!v-I!u{&\!#yu&4_O7S4`!uM;?O6S4a!#vf&S4b!#zKX!u`NNO2S4cQ3<!#^I%!s<$2JO2S4d!uX+!t3\4d!t6'[O2S4eO3S4f!#`Z+4c!v|'AO2S4gO3S4h!tD`!$$;$!#`t'wO2S4iO3S4jg00YJS4kQ!uNE!wb9@O6S4l!#bDJ5O3S4m!xk$f!#|'/!#{c+!xBo!y~&c!y~+n!u=;AO6S4o!tTy!w<&!$HF&S4p!yj,4TO2S4q!to+r!to;BO6S4s!to]!~Zc7O2S4t!$+f$4u!~JUt!uY+vO7S4w!u^;CO6S4x!u^F!#jOa4tQ!#jDQ4tQ!#j964y!ty~!ty+a!tyT!#q154zQ!$3?]!tb&4u!x8+{!su`4t!tn0S4|!vgw!zj&\!zjI^!zj0O7S4}!tc~U!tcIW!tc4~!tc~c!tcIh!tc2!#r~+!{T\4j!tIIm!{>2!$4T$!s$5!$#OR!s+$7!s+$8i2A4__x!s4%Ai2B4__x8!s4$Bi2C4__x9!s4$Ci2D5__x10!s5$Di2E!s5$!$3Q$E!s+$!sP%:!s+$;!s+$<!s+$=!s+$>i2F4__p!t:%F!#t?Y!$Jd'12f9!$09%!$Wn'f9!#vD$^f;Q1^f<!sT0:!$0H$!sT-:O2S50O2f=!$0;&S5!$J`&3Sf8O!$\G+f8f9O2S52!$3y%A!t7&Q1vQ1`f3Q1wO2!sX&f?!sg$TQ5!$1=/!$b]%f8O2S53fAO!$a:1!s?%4f!$2\%!u-+8!$1`%gO2Q53O2S55fEO!$nq/6O2S56!v1&!#y@-9!#y@$5!uR%7!sZ,6f7O2S58!v7&!#~q-:!#~q$6!sZ%9!s<&7!tm%:Q12f;!$6B%S5;Q11f<!sA%<!t+,=!$7:$5=fCO2S5>!s=&C!#Gn$5?!w7%!sV,>!sV&@!us%!sS'!sc$Af>!sS1?!sS$!v^%!s7$A!wU$f?!sM1<f=O2S5BQ1`f>!we$!sW+>f?!$8s&!$8Q7!s+Y!$9/HA!s+$B!s+$C!s+$D!s+$E!s+$!$9MA!s+$Ff0Q1nQ1qQ1sQ1yQ29Q26Q25!$8o&!$9>&p,1S!$hq%3r!s5$c!$8:$1np,2UBfUfVf3f;f?fCfGfOfPfSfTfWfXfYON!$#83TQ2]!$#8A!}tE!#[%1!#l~-3z!#lO&5C!sE&!s/+!#\w4!sJG!t+/40!t++D!s`'D!t+=!sJF!t+04!t++!#]]&5E!t+=!sJ~!sJ&!#y|4!#wq'3wQ4:!#Y9&!u%$F!uH7=!sE+!w|'!s/,F!s/4!sJ~!sJ&!uHB@!uH0H!sv=H!s/4!sJ~!sJ&!ztG!#z+44BO1O2S5IQ!#yh+5J!sU35I!w{-G!uz-K!t9'!s/+J!s/3!sk9I!sk-!#gT&!s/,J!uJ4!|^G!zh=!t[BK!t[-M!sY'M!uH<!sJ>!t[H!zkG!t:F!sJH!t:G!z?G!sw+!ws=!s/,!y+>!|C~!|CW!sJH!#4/~!#4/1!sJG!#81~!#812!sJQ!#;;i!#=1a!{6Q!#4pE!{Z?!yVk!~N~!~N3!xBG!t^k!yVk!#4-j!yV8!#x3~!#x3~!#x3~!#x3~!#x3~!#x3t;Q!#x%%!#wP/!#w;,4Sf4!#vtP!#q&~4q!#pw+:!#[I'!#qy\:Q4cO3S5N!#dq,qQ4gO3S5O!t-`9!sr$dQ4iO3Q4k!t}b!#lv$4e!#^4HfQ36Q5N!#^4+!#pD~36Q!#nS+5PQ4l!t9zp!#a}/S5QQ!#q<^!#oKbcO2S5R!#oK$5SQ!#oKR5R!#ez+5TQ!#qeG!#m2a5R!#o,R5R!#o,75U!ty~!ty+a!tyT!#o,55V!#o,e5S!z2+W!su`5R!tn0S5X!vgw!zL&!$%h'5Y!zOB^!zO4Z!tf~!#o0N!tc-!t`~q!t`H5O!t`;!{T^!#8c&S5[!#4&G:!#9F$!#o;~!#o;$!s+$A!s+$B!s+$C!s+$D!s+$!#niG!#cbV!#mQ+R!%]L$!#mQ&3!#k2$\Q!$zu$!#mQ18!#mQ$3!#l}39!#h~$52Q5\!#m^6!s{$]f@!s_47O2f!%P0&!$gK$S!#mT%]O2fD!#jC'!#mH$8!#mH08!#mH,!sN'8Q!#ma$!#m<-9!#m<,!sK$:Q!#mR$!#m0%^Q11f;!#m0$_!#k\,!#lX%`!#lX&5?!$}D+!#m?$5A!#m5/5@!uY%!se$@!#lY$!#m$-5Bf>!sF+!#lW$!#lI~!#lIz!#lC-!#l@=n!%U1&S!#lD22A!#l@@M!#l@3UQ2\!$lRf!#lF'!#`Q52!$^4%!#`Q%a!sP3!#fL&g00Z1!s-&Z!s-%[;!$2g%Q46O3S5b!#fm+!t',!s/%8!$^G$5c!#JV+!t=$d!#PX&!s/+a!s/3!#g~4!t78!$l?$!t%-e!so'e!sx[}!sx2f!so'!s/a!wK6!$eS&!$bk-49O3S5g!tP0h!si3!s`5!w:+2m!$i@$5i!si0j!t]'!s/+h!s/4!sJ=!tGG3|Q!%BX+!tD&k!so'!s/b!yF4!#oy-!tM&!xC>!$lT'n!zN&lO3S5m!t{2n!t3'n!t3W3xQ!s}%o!s}2p!s}'!s/+!za5!yC=!tIH|!tI&!wE3r!s}'!s/>!zo5!xu5!snG!s\5!x55!v%5!w:4!yIl!s/5j!s/j!~nj!xu6!s/5d!s/F!u`5!{#4!#qq-!{q,oO3S5s!yF-t!sg'!s/+p!t3=!#3=4r!se4t!sA4!#4,4!v75!snG!s\5!#98'!v[+p!sn=!z,+!#9w-!$\q&!s$~!s$~!s$k!#`i>!#`K$Nf5!$YP,!#`W,!$Z'14R!$Yy/<!#a$-f!t-74Of6!sW9!$Z,7<O2!sJ0<!s>&8O2!$Z%_!$Ww<!$WB<4a!s@<`Q4l!#^m~!$N]%|O2Q!$NU'1dO2S5!$Fh&!s}Y:g00[Y!#XY&u!t$'8O2S5v!#Y>,!u%\20!u%%5v!srB4o!t4Y5!#[C,u!%WS,7!%Uu%5w!#TSHwQ36Q4Y!#Rz+!x<a4nQ!$Rh]4rQ!$PnG!sd:!$Qo;DO6!s|E!$P;D!$NbD!$N5D!$M`D!$LED!$K&,!#YA9!#XlC5!#XaG!#X_|i2G5__x1!sq%G!s+$!#XnBB!$HQ^G!$G~2!$HT'50O2!$HH&f=!sM0;!$D'%x!$HP-!%T9'!#Xk0|!$HJ'~Q1Gf3Q5!%~A+20!#YP$^f!%rF$1f4Q12f8!$ID$y!#W<%y!%}U1Q1^Q53!#YM&54!#Y=$^Q55fFO2Q57Q59Q5;Q!$FD'5=!sI%!u2$D!u2$!#W}2!sF0C!#W}112f;f<!s[%S5zQ11f>!ue%!#Wx~!#WxOG!s+$!$EIS21!#X/=3ssz!&&t$!&&;/!#X8/!&&\$!%sw&!#XC%7!#XC4!$E[5VQ2[!#XAD!%nR:Q!#U4/xQ5i!#FQ'{!sE6!#Si$|!sH&}!#D0&!s/+!sZ-5o!sL&~!sC'!s/8!#Dh8!#B$>v!#@x/!$ts1x!sC03!#An8!s:%f6!sa1w!sa06!$tIhF!#?~^lO2S60!#kl1!su:!%iW<H!tQX!tF&!#nt'61Q3I!#=VdvQ3J!#CR\!$uk<!t=:[!#l{X!%kj$!wK%kO2!#@yG!vO%3B!#@y,Q!$th$!#p9v!%To/B!#y?R3B!#y?6!tv~!tv+a!tvTb!tvU!%t@D!tI@B!t>0!#ABB!uuG!#I&$I!y`J!sU&K!#K\%!#A|:!#Atc!#AGGi2H4__p!sX%H!#9RM1^f6!#@K&lf4O2S62Q1^f7!%nz+!s@$5O2f9O!#rk54O2f;!#@e$!#Am$^f>!#?0+4!$a9%kO2Q6!s`$!$^+/3TQ12f5!#rg05!#rg$3!#?z04f5O2S63Q!#tz$!#rp-6!#rp$!&R-%1Q56Q3S!s1$f8f6!#A/+:!&1y-7!#@`S!%png!#?|$!s+$Hf0Q1mQ1jQ1iQ1sQ28Q27Q26Q24!#@,5!#?o$!%^6$3f?!#?W+OE!#?S3WQ2Z!#?S;!xs7!#?J,4?!#>O$64!#??248Q4<!#?^&6!%;q&!s/,4!s/4!sJ~!sJ&!tk'g00WUS66!s1%X>!uL$OO2S67Q3nO3Q5|!u0+8!s}=8!s},5g!sU&9!sU=9!s/4!sJ>!tEI!#cL'4!#c<'6:!sN'!s/~!s/N!tt/!%c>+6;!sE7~!sE+<!sm'!s/+;!s/4!sJF!#mN5oQ!#v}$!t7&=!sY'=!t7=!sJ>!z34!t@,!$`E'oQ2n!t@-!%FD&!s/?!{DG!snY8!sna!{&>!snP8!t^=!sJ5!|b~!|b3!#4<~!#4<2!sJ~!sJ}!wv~!wvX!yV~!yV~!yV~!yV2!#4s3!#5i446Q!#~;$!#4O%?!sP@!#uw,6@!t''!s/+?!t=3!#7^=!t-9q!t--A!t-4!s/+A!st3!t-,!#9y?!#7C142!#~j$6B!tE-C!tE=C!t3<!s/6!snY!y|5!snG!{8G!snP!{8>!w]G!zlG?!sn=?!sn7!#z/~!#z/~!#z/p!s$~!s$~!s$m!$^j@7!#a}0!s2+!%WF37!#|<A7O2!sJ0!$_G1S6D!%W@~!%W@8:Q4VO3S6EQ!$WqR!$L3+6FO7!#as]!so-G!#c>T4`!s@;61Q3H!#bic5PQ3IO7S6H!sg[Q!vlBt!#a|,p!#[B'O7S6I!tA[TQ3JO7S6J!sgC!$ZrD!$YAE!#`~b!$Zh'WO3Q!&C{$4tQ!&Cp%6K!#a?M6KQ!&Ce66L!u\D!$[$C!$ZSD!$Y5~!|2-M!|bB!~$$!$WVM!#};B!sw%!#};~!#};-!#bK6!#\&C!#{s-2!%Ep32O2S6N!#ai+l!s8%O!#bD&!sb,6!%E~36O2S6P!sb/!s8$Qf8!#bi06Pf:O2S6RQ!$VO06!#a<$6!~8%2S6!&m4,3R!t8%6P!#{2%6T!s@&!#bC$7!#bt07!#bt$4!sn%U!#b2&!$W0&!#bn-8!#bn$!%ER$6V!sQ'8!&Jm%9!&Jm':!&Jm&6W!sc'Q6W!&Jm$!%E\$6XQ5^Q!$W-'5`f?!t5+?!#}r$!&UI-5=f<!sF+<!#}r$!#~:'5z!s?&=!s?%!#}j~!#}j<!#dN5!#}:%!#d0$6!#d&+!#|k0!#d8$!#d-'!#|a&Q!#|c'F!#d63XQ2Y!#d6Z!#[1%|!s/&2n!$PD$6Y!#Js'Z!#FG&Z!s\,5m!sC&[!sC'[!sy366!s+$7!&;m&lO2O3Q5o!s~+\!sa'\!t/3!t8/!te&mQ!t`-]!sN']!t`-q!sC&^!sC'!s/>]!s/E2eQ6B!sy&_!sC'!s/>!sp5!uD4!snHZ!s/F!snY!#Pu']!snO]!se4!sn5^!sJ=^!sn=!tp5\!sn=[!s\=!s/5!zS4!z&G!x06!yaj!yV~!yV~!yV4!uNk!w-k!yV>!s/+!xx5!yV~!yV~!yV~!yV~!yV~!yV~!yVn!#[e4!yV>!#6V=!sn5!uN5!#7F=_!sn=_!sn=!xf>!sn>!yVP!snP!yV>!uNG!yVG!w-G!yVG!sn5!yV8!#aM~!#aM~!#aM~!#aM~!#aM~!#aMe!#`#~!#`#94\!#`#%`!#`#04_!#_R<61!#^}T!#aq`]O3S6a!tp1!#aD>6G!#_yO!#_ZD!#^aD!#^B~!#^B+!#\P~!#\P+!ws:!#[YCaQ!%5kg!%8`B!zj%!#\ina!#\i~!#\is6!#\i,!#[{&6Q!#\U42!#\U,!#]/&6O!#\A/6RQ6SQ6TQ6UQ6VQ!#Y|4;!#Y\$5x!#Yu2!%1h/!#Yu;E!#Yu~!#Yuc!$>q0!#Yu&store!#YuL!&{=-!'$H3!#q-$Q!'CB+\@!zF7O5!yr;Q2Yf0!t?/!#qz$!s$1!'QA%TfSO3ei2I5F_ctx!yq$Ii2J4F_ns!s4$Jf1f0O2n211100001012!s/$0!&'z$@i2K4F_sh!s4$K!sTEL6F_slot!s6$L!sVEM5F_re!t[%M!sUEN3F_c!s3$N!sS'0!sS<O3F_!tW%O!t$EP4F_lo!s4$P!t%=!vw&8f7!vw$Q3KF'!wM$QpB!st&!s+>i2R1k!t1$Ri2S1!~\%S!sN5o").
Qed.

Lemma KG_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= AB \/ (AB + 16 <= A /\ A + k <= UB - 16) \/ UB + n <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#'R;p%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI3gS1=!s:-=!sU=!tB$>!tP'?!td,@!tq,!s$=S1AO2S1Bp,1tO2O2Q10!u$'5nod!u&&@O1S1CO2S1D!uN0B!sL'!sa3store!ue1!t]+S1EO2S1F!sp4!s[$O2O2g0000S1GQ1GQ11!sN%f1!vj'f2!s2%B!s7$g002RS1Hf!tP/f4f3O2S1Ip,2A!sN$0g004LS1J!tq'2AB!tn$8O1S1KO2S1Lf4!t1&Ig00:2S1Mp,2UBQ!sE%N!uZ%!sd&UBp,1nO2S1Of4O2O2O2p,2KFg006QQ1J!s%$1g008OS1Pp,2rcO1p,2lo!sk$!s0$Q!t/$spQ!yI%QO2O2S1R!sd'!uB%<!yKJ!y:$=!y@'=!s%L!{@&SO1S1T!y:;U!s1,V!sJ9!sC%W!v@&!u$J!u15!s%J>!tS=!s$IS1X!{X,!ws&Q1;!s:%S1Y!wD1?O1S1Z!uRT!u-5!s>+!w<&[O1S1\O1!s$IS1]!u''!u,&Y!ts'!yx'!sB%S1^O2S1_!uQ-3!tB$p,1c!z>&1c!uA'!xd$S1`!s`%a!s[-X!}Y'S1b!}\%!t8/S1cO2S1d!sW-!#5>';!{u$ABO2S1eQ!}+0p,1SO2S1f!}x$S1gQ1Jg00:OS1hQ1N!}h+!u-2n!wE&OQ1fO2S1iO2S1j!uf'k!ua1!wdP!z>J!s_/9O1!s$cg00:kS1l!uf%!vm$m!v$%<PS1nQ1GQ!sC$UBO1Q12Q!sP+p,3grzO2O3S1o!uj1!yl$!sF'S1p!w?+!sq/!vp%O2p,3PGEO2S1q!sN%!s7%!t:3ss!sr$r!wE&rQ1X!w;%!wA's!wA'!|@%DQ!~d+X!#8l0!tZ%]!s;,S1t!s<'D!yo1u!sw-F!sw1!#8s'!sw/!s;&!sV'!{t/S1v!tz,w!s~-2p,3ctxQ1ZO2S1x!t403ctx!t22!s9%!s4$x!|~5yO2S1!vG${O2S1|O2S1}O2S1~O2S20g00<jS21g00>SS22g00?3!xQ$GO2S23g00?SS24!s9%Q1Qp,2spO4Q22Q23Q!s?,2!u-$1t!{L4=Q1[O1S25O1S26!y{'S27O2g00@3S28!~R/!s^/!yO'S29O1S2:!sc,;!uS$2<Q12Q2!#5a$6O1S2=O2S2>!tm7!tj8!|o-!t+'S2?O1S2!#@1,S2AO2S2B!sk8=Q!sQ1CO2S2D!tOL=Q2!#AN'!sg%EO2S2F!sV/=!u#74Q!#7D6S2!w|$H!tN6NQ1O!s=4!#?S%L!sV6!}M'!}C&!sG5!u|1!tk34!s/4=Q!xl,!s$=S2I!xx:!sr1!s53!s%-!yC%J!t:E!s$%S2K!v66!#E9&D!sB7!#Dr%FO4g00@PS2LQ23O1O3!s$5S2Mf7f6O3f0Q1RQ20!}o$_Q1~Q21Q2Mf;f:!sC%!s:$1JQ1aQ1}!sC&?f>!sC%!s:$1JQ1dQ1|!sC&CfB!sC%!s:$1JQ1kQ1{!sC&GfF!sC%!s:$1JQ1sQ1z!sC&KfJ!sC%!s:$1JQ1wQ1y!sC&OfN!sC%wQ1yg00A0S2N!#F>+RfQO2S2OQ1Q!#=F%2spfR!#4B'!sN$2OQ2<!#4B$2>!sC%S2P!sF1!#GK$Q2D!sF'Q!sF1F!sF&H!sF'R!sF01N!#<e&!sF'S!sF/!#=C'1Q1L!sH'T!sh1!{I'!u>&3PGE!sP'U!tZ1I!tZ&K!sF'V!t:1!#9-&!t=$!uG+W!sK2!#8Z/!sK'Xg00AKS2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2g00AgS2b!#88%!#8Y&!#FYR!s%;!#?D1V!|QE!s$;!#:+-!tq$!s5'!t{|!s%/U!toE!s$D!wi$cp-0p-0!#5O&!s%-22g00CRS2dg00D>S2eg00DjS2fQ1Gg00ESS2g!s1%F<S2hQ!s%'g00F[S2iO1O1S2jO1S2kO1S2lO2S2mQ!sf$Q!sa$Q2kO2S2n!s:1jO2S2o!s:1hQ!sv$2S2p!s9'iO2S2q!#46$rO3O3g00G:S2sO2Q2LQ2dO1O3S2tg00GfS2u!s8$g00HFS2v!sh$!s+,g00HdS2wQ1Gf6O2S2xf4g00IBS2yQ1GO1O4f2Q!s2,1!sc'!sX$5O2S2zf3!sG,O!sd$`S2{!s7$g00J>S2|g00JbS2}!s;'KMS2~g00KlS30Q30g00LLS31g00LlS32Q!sQ&Q2~Q!sG$Q!sB$PlS33!sB7f8O6S34g00MPS35!se:N4S36!uk%S9S37!s1%OiS38!xi$7O2S39g00N_S3:!s9$AO2S3;O3S3<g00OBS3=Q!sT&6O2S3>!ug$PLS3?O7O7g00QPS3@Q30O1Q2|!tW7Q!uU9Q!u,9Q!u$$Q3>Q!tH+29O2S3AO4Q3?O7!s^BAQ3=g00R2S3B!s7$!u3%!#Oz%2S3CQ!ua&;O2S3DO3S3E!t%&O7Q!uAC!tJ@7!t?-5O2S3F!s4'!#D2%2O3S3G!uP$<!tB&S3H!tC'g00RUS3I!tHV!sz%!u>'Q!yK:9O6S3JO7O8O8O8g00S\!sN+3!v;$Kg00T>f0f2g00U0g00UJS3Lg00UjS3MO2Q1nQ!s6$VJf0f2O2Q3MO3dg00W!tX$1Hf1O3O4S3Ni204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:!#5e;1Jf6Q!#>e$5!{w&Of3!#Ku+f4f5O2Q11f5Q1Mf3!y`$O!#]S'f2f3O2Q12f7!sd$O!#^u,3f4O2S3PQ1Mf5!s^&f:O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0!#@T'TO2Q1b!#V$$!#^F%!#^_,spfSfTf?fKfQO;i2;7__arith!wL$;i2<2H6!s2$<Q2NQ2PQ2aQ!#=<+!#9=&!s%/!vb7!#9X2Q2dQ2e!#893!s%5lO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO2S3X!sr03TO2S3YQ2oO3S3ZO3Q2sO2S3[!tI3!s^'g00WUS3\!s1%X>!sq$!~p$]!sy'UO2S3^O3S3_!sc'Y!tC1QO2S3`Q2qO3S3aO3S3bO3!tJ+c!tJ&!s/,[!s/4!sJ~!sJr!v`,\!s+$!vE+VO2S3dO3!v91RO2S3!x^+oQ2pO3S3fO3S3g!v@+h!t&4!w0+`!sa-!v}$iO3S3j!sa+k!tn'!s/+h!s/4!sJF!zQA3WO1S3!zP$mO1S3nO1S3oO1S3pO2S3q!ui1nO2S3r!s:1mO2S3s!uT3!sC&SO2S3tQ!uQ%uO3S3v!#N,$!uZ&w!t|'w!uZ=!sJF!v|,qQ3v!t++x!sN'x!t+=!sJ>!{%~!{%{!{MP!y#+3p!#>v$y!vd'XQ2m!wl-z!si'!s/>!zQG!snP!y1G!x'>!t:P!y?b!u&P!sJG!~Yb!zw~!zw~!zwD!xBu!wR>!{Z~!{Z4!wv~!wv~!wv?!#Qi&!s$~!s$~!s$~!s$~!s$5Q!#V#%Q!#Uz3Q2zf4!#UH%9O2S3{!#Uk$!sH/!sC$:O2f7!#Ub+S3|f;!#Uq-f!t'2x!sE/f3!sx6;O2f8!sJ-!su0O4Q!#Ve%!#SpRI!#R'a!#]9$6O1S3}!#;T$~!#SL&CO2S40O3S41Q3=!s<'WO2S42!#T`H!sX%XO2S43!si$~!#T='S44!uJ<!#RA8=O6S45!s[R>O6S46!v\|=Q!vT&47!ud'EO2S48O3S49Q3=Q!vIJ!v>%47!#V9&4:O7S4;!uM;?O6S4<O7!s$%Q!#ZDv!u]%9Q3DO3S4=!#ZR+3}O2S4>!uM+!t'\4>!#[L&:O2S4?O3S4@!#Y8/!t'Y!#[c,2JO2S4A!wb'KO2S4BO3S4Cg00YJS4DQ!u@b!t#%!#~X&S4E!vG,1\O2S4F!xA+G!v3HAQ4FO3S4H!y#$@!|?+!s$%S4I!x\w!}U&9!tz+J!z8;@O6S4K!z2y!v[&>!#3cH>!#4C,`O2!#`wL!~jtC!|3&L!~OT3C!w8+MO7S4N!w=;AO6S4O!uSF!#bA[!{n+S4P!sm<!~J_4BO!uj%!{x,Q!ue;BO6S4R!vbDH!sv2S!xnHH!#g1`9!tC2T!wZw!#93$!}G+!taB<!#93/O7S4U!tcx1!tcT!#>0/V!tcxL!tcUC!tc-W!tc+!#ke]7!~l1:Q1GQ27O2O3g00X!#[Z$>!s>';O2O3O3S4X!u&I!|O%X!se'=O2!|W2!#le&!s$3Q3KQ3N!#kk$!#k_$!#kV$!#kN$!#kF$!#k>$!#k6$!#k-$!#j~&=4__x!s4%=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x10!s5$@i2A!s5$!#k`$A!#kf$!#k^$i2B4__p!tH%Bi2C4__p!tP%Ci2D4__p!tX%Di2E4__p!t`%E!#hfV!$$h'12f9Q1CO2!$9],f9O2S4YO2S4ZQ1Jf;Q1Jf<!sZ0:Q1E!sZ1:O2O2f=!#m#$!#mH&!#ma%;O2S4[f6!s=/6f7O2S4\Q3O!s=&hQ1Mf8Q1KO2!sQ/!#>{$f9!#m}'8!tn%]Q4\O!$>,+4^!sW'Xf6O2S4_f@!sk4!s}$1f6!#;Y$2!uI06!tv$!uI%4_O2S4`fCO2S4a!sJ,5!t%%bf:!#oC%J!v-,KO2S4cf5O2fE!tz+<f=O2f5!#p5+4\!sU&AO2S4d!t^%;f7O!#p;,B!v{$f<!sl,!sU&efB!#pe0B!x%$f=!sP+=!sP&f!sP3<!wL&gf>!sS+>!sS$f<!sP1;f<O2S4h!$=j$f=!}`$Q28f>!}R%2S4i!si'Q4i!}$$f!s?$!#r'7!s+S!#r[H=!s+$>!s+$?!s+$@!s+$A!#ry-!s+$B!s+$C!s+$D!s+$Ef!ua'TfSO2S4jQ1NO2S4kQ1^Q1cQ1vQ1uQ1t!$1j&!$2?&p,1n!$Sh&S!$JQ%!#sr$1cp,1tfSfTf3f;f?fCfGfOfQfRfUfVfWOL!#sk$!#se,QQ2`!#se>!}wB!#YK$!#iX+!#kE1lO2S4l!#f7,!s/%tQ3f!#U]+sO2S4m!sq3!sh&oO2S4!$-5&3YQ3i!s[-o!s[&!s/,m!s/4!sJ=2eQ3g!sp&p!u@<!u5/3u!u&0q!sx'!s/+p!s/4!sJF2eQ3j!sy&r!sC'r!sy=!sJ=!u4,^Q!#w'+4s!sE7b!sE+t!sm'!s/+s!s/4!sJ~!sJ&!tk,d!tt,2o!w5-u!sP?3aO3S4!#pl'4!#db&!s/,u!s/4!sJ=!#qi-!t:,!#n4,4!#f6&!s/?!zBF!y?G!t[+!{n,^!t[1y!sY'!s/>!yUF!snH!y%~!y%3!sJH!x<F!sJ~!sJ5!v>~!v>X!xfG!sJP!#5La!{{G!sJG!wv~!wv~!wvE!~&~!~&4!wvk!#5c@!#p}+S4zO3!s$~!s$~!s$~!s$~!s$1S4{!#q'>wQ1Gf4O2S4|f:!s5&8O2S4}!#q533{f6!#q-,4~f:!#q->z!sE/!#q-'3|!s\1O4S50!#ppY!#nfS<O6S5!su=!#o$;4;Q46!#fd%52O7S53!#X~B!#g3[4JQ4<O7S54!sg[NQ4KO7S55!#ZrY!#bCS4Q!#cLG!#Zy+Q!#aE$S56!#aHd!#`sD!#_XD!#^=D!#\zn!#\t'AO2O3!#\WM!s`,C!#\WI!#\U^!s+$=!s+$>!s+$?!s+$@!#[}-!#[u$!#[m$!#[e$!#[TQ!#XR,8!#[Q38O2S57O2Q1Jf:!#[S&!#\&/EO2S58!#Y-%Y!#VN&O2S59O2S5:!#Xs+4Q1;!#X\$!s:&4b!s=&A!#Z+'hQ1Mf7!#[K$!sO,!#Z^&8!#Wb'7!s2$4b!#[H,5;!#[H+5O2S5<f?O2S5=!u$,4[!tv%5<O2fAO2S5>!uB,4!s\%?!t4%!#Z{,!#]&%!%&c%5?Q1M!#[7&5@O!$L-+:f;O2S5A!%&V&S5B!u\,8!u\&S5CQ11f9f6O2S5D!tM,@!vi&E!#\K$1Q4df!t+$S5F!sL0C!#Yf$!s7&;!#[8$5Gf@O2S5HO2S5I!#Zl,!w:%!#\:%4e!#ZH$S5!v0'5AQ12f<!{o%!#\^+2C!$Mv$!#Zsc!#Zm`!#Zg;f0!#ZJ\!#ZF-!#ZD0IS5K!#ZG3RQ2_!#ZG]!#>9,!#<SD!#:rf!#:SD!#:4D!#8c~!#8c~!#8ciE!#8c[G!#8c~!#8c~!#8c15:Q5;Q5=Q5>Q5BQ5CQ5DQ5FQ5IQ!#3A4E!#3A0G!#3A~!#3AdQ!~B6SQ2^!$ZJA!vXH!#N:$!#][+!$XE&3`Q2pO!#[~'5L!sP&!s/b!t7,t!s/'e!#`I/5M!sk=M!s/4!sJ>!u#j!t^l!uN~!uN~!uNE!t^e!$GJ~!$GJL!$DRC!$s:-!sC-4}!#R>-f9!#R;8!s:%!$D613{!$E%-!sa1!$D/[!#R=S;O6S5N!s[;!#RW=;Q45!$9}'5O!#<nC!sm:!$Bk;4<!$3fX!$>,$CQ4BO3S5PQ4DQ4!$sX'4KO!$AY{!$C:%?!$2h&5QQ!$7IG!t9:!$/bV=Q!$9h/4JO7Q!$66$!tRB!$8u\!$wS+!$8rP!zL9CO6S5R!tGG5P!w-+S!#A'L>!$9j25T!x}H!$7Y[!x}+!$23G?Q3;O3S5UQ!$7g0!tnx1!tnN!t`%!$7d,!t`x=!t`U9!t`5!tI:5SQ!x[$!#FW~!#FW$!#FQ<B012Ei2F4__p!sj%Fi2G4__p!sr%Gi2H4__p!sh%H!#C[Y!#X>-7!#Xo37O2S5V!#Xo$9!#Xt&!#YH/!$5?'57!$/P&!#T2$WQ1Jf=Q1Jf>!#XJ+3!#Vk$7O2f?O!$5a'5VfAO2!tY3!$3v'5VO2fC!#W]%1Q5?!$3g+fEQ!#W['6!#W[%X!#I#&4\!#WR&!s~,=!#W-%Y!#W-,=O2S5Z!sL2CO2S5[!#W1&5G!$7c$!#J>+4]Q5@!sC&Af8!#J0Y!#I|Z!$1zA!s+$F!s+$G!s+$H!$24%L!$~E$!#V[$jQ1gQ1e!#Vd=!#VW/!#Vs'!#V`1!#V\$J!#K=3TQ2]!#K=l!#u35!s/X!#Ed'!sA>!sJG!t^~!t^X!uN~!uN~!uNE!t^f!#JS~!#JSh!#Ii%9!#uu%7O2!#JZ69!#JZD!#KJ&9!#uo54~!#Ka-!#JUF!#Hw~!#HwP4CQ4D!$N:+!t+<G!#I''!#I,~!$X=+5\!#I,~!#I,6!$gi/SO2S5]!$\0$5^Q!$\0R5]!#AG'S5_!#Is~!$S?-S5`!#IvR!#H~G!$[j45aQ5R!#x['!#I-}>!#I-N>!#I-%b!#I-/S5cO7S5d!#I4}!ttI!tf%!#I4~1GQ!zk&!t`O!zk0e!#I7C`Q5a!#I7~!#I7J!s+$F!s+$G!s+$!#HwZ!#Gw55X!%DB$!#y</!#H&,!sB%4_fAO2Q!$TX'5?!$U@$!#xR,6!#xR'!$TL,9f:!s:%!#Gh,5Y!$Vi,9!#wC%f!#GB%!sI&[f:O2Q!#Gw0:!#wO$!#Gt+:!sX-4]!#H['c!#Gp~!#Gpk!$Rj+i!#GiC!#wO'!#Gm+2A!#GiJUQ2\!%GLQ2t!#?O8wQ1Gf2O2S5gf5!s;03O2f5!#?5>!#?;&!sK-!s23!#@U/5Q4|!%$#`!#[687O!$|{<!#cP<J!t4R:!t4>!#8+?!$sZ$!#=5-TO2!%V#,7!%TX%5h!#5LHhQ3=Q4!#wP&!s$,!#?SY5QQ5N!sdF!#9???!#<O/!#7'C!vQI!#yC2!#7K]!#73B!#6pDJf5!%TY%Jf7Q1Jf8!#5}$f1Q3P!#4T$3P!%|<1!$0h+3!#xl$!%T}$!#58$f=!s4%3!#5/;!#4iB!$`?G4j!%kz0cQ1qQ1pQ1oQ1m!%~O$!%~_/res!%lD%Tf7f?fRO>!#4,3VQ2[!#4,5!vI&!#Mw$2eQ2rQ2!%dc/!#LY=5g!%d6/!%dB1!s2'!#o6Z!%#`;4O6!{aE!$'Z,!#@b:!t+95O6!{OB!$%v$KO2!{W6!{UL!{C'!zw0!z8'1O2!z/%1!&;o&0f5Q!%qN$2!z96!z31!%[5-Q4j!%r3%c!&<r%T!y6$6!y64WQ2Z!$e|m!$e:'n!%U-$5i!#~$'j!#Um&j!s\4`!s\-qO!#~[+!%DE&!s/?j!s/F!snX!tm,!%TT&!$h>5!$a^'tQ5i!#V#-!u6$l!sz'l!tXO!s\4!$Tq'!sn5!$UX4!sn5!sJ6j!snOj!sJ4u!sn=!$Xp3!sn6!sJ+!$U'3!wpY!x`Y!$W\4!wv~!wva!tp,!snG!wvj!wd,u!sn`!xf6!zFk!w-j!xfk!zFY!{6k!s\5!|w5!v>,!wv~!wv&!$lG5!wv~!wvW!~`6!w-X!wvS!$c2~!$c2~!$c2~!$c2~!$c20!#l3E:Q!$bx0x!$bcD3{!$b^0!#km1S5m!%TP~!%TP8CQ40O3S5n!#g|04MO7Q52!#j|x!#dO+DO!$560!su_?Q4AO3S5oQ3=Q5b!sx`B!sx$F!$8>%pQ4D!trb!%Nr-25O2S5q!#grNFQ5qO3S5r!uR$o!#V&1S5s!#V'Z\!$fb%t!sg[_!$fb%u!#mh|!w@-!#mer4?!#me4!taG5p!#jU,!#Z|?r!#Op27S5v!#Z;_!tP&!{G'S5w!#[2`!#Z;0S5x!suC!#n{x!#40%!#n{O!#sq+y!#4XD!#mcG!tqF!$i`~!$i`~!$i`52!$7o32O2S5zO2Q59O2Q!%D=$4_!$gi${!s3$`!$gY$|!#m|+9O!#m|09!$gP5;!s:$O!$6p&h!$gD+}!s7$bQ5fO2S5~Q11f:f6O2S60!t1'Ef;O2Q5HO!#n$0C!$fQ/!#n$/g!%CT&4f!$kP$S61!st'Af<O2S6!#oD&<!so%!$fe~!$fe|!$f]<!#nX&!$fe<!#[,3XQ2Y!#[,vm!#[,$6!#XB'6!&Ue$dQ!s/>!#[?5m!#[?/65!sY'!s/b!t[F!snG!#[QR6!#EE/!uH$6!sz'!s/=!#LN'!sA>!sJ,!ts4!sJ6!uc4!snQu!sJ=!#PM3!t:6!sA'!%@A73a!v;-7!sb'!s/a!%?u-!%BO+68!sN'!s/~!s/N!wA,!sA=!sJ~!sJ5!x1+!vo4!xU6!sJF!x^,y!|&-n!x^-9!sk'4!t7=5!st=q!#3<,nO3S6:!t&-;!sy4s!sp4q!y>,!sb0<!tK3!|b>!{<6^!u\1=!sk=!t7G!~~O!s/6!#4|4<!s/4=!s/4!#5uF!sn5;!s/4!s\5!t$59!s/3!zHl!|p~!|pW!sA5!s/~!s/G!#6nd!&3o~!&3o~!&3o~!&3o~!&3oA!#\L~!#\L947!#\L$6>!#\L1:!#Y=<!%@eV!#^>`8O3S6?!#^>5!%Aa&!#PjE!#YwC!#YXD!#Y9D!#V7D!#UbD!#U5D!vkW!v]&!#Tk'!#T>F!t6X>!t62c!#UN~!#UN&6?!#UN~!#UN~!#UN0!%t7$!%?g52!$ev-z!%?d+!#UY$5{Q5|Q5}Q5~Q!#TC+8!$C+,9O!$dk/A!#TJ2!%;]$!#T1$!#T#-E!#T#~!#T#x!%;^C!#TK&!#T#J!#Sv,!#;y&!#n<+!#m5$Q!&r=+\@!zf7O5!z<;Q2Yf0!t?/!#n%$!s$1!'$C%RfQO3ei2I5F_ctx!y{$Ii2J4F_ns!s4$Jf1f0O2n211100001012!s/$0!%}/$<i2K4F_sh!s4$K!sTEL6F_slot!s6$L!sVEM5F_re!t[%M!sUEN3F_c!s3$N!sS'0!sS<O3F_!tW%O!t$EP4F_lo!s4$P!t%=!vw&6f5!vw$Q3KF'!wM$QpB!st&!s+2i2R1k!s}$Ri2S1!&$i$S!sN5o").
Qed.

Lemma KG_obj : forall A k, ((6807552 <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#&^lp%1p%2p%3p%4p%5p'2g0000S10Q10g0030S11g004LS1!sA$NS13g000jS14g001HS15Q!s%Fg003gS16Q!s%3!sF%6g001mS17O1O1S18O1S19O1!s$IS1:f1O2Q!th$3JS1;f1f0O2Q14!tiG!t[16!s%L!tz&<O1S1=!th;>!s1,?!sJ9!sC%@O2!u8$!u&L!u35!s%J!s}J!uT&AO1S1BO1S1C!t}/D!s/'EO1S1FO1!s$aS1Gf1!ux+;f2f1O2g008OS1Hp,2rcO!xO+2RS1If!sR$1!sU&4f3O2p,1t!sg'p,1t!vh$!tm$JO2S1Kf4O!s[05f4O2p,3res!s],3res!yMO!s28!s%/!v9&S1L!ub,MO1!s$ES1NO2S1Of5!u,16f5O2p,5nod!u//!s6%!u1$MO1S1PO2S1Qf6!sc17f6!sc$store!sc-!s6$!un1!ts+S1RO2S1Sf7O2O2p,2KFg006QQ12!s%$3Q!wi+p,2lo!s}$!s0$g00:2S1Tp,2spQ!wM%UO2O2S1V!sd'!th%KQ1@!t]&G!x6%O2!t--J!s:%S1W!sW-4Q1LO1S1X!s_&:!s_'!sa&W!sO'!yW,!tJ%YO2S1Z!t,-4!{T$p,1c!u2&1c!v&'!~6$S1[!s`%\!s[-G!yQ0O!t5/S1]O2S1^!sT-!yq+J!va$ABO!sA/2ABp,1SO2S1_Q1O!sB$g00:OS1`Q!v^$UB!t`$CO1S1aO2S1b!sl2!u:+nO2S1c!t$+UB!s:'dQ1_!uy%!uC%e!ux15!s%F!#3J-!#3qO6Q!#38&!s$_S1fg00:kS1g!ut%1!vH'<PS1hQ10Q!s@$UBO1Q1;Q!sM+p,3grzO2O3!ug1!#5:%i!sF'!wY+!sn/!vx%O2p,3PGEO2S1j!sN%!s7%!t73sszO2S1k!y/&kQ1G!w<,O2S1l!w>'!{0%Q!{a0!~5'!tZ,:!s;,S1m!s<'Q!z-1n!sw-S!sw1!~I&!sw1!~^/S!sq1oO2S1p!t},q!t%-;p,3ctxQ1XO2S1r!t703ctx!t52!s9%!s4$r!}=5!uG$!~4$uO2S1vO2S1wO2S1xO2S1yg00<jS1zg00>SS1{g00?3!xQ$0O2S1|g00?SS1}!s9%Q1Up,2spO4Q1{Q1|Q!s?,;!#8^-!{428!xo%~!yx+20O2g00@3S21!~f/!s[/!yO+22O1S23!sc,4!uP$25Q1;Q25!sb$AO1S26O2S27!tj7!tg8!|l-!t+'S28O1S2!#AI,S2:O2S2!uT96Q!sQ1<O2S2=!tOL6Q28O!}//2>O2S2?!sV/6!u#75Q!#C<6S2@O2S2A!tN6bQ1d!s=4!|[$!#5o&Q1aO2S2B!sc6!}Z'!}P&!sG5!v11!tx35!s/46Q!xy,!s$=S2C!y,:!sr2!s52!s%-!yP%!#5iKS2!uT5!#>1+Q!sB7!#=h%SO4g00@PS2FQ1|O1O3!s$5S2Gf:f9O3f0Q1VQ1y!}y$ZQ1xQ1zQ2Gf>f=!sC%!s:%2Q1\Q1w!sC&BfA!sC%!s:%2Q1^Q1v!sC&FfE!sC%!s:%2Q1eQ1u!sC&JfI!sC%!s:%2Q1lQ1t!sC&NfM!sC%!s:%2Q1qQ1s!sC&RfQ!sC%qQ1sg00A0S2H!#@t+UfTO2S2IQ1U!#=g%2spfU!#4L'!sN$2IQ25!#4L$27!sC%S2J!sF1;!sF&=!sF'K!sF1?!sF&A!sF'L!sF01b!#5T%d!sF'M!sF/!#=X'3Q2B!sH'N!sh1!{I'!u>&3PGE!sP'O!tZ1C!sp&!sF+P!t:1!#D_/Q!sK'Q!sK2!#8g/!sK'Rg00AKS2SO2S2!vy$UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2g00AgS2\!#8B%!#8c&!#LJR!s%;!#?N1?!|QE!s$;Q!#J~0!s5,!t{|!s%/>!toE!s$D!wi$]p-0!#5L&!s%+{g00CRS2^g00D>S2_g00DjS2`!#U2$ESS2a!s1%F<S2bQ!s%$g00F[S2cO1O1S2dO1S2eO2S2fQ!s^$Q!sY$Q2dO2S2g!s:1bQ!s]$2S2h!s9'cO2S2i!#3n$g00G:S2jO2Q2FQ2^O1!s:%fS2k!s5$g00HFS2l!s`$l!th%HdS2mQ10f4O2f2g00IBS2nQ10O1O4f1!sN%Q!sI%5O2S2of3Q!sG+O4g00I`S2p!s7$g00J>S2qg00JbS2r!s;'KMS2sg00KlS2tQ2tg00LLS2ug00LlS2vQ!sQ&Q2sQ!sG$Q!sB$MPS2w!sB:N4S2x!u9%OiS2y!wW$AO2S2zg00OBS2{Q!s<%2!x/$|!ty$PLS2}O7Q!s}9Q!sx$Q2|Q2{g00R2S2~!s7$!t+%!#W9%2S30g00N_S31!s>$JO2S32O3S33O4Q2}O7O7g00QPS34Q2tO1Q2q!t=9!tT>g00S9S35!tN-7O2S36!s4'5!t\+7O3S38Q2{Q2z!tO&Q!tH&g00RUS39!tMTQ!sw%!uH+g00PlS3:!sX7f7O6O7O8O8g00S\!sI,uO2S3;g00T>f0!ys$U0g00UJS3<g00UjS3=O2Q1hQ!s6$VJf0f2O2Q3=O3dg00W6!u`$If1O3O4S3>i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8!~f72Q13f3f4O!s/$4Q1Tf2!y,$O!#Yh+1f2O2S3?!sL%!#<8&2f3O2Q1Tf4!sV&f7O2pB1000!s++123!s+$4!s+$5!s+$6!s+$7!s+$8f0!#<r'WO2p,2lo!#V1/spfVfWfKfTO8i297__arith!vB$9i2:2H6!s2$:Q2HQ2JQ2[Q!#9O+2]p-0!s%+!uq4!#5_%Q2^Q2_Q!#5P&WUS3@!s1%X>Q10Q24O2S3A!#4w,!s%2eO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO2S3HO3S3I!#5h/3CO2S3JQ2iO3S3KO3Q2jO2S3L!ta2Q!t\$Q!tO+3FO2S3MO3!st1BO2S3N!st$!sq+O!sq4!tQ'3NQ2hO3S3P!sS+Q!tFB2bQ3GO1S3RO2S3S!tN+3J!sq&T!sq+U!sq&!s/,!t''!ta+!u]+!s/,O!sS4!sn~!sn~!snz!w^+!zF/3RO1S3VO1S3WO2S3X!y'1DO2S3Y!s:'fQ2gO3S3ZO3S3[!wt+\!t8'\!tn=!sJ5!u^5!snk!xv~!xv~!xv~!xv1!sn~!snY!xf=!zq82bQ3WO1S3]O1S3^!#>E$!sO13]O2S3`!s:1EO2S3a!#3{&YQ3N!#QZ&!{-&b!t_=b!s/4!sJ>!zk~!zk,!#Fc'!s$~!s$~!s$kQ!#IT%Q!#IO,!s+'of4!#H{+f2!sC1mQ10f6O2f7!sJ-!s2-!#Iv-!s:%f3!sh67O2S3c!sk=O4Q!#J=%!#G-;!#Iw7Q!#F5W!#GW-!#P&$AO1S3d!|2%eQ!#I&%PO2S3fO3S3gQ2{!s<'@O2S3h!#Gj&!t7A!sX%GO2S3i!si$e!#Is'S3j!uJ;!szG:O2S3k!sz0!vA<!#H_89O6!vs|6Q!vk'l!u#'RO2S3mO3S3n!u+$!v`J!vU%l!vU-o!vUYk!so0!v3;:O6O7!s$'Q!#NYB!tVW!uG$!vE&BO2S3p!ta&S3q!td;;O6!t\z!wb%!#pl&S3r!#P00!#Ra@z!{|-[O2!wj+!txZ!z4]30Q!#Sb$s!yqU0!u,-!wD9<O6S3t!uME!#SH]l!u$I!|H%6!{s-u!tc~e!tcIg!tc4v!tc~!wu'S3w!sVBs!tf4xQ!#Yb]!{O'IO2!t#$7!tW+y!ue[!#4u\!uL'S3z!vTH!{x'S3{!{}J!t0,|!{`-!x#^5!}e1!vk$20O2O3g00Xg!s5$z!s>'4O2O3O3S3}!zBI!s}%}!se'6O2O3!xm2O8!s$3Q3;Q3>!#[m$!#[a$!#[X$!#[P$!#[H$!#[@$!#[8$!#[0&;4__x!s4%;i2<4__x7!s4$<!#[D$i2=4__p!sn%=i2>4__p!sv%>i2?4__p!s~%?!#Y+E!#[N,5Q1PO2!#~-,f5O2S3~O!#~,+f5!s3$f7!s_06Q1R!s_16O2S40!s_/6O2f8O!$%X'Q12Q3~f:O!$-Z1!t/%3f5!#8@$2!to3JO2S41!t9%3~O2f=!#]`-4!u$$42!s~%!s9$:!#>X$43!$8$4!ts$4!sR1PO2!$6J47O2S45f8!sO+8!tW$!$66&3Q1If8O2S46!s\$!ui'!sV-f9!v>&S47!vC+!sY$8!t9/9f:O2S49!$$^$f;!{#$Q21f<!zq%2S4!t|+Q4:!zG$f9O2!#`=3!s+M!#`gB;!s+$<!#`s$!s+$=!s+$>!s+$?f0Q1YQ1]Q1oQ1n!#sb&!#t7&!$4~$p,1cp,1tfVfWf3f?fCfGfOfPfRfSfUOD!#a:$!#a4,KQ2Z!#a4/!zn,!#N,%!#K52mQ10f2O2f1!s2&3O2O4S4;!#IlB!#7Z,!#4&c!#3|':O2O3!#3_N!s`+<!#3_7!#3OL!~7-!yj'0f1O2f!yR$<!s9&!#g>$f0!yh%=!sR&3?Q1;f3!u5%!zx'3!tb$!$BU$!yJ;f0!xL+RO4S4>!x?4LQ2Y!x?J!wy~!wy?>!wy\@!wyl!wP5>!wP1@!wPCQ!wB6MQ2X!#ji;!#8lB!s%+{Q!#gx/!#b}&3SQ3KO3S4?!#Z\&4@!sS&!s/>!sn,!#[a1VO2S4A!sC'H!sC'g!#hg$4BO3S4CO!#[p'4D!sw<4AQ3T!sP-E!tR'!s/+D!s/4!sJ>@!s/j!t:G!t^~!t^3!vV8!wD23MQ3PO3O3S4F!vo-G!si4M!s/'NQ3ZO3S4H!sS+I!udO!sS+G!udr!sw,!t^~!t^O!x|~!x|3!#f@13^O2S4J!xZ4!#em'JQ2fO3S4K!#`m&!x6$L!st3!si,a!xc$!sP+M!tO'!s/+!sb>!z;>a!~Y$O3S4N!tX0O!t-4!s/+O!s/4!sJ>L!sJ=L!sJO!t^~!t^4!{Q~!{Q|!t^~!t^~!t^~!t^2!~i~!~i3!t^~!t^}!wv~!wv4!~N~!~NX!#4-~!#4-z!yV~!yV,!#vz~!#vz~!#vzq!s$~!s$~!s$m!#yrCmQ10!#Yd$P!#yw99O2S4Qf6!#y5,:!s2,S4R!#y}I:O2S4S!#yq-S4T!sq/!#z$^!#wv;3t!#wAQ=O6S4U!s[<o!s^;>O6S4V!#tm&S4W!#s:w!#x7,23O2S4XQ3!#Sj%!s<&DO2S4Y!#T]'!t3\4Y!#v$&!xo$ZO3S4[!#Uu+4X!#k[&NO2S4\O3S4]!tD_!$HX$!#V:'1aO2S4^O3S4_g00YJS4`Q!uND!wb:?O6S4a!#WbI2zO3S4bQ2{Q4[!#W]+!#z4~2{Q4X!#lc&4c!u=;@O6S4d!#x2~!#x2:p!#x2$4e!#o8/Q3qO7S4f!t~;AO6S4g!#wcE!#vHD!#u,}!w@+!sSA4]!#]_1!#vg}p!t`Ie!t`2S4h!tcD!#v/q!xh:BO6S4iQ3{O7Q!#tsi4_!v3Ib!#t&C!#t+Z!s+$;!s+$<i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x10!s5$B!s+$!sO%=!s+$>!s+$?i2C4__p!t1%Ci2D4__p!t9%Di2E4__p!tA%E!#btW!#pI,8!#tk,!#pc$2f:Q12f;!sM09!#tY39O2S4jO2f<!#tJ&S4k!#q{&;f6!#sz%lf7O!$xI+f7!#?6$m!sI&N!#tZ'`Q1Tf3Q1a!$Re$Q12f>!#f@&f4O2Q4mO!#u\/!tT%7O2S4nf@O!#uH07!tL$!uL&nO2S4ofB!#s8'4!#uU%!sQ$=!uP$!#u<$S4p!sI'4!sI1!#u6'S4q!sI'5f;!sI+;!uB$!%+@/4m!sF1J!uP%!s9&I!v_%r!#uP$fI!sX$9!#uB%sO2Q4jO!uG-:f;O2S4tQ1Tf<!vD$!t%+<f=O2f:O!#t|^!#u&T@!s+$A!s+$B!s+$!#u<5!s+$C!s+$D!s+$Ef0!u+$:fWO2S4u!#u[&cQ1pQ1nQ1m!#ua41S!%'J%!#uj%tp,1np,2UB!#uo%;f?!#uo%Q!#uq%K!#l<3NQ2W!#l<A!|CC{Q!#fx7!#lB'4AQ4?!#H$&jO2S4v!#N1&!s/=!#`d-4C!s`+w!sE6!$Uv+4x!sm'!s/+w!s/4!sJ>v!s/j!t:G!t^~!t^3!vj0F!vK+y!sN'y!ttO!s\5!vTk!t^~!t^X!x4~!x43!|L,!wq/N!|A-z!sY'!s/~!s/~!s/~!s/%!yw~!yw|!}7~!}7~!}7~!}7~!}7B!t^~!t^}!wv~!wv4z!s/~!s/~!s/~!s/1!yV~!yVQ!#i:~!#i:~!#i:~!#i:~!#i:~!#i:y!#h>%:Q!#i5%!#h\0!#i^&!#h3,!#hi'4T!$di-!#hJF!#fQ~!#fQ$3dO2S4{!#fQ'!$S8'!t$^30Q4XO3S4|!#f;,{Q!#f0$}!#f0d4YQ4^O3Q4`!t}crQ2{Q4Z!#[,H[!sS$|!#ev~!#ev0{!tf'4a!#eX~!#eX9!#kQ%<O2S4~!#ec$50!#ec0!u;G~!#cD+!#goF!#eo~!#eoE{!xyI}!#eo~!#eo/!v^+!sSA!w`&!t`N!#elq4g!#eQL!$_rC!#3L'^O3!#e2~!#e2'!s+$@!s+$A!s+$!#dq;!s+$C!s+$D!#[3S!#cP'41!%6c$!$J+'f6O2S51Q!$Xe$!#cF17!#cF$!sX-!$YT%!$W9%4mQ51!#cM040f?!#cC-4l!#c<%0O2fAO2Q4pQ!#bQ-:O2S5!t\':!#bT7!$YO/JO2S53!#bW%!#bM'HQ!#bB24tf<!#b1+!u>%!#b2~!#b2gf0Q!#az+!#aw<n!%eA&S!#a{-2A!#aw<J!#aw3OQ2V!$O5d!#a};g00Z1!s-&Z!s-%[;!$qt%Q3XO3S54!#bF,B!#A4&jO2S55!s|4S!$CW22g!%:8%!s[+6!s[&!s/,5!s/4!sJ~!sJ<!u;,aQ!$L9+57!sE4!#eW&!v7/!s`+!$MQ$!ue-8!t6'!s/+7!u/O7!se4!snY!sJX!$I1=!us6Y!$I1%!uu09!sq6!%9y+5:!tA'!s/+9!s/4!sJ~!sJ'!w>}!sn~!snX!sJ~!sJX!uNY!xBF!#fq7!zh+!$RF05;!sv=;!s/4!sJ>!z&Y!vjR!%98~!%98~!%98~!%981!#SS$Pf5!#Sj,!%9J<4S!$>G/;!%9C8!sW/Q!sK/!s20!$>c6;O2!sV23c!$>Xy!$={<4V!st<oQ4a!#Qc~!$;C%f!%$w$!#PD%=O2S5<!#TJ_0g00[Y!#J'%5<!t$'CO2S5=!$lL,!u%]i!u%%5=!srB4d!#WSXz!#XM+!u6,6Q1BO1O2O3S5>!#OBH>!sn$i!#Vw1!x<\4cQ!$;%F!sd;fQ4i!#Tv~!#Tv+!$8j~!$8jOCO6!#R<l!y,&!%,At!#R/@i2F5__x1!%aj$F!s+$!#R>BB!$7q[0!$7M2!$7t+jO2!$7o&f<!#QX,3!$7m-:O2!%+<$O!$6X/f!$7]'hQ10f3Q4m!&1V+i!#Rn$2f?!s8%f4!$8%$9O2S5!%w]%5?!&0j1Q12Q4nfA!s0&ofC!#Qr+2f>!#Qr'>!$76,!$73+!sF0!%,C/!#SS$53!#SL%!%+z&fIQ47!$:r'!sm%9!$77%f<!%+'~!%+'1!#Rs4F!s+$!$6,J!#S#+j!#S&=3ssz!&6#$!&5F/!#S3'!&5c$!%{7&!#S>%7!#S>'!$65:PQ2U!#S<5!|l$!%,$2mQ10f1O2!%#nC!#3/Pz!#32:3!%Gc$!#3/F!sg94O6!#:\F2E!%>X%!%$6Q!~R'!}},!%4R,0!%#y$!};&0!{3&f3Q!&#L$!%$<8!yI&!$<2%;fWfVO2S5@!&$-'5@!~9$fWfUO4!x;4QQ2T!%+|l!#bPa3f!#bP3S5A!x8+5A!%15[!%0}-P!%0}&!~a&3?f3O2S5B!sI&3!sI%!%0uC!|u%!|E$P!vx6RQ2S!vx~!vxRm!vx6C!vx,C!vxhR!vx/!vn/R!vnHstore!vn$O!vn3!ve/!#3k3!#Is$Q!&#Y+\@!v27O5!uY;Q2Sf0!t?/!#J`$!s$1!&4x%UfTO3ei2G5F_ctx!v0$Gi2H4F_ns!s4$H!&Wr$n211100001012!s/$0!$OG$:i2I4F_sh!s4$I!sTEJ6F_slot!s6$J!sVEK5F_re!t[%K!sUEL3F_c!s3$L!sS'0!sS<M3F_!tW%M!t$EN4F_lo!s4$N!t%=!vw&9f8!vw$O3KF'!wM$OpB!st&!s+Di2P1k!t7$Pi2Q1!#BT$Qo").
Qed.
End KindsG.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aheap_pres_prim : forall (CI : list (Z * Z)) sp t c AB S UB PGE n nodes store res ctx lo grz ssz (LB : list ablock) m m',
  kfactsG sp t c AB S UB PGE n nodes store res ctx lo grz ssz ->
  Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI ->
  munch (Wn sp t c AB UB PGE n nodes store) m m' -> wmono asegs m m' ->
  (forall b, In b LB -> disjoint_from (Wn sp t c AB UB PGE n nodes store) (ab_addr b) (ab_size b)) ->
  (forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> forall a', FA <= a' < FA + sz ->
       disjoint_from (Wn sp t c AB UB PGE n nodes store) (shad a') 1) ->
  PGE <= shad ATOP ->
  aheap_pres CI LB sp m m'.
Proof.
  intros CI sp t c AB S UB PGE n nodes store res ctx lo grz ssz LB m m' KF CIOK MU WM HBK HFK PSP a Ha CL.
  split; [| intros Hw; apply WM; exact Hw].
  apply MU. rewrite wa_unsigned by exact Ha.
  pose proof KF as KF'. destruct KF' as (F_lo & F_t & F_c & F_res & F_slot & F_sh & F_ns & F_ctx).
  destruct CL as [ST | [CIa | [BLK | SH]]].
  - eapply disjoint_outside; [eapply (KG_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); lia | lia].
  - destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
    eapply disjoint_outside; [eapply (KG_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); unfold AIMG_HI in *; lia | lia].
  - destruct BLK as (b & Hb & R). eapply disjoint_outside; [exact (HBK b Hb) | lia].
  - destruct SH as (a' & Ha' & ->).
    pose proof (shad_div a') as SD. pose proof (shad_div ATOP) as SDs. unfold ASHOFF in *.
    destruct Ha' as [ST | [CIa | FK]].
    + eapply disjoint_outside; [eapply (KG_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: clear -ST SD SDs F_sh PSP; Z.div_mod_to_equations; lia.
    + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (KG_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: unfold AIMG_HI in *; clear -R SD Q1 Q3; Z.div_mod_to_equations; lia.
    + destruct FK as (cls & FA & sz & Hin & R). eapply disjoint_outside; [exact (HFK cls FA sz Hin a' R) | lia].
Qed.

Lemma b1'_range : forall b1, 0 <= b1 -> 0 <= Z.lor (Z.land (hdr_b1_mid b1) 243) 0 < 256.
Proof.
  intros b1 Hb. rewrite Z.lor_0_r. pose proof (hdr_b1_mid_range b1 Hb) as [R0 R1].
  assert (A0 : 0 <= Z.land (hdr_b1_mid b1) 243) by (apply Z.land_nonneg; right; lia).
  split; [exact A0|].
  destruct (Z.eq_dec (Z.land (hdr_b1_mid b1) 243) 0) as [->|NZ]; [lia|].
  change 256 with (2^8). apply lt_pow2_of_log2; [lia|].
  pose proof (Z.log2_land (hdr_b1_mid b1) 243 R0 ltac:(lia)) as L1.
  replace (Z.log2 243) with 7 in L1 by reflexivity. lia.
Qed.

Lemma b1'_at1 : forall b1, 0 <= b1 < 256 -> Z.land (Z.lor (Z.land (hdr_b1_mid b1) 243) 0) 3 = 1.
Proof.
  intros b1 Hb.
  assert (C : forallb (fun i => Z.land (Z.lor (Z.land (hdr_b1_mid (Z.of_nat i)) 243) 0) 3 =? 1) (seq 0 256) = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) C (Z.to_nat b1) ltac:(apply in_seq; lia)) as C1. cbn beta in C1.
  rewrite Z2Nat.id in C1 by lia. apply Z.eqb_eq. exact C1.
Qed.



(* [comment removed for export] *)

(* [comment removed for export] *)
Definition store_prim_stmt (DI : ADepotIface) (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop)
    (CI : list (Z * Z)) : Prop :=
  forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (n lo c cnt k b1 : Z) (maxc csz : word) (uj : list byte),
  let S := size_of_class c in let AB := aslot_addr L c k in let UB := AB + rz_size n in let PG := shad UB + shlen (n - n mod 8) in
  alayout_ok L -> arng L RNG st -> AREP (AH DI AQ ASEC AFK) L st X m -> ablocks L st X LB -> AFK L LB m ->
  1 <= n -> is_primary n = true -> class_id (needed_size n) = c -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k -> busy_of X c k = None -> 0 <= k < ndist st c ->
  maxc = Z_to_bv 64 (max_count st c) -> csz = Z_to_bv 64 S -> 0 <= b1 < 256 ->
  ATOP <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  (16 < rz_size n -> junk_at m (AB + 16) (rz_size n - 32)) ->
  junk_at m (UB + n) (S - rz_size n - n) ->
  fill_at m (shad AB + 1) (shlen (rz_size n) - 1) 0xfa ->
  fill_at m (PG + (if n mod 8 =? 0 then 0 else 1)) (shlen S - shlen (rz_size n) - shlen (n - n mod 8) - (if n mod 8 =? 0 then 0 else 1)) 0xfa ->
  junk_at m (al_t L + 2768) 16 -> junk_at m (al_t L + 2792) 8 ->
  forall ms',
    malloc_post_gen DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (al_t L) c cnt AB UB PG (if n mod 8 =? 0 then 0 else 1) lo b1 maxc csz uj m ms' ->
    amalloc_post CI (AHEAP_P (AH DI AQ ASEC AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m
      (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
         (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)), Some (a_next st)) RNG ms'.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.

Theorem store_prim : store_prim_stmt DI AQ ASEC AFK CI.
Proof.
  unfold store_prim_stmt. intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X n lo c cnt k b1 maxc csz uj. cbv zeta.
  intros ALO ARNG AR BL HFK N PRIM HC0 HCNT POS NK NB KR HMX HCSZ B1 CEIL LO LHJ TL SHpre SHsuf CSa CSc ms' PM.
  clear SHpre SHsuf. unfold AMALLOC_STACK in LO.
  (* [comment removed for export] *)
  pose proof (prim_facts n N PRIM) as (NS & RZR & RZE & RZM & RLR & RSR & RSM & NSR).
  pose proof (prim_class_facts n c N PRIM HC0) as (C16 & NSZ & SZM16 & SMALL & MCB).
  assert (HCK : 1 <= c < K_NUM_CLASSES) by (unfold K_NUM_CLASSES; clear -C16; lia).
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0 & T40 & CACHES & CSTATS & STATS0 & UNW).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC c HCK) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5). clear CL5.
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10). clear DL9 DL10.
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & [kT TBND] & [jT TIMG]). pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (_ & _ & [kC CBND]).   (* [comment removed for export] *)
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (_ & _ & [kN NBND]). pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (_ & _ & [kS SBND]). unfold AIMG_HI in DL3, DL6, CL3.
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (ao_res L ALO) as RES. unfold aobj in RES. pose proof (ao_space L ALO) as RSP. pose proof (ao_res_hi L ALO) as RHI.   (* [comment removed for export] *)
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res.
  pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_ctx_nodes L ALO) as D_c_n. pose proof (ad_ctx_store L ALO) as D_c_s.
  unfold adisj in D_t_res, D_n_res, D_s_res, D_c_res, D_c_n, D_c_s.
  assert (D_c_t : al_ctx L + 65536 <= al_t L \/ al_t L + 4096 <= al_ctx L) by (pose proof (ad_t_ctx L ALO) as X1; unfold adisj in X1; clear -X1; lia).
  box DL7. box DL8. box D_t_res. box D_n_res. box D_s_res. box D_c_res. box D_c_n. box D_c_s. box D_c_t.
  word_range sp SPR.
  assert (CIN : a_cinit st = true).
  { unfold max_count in CNTB. destruct (a_cinit st); [reflexivity| exfalso]. rewrite HCNT in CNTB. clear -CNTB POS. lia. }
  assert (MC16 : max_cached c <= 16) by (clear -MCB; lia).
  assert (CNT16 : 0 < cnt <= 16) by (unfold max_count in CNTB; rewrite CIN, HCNT in CNTB; clear -CNTB POS MC16; lia).
  (* [comment removed for export] *)
  pose proof (cls_facts c C16) as (SZB & SZM & _ & _).
  set (S := size_of_class c) in *.
  pose proof (slot_in_region L st c k ltac:(clear -SZB; subst S; lia) (proj1 A1) KR) as (G5 & G4 & KS0). fold S in G5, G4, KS0.
  set (AB := aslot_addr L c k) in *.
  assert (G1 : al_space_beg L <= AB) by (unfold aregion, K_REGION in G5; clear -G5 C16; lia).
  assert (G2 : AB + S <= al_space_beg L + K_SPACE_SIZE).
  { unfold aregion, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF in *. generalize G4 A1 A2 C16; clear; intros. change (2^37) with 137438953472. lia. }
  assert (G3 : AB mod 16 = 0) by (subst AB; apply slot_aligned; [exact SAL| exact HCK]).
  assert (EAB : AB = aslot_addr L c k) by reflexivity. clearbody AB.
  assert (ES : S = size_of_class c) by reflexivity.
  set (UB := AB + rz_size n) in *. assert (EUB : UB = AB + rz_size n) by reflexivity. clearbody UB.
  set (grz := shlen (rz_size n)) in *. set (g := shlen (n - n mod 8)) in *. set (room := if n mod 8 =? 0 then 0 else 1) in *.
  assert (GR12 : grz = rz_size n / 8 /\ g = (n - n mod 8) / 8) by (subst grz g; rewrite !shlen_div; split; reflexivity).
  destruct GR12 as [GR1 GR2].
  assert (GR3 : 2 <= grz) by (rewrite GR1; generalize RZR; clear; intros; Z.div_mod_to_equations; lia).
  assert (GR4 : 0 <= g) by (rewrite GR2; generalize N; clear; intros; Z.div_mod_to_equations; lia).
  assert (RMQ : room = (if n mod 8 =? 0 then 0 else 1)) by reflexivity. clearbody room.
  assert (GR5 : 0 <= room <= 1) by (rewrite RMQ; clear; destruct (n mod 8 =? 0); lia).
  assert (SS8 : shlen S = S / 8) by (rewrite shlen_div; reflexivity).
  assert (GR6 : grz + g + room <= shlen S).
  { rewrite GR1, GR2, SS8, RMQ. generalize NSZ NS RSR RSM SZM RZM RZR N. clear. intros.
    destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0]; Z.div_mod_to_equations; lia. }
  assert (GR7 : shad UB = shad AB + grz).
  { rewrite GR1, EUB. rewrite !shad_div. generalize G3 RZM RZR. clear. intros. Z.div_mod_to_equations; lia. }
  assert (GR89 : 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fef8000 /\ shad AB + shlen S = shad (AB + S)).   (* [comment removed for export] *)
  { rewrite SS8, !shad_div. unfold ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA in *. generalize G1 G2 G3 SP1 SP2 SZB SZM ES. clear. intros. Z.div_mod_to_equations. lia. }
  destruct GR89 as (GR8 & GR9 & GR10).
  set (PG := shad UB + g) in *.
  assert (PGE_ : PG = shad UB + shlen (n - n mod 8)) by reflexivity.
  assert (ROOM : granules n = g + room) by (subst g; rewrite RMQ; apply granules_eq; clear -N; lia).
  assert (GR11 : 1 <= g + room).
  { subst g. rewrite RMQ, shlen_div. generalize N; clear; intros. destruct (Z.eqb_spec (n mod 8) 0); Z.div_mod_to_equations; lia. }
  (* [comment removed for export] *)
  assert (BB : forall b, In b (x_busy X) ->
      al_res L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= al_res L + 137439023104
      /\ (xb_alloc L b + size_of_class (xb_class b) <= AB \/ UB + n <= xb_alloc L b)
      /\ xb_alloc L b mod 16 = 0 /\ 16 <= size_of_class (xb_class b)).
  { intros b Hb. destruct (BUSY b Hb) as [CLB _].
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    unfold xb_alloc. split; [| split; [| split; [| split; [apply slot_aligned; [exact SAL| exact CLB] | clear -QS; lia]]]].
    - unfold aregion, K_REGION in P5. clear -P5 CLB RSP. unfold K_NUM_CLASSES in CLB. lia.
    - unfold aregion, K_REGION, K_FREEARR_OFF in *. clear -P4 Q1 Q2 CLB RSP. unfold K_NUM_CLASSES in CLB. lia.
    - (* [comment removed for export] *)
      destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
      + rewrite EC in *. assert (NKb : xb_slot b <> k).
        { intros EK. enough (busy_of X c k <> None) by congruence. unfold busy_of.
          destruct (List.find _ _) eqn:FE; [discriminate|]. exfalso.
          apply (find_none _ _ FE) in Hb. rewrite EC, EK, !Z.eqb_refl in Hb. discriminate. }
        destruct (slots_disjoint L c (xb_slot b) k ltac:(clear -KB; lia) ltac:(clear -KR; lia) NKb ltac:(clear -SZB; lia)) as [D|D];
          rewrite <- EAB in D; fold S in D; [left; exact D| right].
        clear -D EUB RZR N NSZ NS RSR ES. subst S. lia.
      + assert (RC : forall c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2) by (intros; apply regions_sep; assumption).
        unfold K_REGION, K_FREEARR_OFF in *.
        destruct (proj1 (Z.lt_gt_cases (xb_class b) c) NC) as [LT|GT]; [left | right].
        * specialize (RC _ _ LT). clear -RC P4 Q1 Q2 G5. lia.
        * specialize (RC _ _ GT). clear -RC P5 G4 A1 A2 EUB N NSZ NS RSR RZR ES. subst S. lia. }
  (* [comment removed for export] *)
  destruct PM as (id & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & sj' & stj'
                  & -> & MU & WM & MI' & ST' & IDR & CR' & STS' & STATS' & LSJ' & UW' & HDR' & UF' & LH' & SHU' & SHP' & DEP').
  (* [comment removed for export] *)
  assert (MUn : munch (Wn (bv_unsigned sp) (al_t L) c AB UB (PG + room) n (al_nodes L) (al_store L)) m m').
  { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. subst PG. generalize GR3 GR4 GR5 GR7. clear. intros. lia. }
  clear MU.
  assert (KF : kfactsG (bv_unsigned sp) (al_t L) c AB S UB (PG + room) n (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo grz (shlen S)).
  { unfold kfactsG. subst PG. unfold AMALLOC_STACK, K_SPACE_SIZE in *. change (2^37) with 137438953472 in G2.
    generalize CEIL LO TL1 TL2 TL4 C16 RES RHI RSP G1 G2 EUB RZR N NSZ NS RSR ES GR8 GR7 GR3 GR4 GR5 GR6 GR9 GR11 DL1 DL2 DL3 DL4 DL5 DL6 CL1 CL2 CL3. clear. intros.
    unfold iclr, AIMG_LO, AIMG_HI in *.
    repeat split; first [lia | assumption | match goal with |- ?G => idtac "KF-LEFT" G end]. }   (* [comment removed for export] *)
  pose proof (KG_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KG_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KG_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KG_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KG_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_c_t) (unbx D_c_res) (unbx D_c_n) (unbx D_c_s)) as Kctx.
  pose proof (KG_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_t_res) (unbx DL7) (unbx DL8)) as Kt.
  pose proof (KG_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_t_res) (unbx D_n_res) (unbx D_s_res)) as Kres.
  pose proof (KG_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  (* [comment removed for export] *)
  change (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st)) (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)))
    with (st_fast st c n cnt).
  set (b1' := Z.lor (Z.land (hdr_b1_mid b1) 243) 0) in *.
  pose proof (b1'_range b1 ltac:(clear -B1; lia)) as B1R. fold b1' in B1R.
  set (X' := xfast X c k n (a_next st) b1' id).
  pose proof (st_fast_fields st c n cnt) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  (* [comment removed for export] *)
  assert (WF' : awf L (st_fast st c n cnt) X').
  { apply awf_fast; [exact WF | exact HCK | exact HCNT | exact POS | exact NK | exact NB | clear -N NS NSR RSR RZR; unfold AREQMAX; lia | | exact B1R | apply b1'_at1; clear -B1; lia | clear -IDR; lia].
    fold S. clear -NS NSZ. lia. }
  assert (RT' : arep_rt L m').
  { eapply arep_rt_frame; [exact MUn | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  assert (INST' : ainstance L (st_fast st c n cnt) m').
  { eapply ainstance_frame; [exact MUn | exact WM | exact INST | exact E3 | exact E4 | | |]; apply Kimg; clear; unfold AINSTANCE, AIMG_HI; lia. }
  assert (THR' : athread L (st_fast st c n cnt) X' m').
  { unfold athread. split; [| split; [| split; [| split; [| split]]]].
    - eapply cells_frame; [exact T0 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear -C16; lia.
    - eapply cells_frame; [exact T40 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear -C16; lia.
    - intros c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
      + destruct (CACHES c HCK) as [tail (CR & CH & LCH)]. unfold acache_cells. cbv zeta.
        pose proof (st_fast_counters st c n cnt c) as (_ & _ & _ & _ & EC5). rewrite Z.eqb_refl in EC5.
        rewrite EC5, st_fast_max_count, E5, CIN. unfold X'. rewrite xfast_cls, Z.eqb_refl. cbn [xc_cache].
        exists (Z_to_bv 64 (acompact c k) :: tail).
        assert (CACHE : xc_cache (x_cls X c) = removelast (xc_cache (x_cls X c)) ++ [k]).
        { apply cache_split_last. rewrite <- NK. f_equal. clear -LENC HCNT. lia. }
        split; [| split].
        * unfold acache_addr. rewrite HMX, HCSZ in CR'. fold S. exact CR'.
        * eapply u32arr_frame; [| exact MUn | exact WM |].
          -- rewrite CACHE, map_app in CH. cbn [map] in CH. rewrite <- app_assoc in CH. cbn [app] in CH. exact CH.
          -- rewrite length_app, length_map. cbn [length]. unfold acache_addr.
             assert (LRL : (length (removelast (xc_cache (x_cls X c))) + Datatypes.S (length tail) = 16)%nat).
             { rewrite length_removelast; [clear -LCH LENC HCNT POS; lia|]. intros E. rewrite E in LENC. cbn in LENC. clear -LENC HCNT POS. lia. }
             rewrite LRL. apply Kt; clear -C16; lia.
        * cbn [length]. rewrite length_removelast; [clear -LCH LENC HCNT POS; lia|]. intros E. rewrite E in LENC. cbn in LENC. clear -LENC HCNT POS. lia.
      + eapply acache_cells_frame; [exact MUn | exact WM | exact (CACHES c' Hc') | | exact E5 | |].
        * pose proof (st_fast_counters st c n cnt c') as (_ & _ & _ & _ & EC5). rewrite EC5. destruct (Z.eqb_spec c' c) as [EQ'|_]; [exfalso; clear -EQ' NE; lia| reflexivity].
        * unfold X'. rewrite xfast_cls. destruct (Z.eqb_spec c' c) as [EQ'|_]; [exfalso; clear -EQ' NE; lia| reflexivity].
        * unfold acache_addr. unfold K_NUM_CLASSES in Hc'. apply Kt; clear -C16 Hc' NE; lia.
    - apply (junk_merge m' (al_t L + 2768) 16 16); [| | clear; lia | clear; lia].
      + eapply junk_frame; [exact CSa | exact MUn | exact WM | intros _; apply Kt; clear -C16; lia].
      + apply (junk_merge m' (al_t L + 2768 + 16) 8 8); [| | clear; lia | clear; lia].
        * replace (al_t L + 2768 + 16) with (al_t L + 2784) by (clear; lia). pose proof (junk_of_cells m' _ _ STS') as J. cbn in J. exact J.
        * replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) by (clear; lia).
          eapply junk_frame; [exact CSc | exact MUn | exact WM | intros _; apply Kt; clear -C16; lia].
    - exists sj'. split; [exact STATS' | exact LSJ'].
    - exact UW'. }
  (* [comment removed for export] *)
  assert (RC : forall c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2) by (intros; apply regions_sep; assumption).
  assert (UBN : AB + 16 <= UB /\ UB + n <= AB + S) by (clear -EUB RZR N NSZ NS RSR; lia).
  assert (PGB : PG + room <= shad (AB + S)) by (subst PG; rewrite GR7, <- GR10; clear -GR6; lia).
  assert (CLS' : forall c'', 1 <= c'' < K_NUM_CLASSES ->
      aregion_cells L (st_fast st c n cnt) m' c'' /\ afreearray L (st_fast st c n cnt) X' m' c''
      /\ aslots L (st_fast st c n cnt) X' m' c'' /\ aslot_shadow L (st_fast st c n cnt) X' m' c'').
  { intros c'' Hc''. destruct (CLS c'' Hc'') as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c'' Hc'') as [QS QS16].
    pose proof (st_fast_counters st c n cnt c'') as (EC1 & EC2 & EC3 & EC4 & EC5).
    pose proof (aregion_mod L c'' SAL) as RM''.
    unfold K_NUM_CLASSES in Hc''.
    (* [comment removed for export] *)
    assert (SIDE : c'' <> c -> aregion L c'' + K_REGION <= AB \/ AB + S <= aregion L c'').
    { intros NE. destruct (proj1 (Z.lt_gt_cases c'' c) NE) as [LT|GT].
      - left. specialize (RC _ _ LT). clear -RC G5. lia.
      - right. specialize (RC _ _ GT). unfold K_REGION, K_FREEARR_OFF in *. clear -RC G4 A1 A2. lia. }
    assert (RI : al_res L <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3).
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MUn | exact WM | exact REG | exact EC3 | exact EC4 | exact EC2 | exact EC1 |].
      apply Kres; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE in *; change (2^37) with 137438953472 in *; clear -Hc'' RSP G2 EUB NSZ NS RSR RZR N; lia.
    - eapply afreearray_frame; [exact MUn | exact WM | exact FARR | exact EC3 | exact EC4 | | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + unfold X'. rewrite xfast_cls. destruct (Z.eqb_spec c'' c) as [->|_]; reflexivity.
      + apply Kres; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *.
        * clear -RI1. lia.
        * clear -RI2 RI3 Q6. lia.
        * clear -Q5 Q6; lia.
        * destruct (Z.eq_dec c'' c) as [->|NE].
          -- right; right. clear -G4 A1 A2 UBN. lia.
          -- destruct (SIDE NE) as [D|D]; [left; clear -D Q6; lia | right; right; clear -D UBN; lia].
      + apply Kshad.
        * rewrite shad_div. unfold ASHOFF, afreearr, K_FREEARR_OFF in *. clear -RI1 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -RI2 RI3 Q6 RES RHI. Z.div_mod_to_equations. lia.
        * apply shlen_nonneg. clear -Q5 Q6. lia.
        * destruct (Z.eq_dec c'' c) as [->|NE].
          -- right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold afreearr, K_FREEARR_OFF in *. clear -G4 A1 A2. lia.
          -- destruct (SIDE NE) as [D|D].
             ++ left. apply shad_sep; [| unfold afreearr, K_FREEARR_OFF; clear -RM''; Z.div_mod_to_equations; lia].
                unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -D Q6 UBN. lia.
             ++ right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold afreearr, K_FREEARR_OFF in *. clear -D. lia.
    - (* [comment removed for export] *)
      eapply (aslots_update L _ m m' MUn WM st _ X X' c'' (if c'' =? c then k else -1));
        [exact SLOTS | apply st_fast_ndist | exact EC2 | exact EC1 | | |].
      + intros k'' Hk'' NEk. pose proof (slot_in_region L st c'' k'' ltac:(clear -QS; lia) (proj1 Q1) Hk'') as (P5 & P4 & P0).
        split; [| split].
        * unfold X'. rewrite xfast_busy_of. destruct (Z.eqb_spec c c'') as [<-|NE]; [| reflexivity].
          rewrite Z.eqb_refl in NEk. destruct (Z.eqb_spec k k'') as [<-|NK']; [exfalso; exact (NEk eq_refl)| reflexivity].
        * apply Kres; [clear -P5 RI1; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF, K_REGION in *; lia | clear -QS; lia |].
          destruct (Z.eqb_spec c'' c) as [->|NE].
          -- destruct (slots_disjoint L c k'' k ltac:(clear -Hk''; lia) ltac:(clear -KR; lia) NEk ltac:(clear -QS; lia)) as [D|D]; rewrite <- EAB in D; fold S in D;
               [left; exact D | right; right; clear -D EUB RZR N NSZ NS RSR ES; subst S; lia].
          -- destruct (SIDE NE) as [D|D]; [left; clear -D P4 Q1 Q2; unfold K_FREEARR_OFF, K_REGION in *; lia | right; right; clear -D P5 UBN; lia].
        * intros b Hb. destruct (busy_of_Some_facts X c'' k'' b Hb) as (IB & CB' & KB'). split; [exact CB'|]. split; [exact KB'|].
          exact (awf_fits L st X b WF IB).
      + intros POS''. apply Kres; [clear -Q1 RI1; unfold aregion in *; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF, K_REGION in *; lia | clear -POS''; lia |].
        destruct (Z.eqb_spec c'' c) as [->|NE]; [right; right; clear -G4 UBN; lia|].
        destruct (SIDE NE) as [D|D]; [left; clear -D Q1 Q2; unfold K_FREEARR_OFF, K_REGION in *; lia | right; right; clear -D Q1 UBN; lia].
      + (* [comment removed for export] *)
        destruct (Z.eqb_spec c'' c) as [->|NE]; [| intros Hk0; exfalso; clear -Hk0; lia]. intros _.
        unfold X'. rewrite xfast_busy_of, !Z.eqb_refl. cbn [andb].
        unfold aslot_busy, bnew. cbn [xb_st xb_class xb_n xb_b1 xb_ctx xb_slot xb_alloc xb_user xb_hdr].
        unfold xb_user, xb_hdr, xb_alloc. cbn [xb_class xb_slot xb_n]. rewrite <- EAB. fold S. rewrite <- EUB.
        split; [| split].
        * intros R16. split.
          -- replace (UB - 16) with (UB + -16) by (clear; lia). unfold AMAGIC. exact (LH' R16).
          -- eapply junk_frame; [exact (LHJ R16) | exact MUn | exact WM |]. intros Hp.
             unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
             apply Kres; clear -Hp R16 RZR G1 RSP G2 EUB RI3 N NSZ NS RSR; lia.
        * exists 2. split; [reflexivity|]. replace (UB - 16) with (UB + -16) by (clear; lia). exact HDR'.
        * replace (S - rz_size n) with (n + (S - rz_size n - n)) by (clear; lia).
          apply (junk_merge m' UB n (S - rz_size n - n)); [| | clear -N; lia | clear -NSZ NS RSR N; lia].
          -- pose proof (junk_of_cells m' _ _ UF') as J. cbn [cells_size csize] in J. rewrite Nat.add_0_r, Z2Nat.id in J by (clear -N; lia). exact J.
          -- eapply junk_frame; [exact TL | exact MUn | exact WM |]. intros Hp.
             unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
             apply Kres; [| | clear -Hp; lia | right; right; clear; lia].
             ++ clear -G1 RSP EUB RZR N. lia.
             ++ clear -G2 RI3 EUB NSZ NS RSR N RZR. lia.
    - (* [comment removed for export] *)
      eapply (aslot_shadow_update L _ m m' MUn WM st _ X X' c'' (if c'' =? c then k else -1));
        [exact SHADOW | apply st_fast_ndist | exact EC2 | exact EC1 | | | | apply shlen_nonneg; clear -QS; lia].
      + intros k'' Hk'' NEk. pose proof (slot_in_region L st c'' k'' ltac:(clear -QS; lia) (proj1 Q1) Hk'') as (P5 & P4 & P0).
        pose proof (slot_aligned L c'' k'' SAL ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia)) as AL''.
        split.
        * unfold X'. rewrite xfast_busy_of. destruct (Z.eqb_spec c c'') as [<-|NE]; [| reflexivity].
          rewrite Z.eqb_refl in NEk. destruct (Z.eqb_spec k k'') as [<-|NK']; [exfalso; exact (NEk eq_refl)| reflexivity].
        * apply Kshad.
          -- rewrite shad_div. unfold ASHOFF. clear -P5 RI1 RES RHI. Z.div_mod_to_equations. lia.
          -- rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION in *. clear -P4 Q1 Q2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
          -- apply shlen_nonneg. clear -QS; lia.
          -- destruct (Z.eqb_spec c'' c) as [->|NE].
             ++ destruct (slots_disjoint L c k'' k ltac:(clear -Hk''; lia) ltac:(clear -KR; lia) NEk ltac:(clear -QS; lia)) as [D|D]; rewrite <- EAB in D; fold S in D.
                ** left. apply shad_sep; [clear -D UBN; lia| clear -AL''; Z.div_mod_to_equations; lia].
                ** right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. exact D.
             ++ destruct (SIDE NE) as [D|D].
                ** left. apply shad_sep; [| clear -AL''; Z.div_mod_to_equations; lia]. unfold K_FREEARR_OFF, K_REGION in *. clear -D P4 Q1 Q2 UBN. lia.
                ** right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. clear -D P5. lia.
      + intros POS''. apply Kshad.
        * rewrite shad_div. unfold ASHOFF, aregion in *. clear -Q1 RI1 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
        * clear -POS''; lia.
        * destruct (Z.eqb_spec c'' c) as [->|NE].
          -- right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. exact G4.
          -- destruct (SIDE NE) as [D|D].
             ++ left. apply shad_sep.
                ** unfold K_FREEARR_OFF, K_REGION in *. clear -D Q1 Q2 UBN. lia.
                ** pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM. clear -AM RM''. Z.div_mod_to_equations. lia.
             ++ right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. clear -D Q1. lia.
      + destruct (Z.eqb_spec c'' c) as [->|NE]; [| intros Hk0; exfalso; clear -Hk0; lia]. intros _.
        unfold X'. rewrite xfast_busy_of, !Z.eqb_refl. cbn [andb]. rewrite <- EAB. fold S.
        unfold slot_shadow_bytes, bnew. cbn [xb_n xb_st]. unfold block_shadow_bytes.
        change (shlen (rz_size n)) with grz. rewrite <- (shlen_floor n). change (shlen (n - n mod 8)) with g. rewrite ROOM.
        (* [comment removed for export] *)
        destruct SHADOW as [SHK _]. specialize (SHK k KR). rewrite NB in SHK. rewrite <- EAB in SHK. fold S in SHK. cbn [slot_shadow_bytes] in SHK.
        change (rw_cells asegs m (shad AB) [CB (Z.to_nat (shlen S)) (repeat (Z_to_bv 8 250) (Z.to_nat (shlen S)))]) with (fill_at m (shad AB) (shlen S) 250) in SHK.
        destruct (fill_split m (shad AB) grz (shlen S - grz) 250 ltac:(replace (grz + (shlen S - grz)) with (shlen S) by (clear; lia); exact SHK)
                    ltac:(clear -GR3; lia) ltac:(clear -GR6 GR4 GR5; lia)) as [F1 R1].
        destruct (fill_split m (shad AB + grz) (g + room) (shlen S - grz - (g + room)) 250
                    ltac:(replace (g + room + (shlen S - grz - (g + room))) with (shlen S - grz) by (clear; lia); exact R1)
                    ltac:(clear -GR4 GR5; lia) ltac:(clear -GR6 GR4 GR5; lia)) as [_ F2].
        eapply fill_frame in F1; [| exact MUn | exact WM | intros _; apply Kshad; [clear -GR8; lia | clear -GR9 GR6 GR4 GR5 GR3; lia | clear -GR3; lia | left; clear -GR7; lia]].
        replace (shad AB + grz + (g + room)) with (PG + room) in F2 by (subst PG; clear -GR7; lia).
        eapply fill_frame in F2; [| exact MUn | exact WM | intros Hp; apply Kshad; [subst PG; clear -GR8 GR7 GR3 GR4 GR5; lia | clear -GR9 GR6 GR7 GR3 GR4 GR5 Hp; subst PG; lia | clear -Hp; lia | right; clear; lia]].
        unfold fill_at in F1, F2. change (shlen (n - n mod 8)) with g in SHU'.
        replace (shad UB) with (shad AB + Z.of_nat (Z.to_nat grz)) in SHU' by (clear -GR7 GR3; lia).
        destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
        * assert (R0 : room = 0) by (rewrite RMQ; reflexivity). clearbody PG. subst room. rewrite app_nil_r.
          replace (PG + 0) with (shad AB + Z.of_nat (Z.to_nat grz) + Z.of_nat (Z.to_nat g)) in F2 by (clear -GR7 GR3 GR4 PGE_; subst g; lia).
          pose proof (cb_app m' _ _ _ _ _ F1 (cb_app m' _ _ _ _ _ SHU' F2)) as FIN.
          replace (Z.to_nat grz + (Z.to_nat g + Z.to_nat (shlen S - grz - (g + 0))))%nat with (Z.to_nat (shlen S)) in FIN by (clear -GR3 GR4 GR6; lia).
          exact FIN.
        * assert (RM1 : room = 1) by (rewrite RMQ; reflexivity). clearbody PG. subst room. specialize (SHP' M0). apply cb_of_C1 in SHP'.
          replace PG with (shad AB + Z.of_nat (Z.to_nat grz) + Z.of_nat (Z.to_nat g)) in SHP' by (clear -GR7 GR3 GR4 PGE_; subst g; lia).
          replace (PG + 1) with (shad AB + Z.of_nat (Z.to_nat grz) + Z.of_nat (Z.to_nat g) + Z.of_nat 1) in F2 by (clear -GR7 GR3 GR4 PGE_; subst g; lia).
          pose proof (cb_app m' _ _ _ _ _ F1 (cb_app m' _ _ _ _ _ SHU' (cb_app m' _ _ _ _ _ SHP' F2))) as FIN.
          replace (Z.to_nat grz + (Z.to_nat g + (1 + Z.to_nat (shlen S - grz - (g + 1)))))%nat with (Z.to_nat (shlen S)) in FIN by (clear -GR3 GR4 GR6; lia).
          rewrite <- app_assoc. cbn [app] in FIN. exact FIN. }
  (* [comment removed for export] *)
  assert (HQ' : AQ L (st_fast st c n cnt) X' m').
  { eapply (hq_frame _ HL L st (st_fast st c n cnt) X X' m m'); [exact HQ | exact MUn | exact WM | |].
    - unfold quar_untouched. unfold AINSTANCE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      do 10 (apply Forall_cons; [cbn [fst snd];
        split; [clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N UBN GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 D_t_res DL7 DL8 TBND TIMG NBND DL3 SBND DL6 RHI; unbox D_t_res; unbox DL7; unbox DL8; lia|];
        split; [clear -CEIL LO TL1 C16 N G1 RSP RES EUB RZR GR8 GR7 GR3 DL1 DL4 TBND TIMG NBND DL3 SBND DL6 RHI; lia|];
        split; [clear -CEIL LO TL1 C16 N G1 RSP RES EUB RZR GR8 GR7 GR3 DL1 DL4 TBND TIMG NBND DL3 SBND DL6 RHI; lia|];
        split; [clear -CEIL LO TL1 C16 N G1 RSP RES EUB RZR GR8 GR7 GR3 DL1 DL4 TBND TIMG NBND DL3 SBND DL6 RHI; lia|];
        intros b Hb; destruct (BB b Hb) as (Bb1 & Bb2 & Bb3 & Bb4 & Bb5); destruct (xb_st b); [exact I| |];
        clear -Bb1 Bb2 Bb3 CEIL LO RES C16 EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 G2 DL1 DL2 DL4 DL5 D_t_res D_n_res D_s_res UBN NBND DL3 SBND DL6 RHI;
        unbox D_t_res; unbox D_n_res; unbox D_s_res; lia |]).
      apply Forall_nil.
    - unfold quar_same. rewrite E1, E8, E9, E10, E11. repeat (split; [reflexivity|]). split.
      + intros b Hb. destruct (xb_st b); [exact I| right; exact Hb | right; exact Hb].
      + intros b [<-|Hb]; [exact I|]. destruct (xb_st b); [exact I| exact Hb | exact Hb]. }
  assert (HS' : ASEC L (st_fast st c n cnt) X' m').
  { eapply (hs_frame _ HL L st (st_fast st c n cnt) X X' m m'); [exact HS | exact MUn | exact WM | |].
    - unfold sec_untouched, aknown. unfold AINSTANCE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      assert (SHB1 : shad (al_space_beg L) + 536870912 <= shad AB).
      { rewrite !shad_div. unfold aregion, K_REGION in G5. change (2^32) with 4294967296 in G5. clear -G5 C16. Z.div_mod_to_equations. lia. }
      assert (SHB2 : shad (AB + S) <= shad (al_space_beg L) + 17179869184).
      { rewrite !shad_div. clear -G2. Z.div_mod_to_equations. lia. }
      (* [comment removed for export] *)
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 4 right; left; clear -Ha CEIL LO; lia |].
      do 3 (apply Forall_cons; [cbn [fst snd]; intros a Ha; do 5 right; left; clear -Ha TL1 TL2 C16 TBND TIMG; lia |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; intros a Ha; do 7 right; left; clear -Ha G1 G2 UBN N RSP; lia |]).
      apply Forall_cons; [cbn [fst snd]; intros a Ha; right; left; clear -Ha GR7 GR3 PGB SHB1 SHB2; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; left; left; unfold AIMG_HI; clear -Ha; lia |].   (* [comment removed for export] *)
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 8 right; left; clear -Ha; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 9 right; left; clear -Ha; lia |].
      apply Forall_nil.
    - unfold sec_same. rewrite E2, E3, E4, E6. repeat (split; [reflexivity|]).
      assert (NONE : (a_live st) !! (a_next st) = None).
      { destruct ((a_live st) !! (a_next st)) as [ch|] eqn:E; [| reflexivity]. exfalso. pose proof (FRESH _ _ E) as FF. clear -FF. lia. }
      split.
      + intros p mb ms n'. destruct (N.eq_dec p (a_next st)) as [->|NE].
        * rewrite lookup_insert_eq. split; [intros HH; discriminate| intros HH]. exfalso. rewrite NONE in HH. discriminate.
        * rewrite lookup_insert_ne by congruence. tauto.
      + eapply (sec_chunks_of_insert_prim st _ (a_next st) c n); [exact NONE| exact E6| exact E8| exact E10]. }
  assert (AR' : AREP (AH DI AQ ASEC AFK) L (st_fast st c n cnt) X' m').
  { split; [exact WF'|]. split; [exact RT'|]. split; [exact INST'|]. split; [exact THR'|]. split; [exact CLS'|].
    split; [exact HQ'|]. split; [exact HS'|]. split; [exact DEP'|].
    split; [eapply arelro_frame; [exact MUn | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI; lia]|].
    split; [eapply arep_rt2_frame; [exact MUn | exact WM | exact RT2 | | |]; apply Kimg; clear; unfold AIMG_HI; lia|].
    split; [| eapply arep_rt3_frame; [exact MUn | exact WM | exact RT3 |]; unfold rt3_hulls;
              repeat (apply Forall_cons; [cbn [fst snd]; apply Kimg; clear; unfold AIMG_HI; lia |]); apply Forall_nil].
    intros c'' Hc''. pose proof (st_fast_counters st c n cnt c'') as (EC1 & EC2 & EC3 & EC4 & EC5).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). pose proof (aregion_mod L c'' SAL) as RM''. unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
    assert (SIDE : c'' <> c -> aregion L c'' + K_REGION <= AB \/ AB + S <= aregion L c'').
    { intros NE. destruct (proj1 (Z.lt_gt_cases c'' c) NE) as [LT|GT].
      - left. specialize (RC _ _ LT). clear -RC G5. lia.
      - right. specialize (RC _ _ GT). unfold K_REGION, K_FREEARR_OFF in *. clear -RC G4 A1 A2. lia. }
    eapply (ashadow_avail_frame L _ m m' MUn WM st); [exact (AVL c'' ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia)) | exact EC1 | exact EC4 | |].
    - intros POS''. apply Kshad.
      + rewrite shad_div. unfold ASHOFF, aregion in *. clear -Q1 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + destruct (Z.eqb_spec c'' c) as [->|NE].
        * right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold K_FREEARR_OFF in *. clear -G4 A1. lia.
        * destruct (SIDE NE) as [D|D].
          -- left. apply shad_sep; [| clear -RM'' Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia]. unfold K_FREEARR_OFF, K_REGION in *. clear -D Q1 Q2 UBN. lia.
          -- right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. clear -D Q1. lia.
    - intros POS''. apply Kshad.
      + rewrite shad_div. unfold ASHOFF, afreearr, K_FREEARR_OFF, aregion in *. clear -Q5 Q6 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + destruct (Z.eqb_spec c'' c) as [->|NE].
        * right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold afreearr, K_FREEARR_OFF in *. clear -G4 A1 A2 Q5 Q6. lia.
        * destruct (SIDE NE) as [D|D].
          -- left. apply shad_sep; [| unfold afreearr, K_FREEARR_OFF; clear -RM'' Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia].
             unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -D Q5 Q6 UBN. lia.
          -- right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold afreearr, K_FREEARR_OFF in *. clear -D Q1 Q5 Q6. lia. }
  (* [comment removed for export] *)
  pose proof (ablocks_fast L st X LB c k n cnt b1' id WF BL) as BL'. rewrite <- EAB, <- EUB in BL'. fold X' in BL'.
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  pose proof (ao_fake L ALO) as FKO. pose proof (aobj_int _ _ FKO ltac:(clear; lia)) as (FKi & _ & [kF FKs]). unfold aobj in FKO.   (* [comment removed for export] *)
  pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_store_fake L ALO) as D_s_f.
  unfold adisj in D_t_f, D_f_res, D_n_f, D_s_f. box D_t_f. box D_f_res. box D_n_f. box D_s_f.
  assert (HBK : forall b, In b LB -> disjoint_from (Wn (bv_unsigned sp) (al_t L) c AB UB (PG + room) n (al_nodes L) (al_store L)) (ab_addr b) (ab_size b)).
  { intros [[p|cls] A n'] Hin; cbn [ab_addr ab_size].
    - destruct (proj1 BL p A n' Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EUA & Gs)].
      + destruct (BB b Hb) as (Bb1 & Bb2 & Bb3 & Bb4 & Bb5).
        pose proof (awf_fits L st X b WF Hb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT. unfold xb_user in Ub. subst A n'.
        apply Kres; clear -Bb1 Bb2 Bb3 FIT; lia.
      + (* [comment removed for export] *)
        cbn [sec_wf1] in Gs. destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
        pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SF. subst A. unfold SEC_UOFF, K_HIGH_MEM in *.
        destruct (ablk_int _ _ Gs2) as [kB GB].   (* [comment removed for export] *)
        apply Kobj; clear -GB Gs3 Gs4 Gs5 SF Ct Cr Cn Cs; lia.
    - destruct (FKD cls A n' Hin) as (K1 & K2 & K3). atop_facts.
      apply Kobj; [clear -K1 K3 FKO FKi FKs; lia | clear -K3 FKO FKi FKs; lia | exact K2 | clear -K1 K3 D_t_f; unbox D_t_f; lia
                  | clear -K1 K3 D_f_res; unbox D_f_res; lia | clear -K1 K3 D_n_f; unbox D_n_f; lia | clear -K1 K3 D_s_f; unbox D_s_f; lia]. }
  assert (HFS : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> forall a', FA <= a' < FA + sz ->
      disjoint_from (Wn (bv_unsigned sp) (al_t L) c AB UB (PG + room) n (al_nodes L) (al_store L)) (shad a') 1).
  { intros cls FA sz Hin a' Ha'. destruct (FKD cls FA sz Hin) as (K1 & K2 & K3). atop_facts.
    apply Kshad; [rewrite shad_div; unfold ASHOFF; clear -K1 FKO Ha' FKi FKs; Z.div_mod_to_equations; lia
                 | rewrite shad_div; unfold ASHOFF; clear -K3 FKO Ha' FKi FKs; Z.div_mod_to_equations; lia | clear; lia |].
    pose proof D_f_res as DF. unbox DF. destruct DF as [D|D].
    - left. rewrite GR7, (shad_div a'), (shad_div AB). clear -D Ha' K3 RSP G1 GR3. Z.div_mod_to_equations. lia.
    - right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      clear -D Ha' K1 RSP G2. lia. }
  assert (HFK' : AFK L (HB (a_next st) UB n :: LB) m').
  { eapply (hf_blocks _ HL L LB); [eapply (hf_frame _ HL L LB m m'); [exact HFK | exact MUn | exact WM |] |].
    - pose proof (ao_dtls L ALO) as DTO. unfold aobj in DTO. pose proof (aobj4_int _ (ao_dtls L ALO)) as (_ & _ & [kD DTs] & [jD DTi]).   (* [comment removed for export] *)
      pose proof (ad_t_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose proof (ad_nodes_dtls L ALO) as D3. pose proof (ad_store_dtls L ALO) as D4.
      unfold adisj in D1, D2, D3, D4.
      unfold fake_untouched. unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      assert (SHF : (shad (al_fake L) + shlen 11571200 <= shad UB \/ PG + room <= shad (al_fake L))
                    /\ 2148301824 <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296).   (* [comment removed for export] *)
      { split; [| rewrite shad_div, shlen_div; unfold ASHOFF; clear -FKO FKi FKs; Z.div_mod_to_equations; lia].
        pose proof D_f_res as DF. unbox DF. destruct DF as [D|D].
        - left. rewrite GR7, shlen_div, (shad_div (al_fake L)), (shad_div AB). clear -D RSP G1 GR3. Z.div_mod_to_equations. lia.
        - right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. clear -D RSP G2. lia. }
      destruct SHF as (SHF1 & SHF2 & SHF3).
      do 10 (apply Forall_cons; [cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ] |]).
      apply Forall_nil.
    - intros cls FA sz. cbn. split; [intros [E|Hin]; [discriminate| exact Hin] | intros Hin; right; exact Hin]. }
  (* [comment removed for export] *)
  assert (PSP : PG + room <= shad ATOP).
  { eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold AMALLOC_STACK, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *. clear -G2 SP2. lia. }
  split; [apply fp_le_refl|].
  do 15 eexists. exists m'. split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split.
  { eapply (aheap_pres_prim CI); [exact KF | exact CI_OK | exact MUn | exact WM | exact HBK | exact HFS | exact PSP]. }
  cbn [fst snd]. exists UB, (repeat (Z_to_bv 8 190) (Z.to_nat (Z.min n 4096)) ++ skipn (Z.to_nat (Z.min n 4096)) uj).
  split; [reflexivity|]. split.
  { unfold ablock_range. unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    split; [unfold ablk; right; clear -G1 SP1 EUB RZR UBN G2 SP2 N; lia|]. split; [clear -N; lia|]. split; [clear -UBN G2 SP2; lia|].   (* [comment removed for export] *)
    rewrite EUB. clear -G3 RZM RZR. Z.div_mod_to_equations; lia. }
  split.
  { split; [exact ALO|]. split; [eapply arng_fast; [exact WF| exact ARNG]|]. split; [| exact HFK']. exists X'. split; [exact AR' | exact BL']. }
  split; [exact UF'|].
  destruct ARNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RCLS & _). destruct (RCLS c HCK) as (RREG & RSREG & _ & _).
  split; [| split].
  - eapply rng_sub'; [exact RREG|]. clear -G5 G4 A1 UBN. lia.
  - eapply rng_sub'; [exact RSREG|]. pose proof (aregion_mod L c SAL) as RM.
    split; [apply shad_mono; clear -G5 UBN; lia|].
    rewrite <- (shad_add_shlen (aregion L c) (c_mapped_user (get_cls st c))) by (clear -RM; Z.div_mod_to_equations; lia).
    rewrite (shad_div UB), shlen_div, (shad_div (aregion L c + c_mapped_user (get_cls st c))).
    pose proof (size_of_class_facts c HCK) as [_ S16]. fold S in S16.
    clear -UBN G4 A1 G3 S16. Z.div_mod_to_equations. lia.
  - intros NP. exfalso. rewrite PRIM in NP. discriminate.
Qed.

End S.

End CANSEC1.
