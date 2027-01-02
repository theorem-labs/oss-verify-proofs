(* reloc-zl14c *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase ABytes ASecFacts AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepKit ARepFrame AKit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_aalloc2 F_aalloc F_amalloc_icpt F_amalloc_arep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepStore () := KReplay.lz_vm "##IvI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!t6@1!u6,4Init5Logic2or!u2>3add!tHG!t&93and00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW5ABase7AIMG_HIC<!t8}9ARepStore7CANSEC15Kinds6kfactsC9!tIr3Lib8RunConst4ATOP!wk=sub!z<=ge!tjt4Spec9AsanEmbed4shad!ys9eq00!v9x5Frame=disjoint_fromK!tQ19Datatypes4list02I!sF<prod00K!sFA1!wG=mul!tKB1K!|/<!|J94True!v[v6Common7RunDraw:atop_rangeI4!uU&9micromega:ZM!s1';!uj%!tQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!w2<3nat!sEC1!u2N1I!xDA!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<6option!yF8!tW24!t7F6!smE3!x}<8B!sm&!sH6!|R-CZ!sT$Checker_soundK!#8n:!|r>bool!#7=>!sF$1!tZA=!tZ0!sR6!|d&4find!y%D!#40%5!sOK7!w4E5!zFI4!tAK4!tA>3Pol!#:%-!#DT53!t]I!{:G1!#D$~!#D$$4sclr!t5~!t5'iclr".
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
Section Kinds.
Variables (sp t c AB S UB PGE n nodes store res ctx lo grz ssz : Z).
(* [comment removed for export] *)
Definition kfacts : Prop :=
     (ATOP <= lo /\ lo <= sp - 4096)
  /\ (sclr t 4096 /\ iclr t 4096 /\ 4096 <= t /\ t + 4096 <= ATOP)      (* [comment removed for export] *)
  /\ (1 <= c <= 16)
  /\ (17594333495296 <= res /\ res + 137439023104 <= ATOP)
  /\ (res + 4096 <= AB /\ AB + S <= res + 137439023104 /\ UB - 16 >= AB /\ 1 <= n /\ UB + n <= AB + S)
  /\ (2201439137792 <= shad AB /\ shad UB = shad AB + grz /\ 2 <= grz /\ shad UB + 1 <= PGE /\ PGE <= shad AB + ssz
      /\ shad AB + ssz <= 17594333495296)
  /\ (sclr nodes 1048576 /\ 6807552 <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ 6807552 <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ 6807552 <= ctx /\ ctx + 65536 <= ATOP).
Hypothesis KF : kfacts.

Ltac kind := pose proof KF as KF'; unfold kfacts, AIMG_HI in *; unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF';
  destruct KF' as (F_lo & F_t & F_c & F_res & F_slot & F_sh & F_ns & F_ctx);
  cbn [disjoint_from]; repeat (split; [lia|]); first [lia | exact I].

Lemma K_img : forall A k, 0x10000 <= A -> 0 <= k -> (A + k <= ADEPOT_LO \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI)) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#$iTp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Og001mS14O1O1S15!s,%6O1!s$'S17!s/'8O1S19!s4':O1S1;f1O2Q!tQ$2RS1<f1O2g0030S1=!s=%3JS1>f3f2O2S1?Q12!tH/3gS1@!s7'@Q!s20!s//!s+2!t{&A!s,%B!t{,!s$;S1C!tf$4LS1DQ11!tU/!t>1!t;2!s5/!s%23!tV+EO1S1F!tRC!s$'S1Gf3!vS$Q1?g004gO2O2O2p,2KFg006QQ1D!s%$1g008LS1Hp,2rcO1p,2lo!s`$!s0$g009oS1Ip,2sp!uH$!wg$JO2S1KO!w6$L!sq'=!t=$>p,1tQ!sH%M!uz4!s%;!uh/@!s%L4!ud'N!u};O!s1,P!sJ9!sC%Q!vK&!t}J!u-5!s%J9!tS=!s$IS1Rp,1t!wA%S!x4+Q1J!s=%S1T!wP'MQ1;!uMT!u%53Q1AO1S1U!tkE!s$%S1V!tq'O2!tm$T!t^'!y|'!u5%W!s,%X!u<-2!xC$p,1c!zB&1c!s;$6O1S1Y!sV%Z!sV-Rp,3res!u]&>!s4%!z4O!s283Q1:!uD,[O1!s$F2S1\!uW/S1]O2S1^!t{-!tm+J!}@$AB!v=&!sA%2ABp,1SO2S1_Q1\O2S1`Q1Dg00:LS1aQ!};$UBQ1YO2S1b!sg2!vW+n!v&,2UB!s7%S1cQ1_!v\%d!s,%eO2S1f!w@1!vQJ!y,+@!s%F!s_/7!veF!s$BS1gg00:hS1h!uw%1!uy$g00<MS1iQ10Q!s@$UBO1Q1>Q!sM+p,3grzO2O3!ug1!#6]%j!sF'!wW+!sn/!v{%O2p,3PGE!sK'!s4%!t43sszO2S1k!wM&kQ1R!{p%S1l!s/'m!w>'!#61'5nod!zw&[!yT%nQ!#4C'R!sF'!sd%o!tr'V!s>,S1p!s<'n!zD1q!t72store!x]1!{G,2S1r!tF1!sU$!tF%s!tF/!s>&!s6$r!t@1!~X&S1u!s,%v!tP13ctxQ1;O2S1w!t:03ctx!#39'!t5%!s9%!s4$w!#3D0O2S1xO2S1yO2S1!w9${O2S1|O2S1}O2S1~g00<gS20g00>PS21g00?0!y8$0O2S22g00?PS23!s9%Q1Kp,2spO4Q21Q22Q!s?,>!#:t'!vT/!#>Q'S24O2g00@0S25!#4`'!|C/EO1S2!#@~'S27!u6$28Q1>Q28!sU$5O1S29O2S2:!tP7!tM5!}E1!t+'S2;O1S2<!|@-2=O2S2!u:9@Q!sQ1?O2S2@!tOL@Q2;!se,O1S2AO2S2B!sV/@!u#73Q!#9E6S2CO2S2D!tN6bQ1c!s=4!}'$!#6:&!#5n$2E!sc6!~#'!}u&!sG5CQ1G!t+6!}K'n!sB7!|V&rO4g00@MS2FQ22O1O3!s$5S2Gf6f5O3f0Q1LQ1~!{H$XQ1}Q20Q2Gf:f9!sC%!s:$1DQ1ZQ1|!sC&>f=!sC%!s:$1DQ1^Q1{!sC&BfA!sC%!s:$1DQ1fQ1z!sC&FfE!sC%!s:$1DQ1mQ1y!sC&JfI!sC%!s:$1DQ1vQ1x!sC&NfM!sC%vQ1xg00@mS2H!}z+fQfPO2S2IQ1K!#==%2spfQ!}s+!sN$2IQ28!}s%2:!sC%S2J!sF1>!sF&@!sF'K!sF1B!sF&D!sF'L!sF01b!~{&c!sF'M!sF/!#;i'1Q2E!sH'N!sh1!y2'!u>&3PG!sP+O!sP1C!t:&G!sF'P!t:1!#71&!sK$n!sK'Q!sK2!#66/!sK'Rg00AHS2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2!{F$ZO2S2[O2g00AdS2\!#5i%!#62&!#F>R!s%;!#=\1!#Gb=!s$CS2]!#7`-!tt$!s5'!t~|!s%/O!trE!s$D2S2^O2S2_p-0!s%%!#3A&!s%'21g00COS2`g00D;S2ag00DgS2b!#SK$EPS2c!s1%F9S2dQ!s%'g00FXS2eO!vJ$fO1S2gO1S2hO2S2iQ!sf$Q!sa$Q2gO2S2j!s:1fO2S2k!s:1dQ!sv$2S2l!s9'eO2S2m!#4<$nO3S2oO3g00G7S2pO2S2qQ21Q2`Q2qQ2FQ2`!#4x$S2rg00GcS2s!s:$g00HCS2t!sy$t!uE%HaS2uQ10f4O2S2vf2g00I?S2wQ10O1O4S2xf1!sT%Q!sO%5O2S2yf3Q!sJ+O4g00I]S2z!s7$g00J;S2{g00J_S2|!s;'KJS2}g00KiS2~Q2~g00LIS30g00LiS31Q!sQ&Q2}Q!sG$Q!sB$MMS32!sB:N1S33!u?%N\S34!tt$]!|n$O?S35g00OfS36!xU$5O2S37!t{$PIS38O7g00PiS39!t+7f7O6S3:!sK$QMS3;Q2~O1Q2{!sS7Q!u49Q!u/9Q!u&$Q37Q35Q!tk&EO2S3<O4Q38O7!s^B<Q!uP$QoS3=!s7$!si%!#SY%2S3>Q!v%%1JO2S3?O3S3@!t%&O7Q!uAAg00RRS3A!uFTg00S6S3B!t`-4O2S3C!s4'!#H~%2O3S3D!uq$!ts%CO2!tk&S3E!vh<!wk98O6S3F!vNB!t;/VO2S3G!t>+HO7O7S3I!v3+!uoV!t/'!w%'!tz;9O6S3JO7O8O8O8g00SY!sN+30O2S3Kg00T;f0!}<$Tmg00UGS3Lg00UgS3MO2Q1iQ!s6$VGf0f2O2Q3MO3dg00W!#@j$<f1O3O4S3Ni204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8i294__p!sl%9i2:4__p!sl%:!#71;!#;Q$2]f3O2f5!#Jn&f4!s2%1f5Q1If3!{A$!#@@$!#@e&2f3O2S3O!yg$S3PQ1Df8Q11Q3O!xe&!#=F$3R!sZ,3f!za$SQ1If5!sz&f:O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0!#B8'S!#?a'SO2S3TQ2^p,2loQ!#`E-spfRfSf1fKfOO;i2;7__arith!we$;i2<2H2!s2$<Q2HQ2JQ2[Q!#?#+!#:z:!#8e%aQ!#:h&WRS3U!s1%X;!sH$7O2S3V!#9s,dQ2hO1S3WO1S3X!}f%Y!#:A/3WO2S3Z!s:'iQ!#::%3[O3Q2pO2!tF2Q!tA$Q3VQ3ZO3!s]-!s/%k!sf+\!sf;Y!s[4jQ2lO3S3]O3S3^!tFC!uT+3X!#41$!sG'ZQ!sh%_!sh+!#<-+O3O3Q!#<&%!#;I&xf1!#;N%!z+$`O4Q!#;=%!#8io!#4[$!#W`&Q35Q37!#8kH7!#5C,YO2S3a!#8HJ!#6yQ6O6S3b!s[<!s=::!#6`X!#9L$>Q3?O3!uW-;O2S3c!v7IG!s^$>!#8I'dO7S3eO7Q3F!v;H!u,:E!xO_G!xJ&C!td+fQ!#:2&g!t`D!t/@c!t#2h!#;%fB!wS1!#BN$4O2O3g00Xd!z?'!s>%7O2!~4%i!wgI!s}%i!se'9!}]$!u;/!#<%&O8Q3KQ3N!#:y$!#:m$!#:d$!#:\$!#:T$!#:L$!#:D$!#:-$!#9~$!#9v?!#ee-!#q:%f3!|W$O2Q1Df5!sI$Df6!#9:,!#BE%j!#kw+Vf3!#:<$f7!#:B&3P!t''G!#=N$!#Sv%1Q1;!t7%!sv'!#;0%>Q1>f6!v|$Q25f7!vn%2S3!#bz&>Q3k!vD$f4O2!#:Q9!#:WB!#:Q3WQ1TQ1Sp,1cp,1tfRfSfCfGfOfQO;!#:%$!#9{,KQ2Z!#9{B!#78'3_!#7I13^!s73\!s73[!#7:7S3l!#7=2uQ10f!v=$mf1Q3`O4S3n!#7@Z!#5F85O6S3o!#5FRbQ!#3j$:!~3%p!~3D!~UE!~$n!}z+=!}b$!}]N!s`+?!}]<!}[R!}UDDf!#ll$Df4!#C|,!}4$!}1/!xt$q!}4$5!|@%r!sU,1!sE%s!#DS%t!}K,1O2S3uQ11Q3s!#D^%v!se%w!}\&!s3$x!sr&3SQ1>f5!vX%!}G&f5!v,$!~[%!}@L!}:>!}6%!}4%9S3y!}74LQ2Y!}7C!|;-!{yF!z_~!z_`A!z_\C!z_~!z_03rQ3wQ!y85A!y81C!y8aQ!xu6MQ2X!xu9!#Mz82r!#6>2!s+%!#Zo$f2!s6'vf5!#[+-!#[O+!sO&3!s6'y!sO/S3zO4!#G>y!#V\,26O2S3{!#DA+!#Vd$FO2S3|!y@+!#E]<!tMW!#Ye$>Q3aO3S3}g00YGQ!t<-F!ys$!#H7[!#D`ERO2S3~!uf${!tE+J!#F=v!#;L8:O6!#Ex&40!~Fg}!#Y+A;O6S41!}iZ!#D#$7!}u5i2=4__p!sR%=i2>4__p!sZ%>!|KB!#9$$3jf4!#DA-aQ1If2Q1Y!#Bn$f6O!$/g+1Q1Rf4O2S42f8!#D=,f:!#D5'!#38'If5!#EE%f<!#W-f!s+$=!s+$>f0!tZ$cfSO2Q3TQ1]Q1dQ1`!$-<%3resp,2UBfRfSf;f?fOO=!#3r3NQ2W!#3r;!vG0!#T:+oQ2pO2S43!s:&43!#CY-!#4:13mf!#4E1vf4!#3d+!#hG0!#3k~!u=$@Q15O1O2S44!#3p+!#PS&Q3b!~Kz!~@$44!t6+:!t6F!#cKg!#R~'45Q!#c3$S46!#N1i!|z$!|i=!|f'2!|Q%Q1DQ4!|W$Q!#`A'3Sf5!#`0W!{z6!{t%2E!{t/e!{l+A!{l/!#Lh4OQ2V!#_eE1!#_h2!#]W'g00Yn!s-%ZW!s-%[8!#[5&2jO3Q2n!|'%!|H$7!|H'7!|H>!s+/3z!#=%-f2!s2-!#=\;!s6&5Q2vO4!|l|!#:f$g!#XH%!|t%NO2S48!#=KB!s}@>g00[V!}s&48!t$'6O2S49!#Di,!u%]j!u%%49!}L/!#>,/46!#:@l!#9vA1g!#V4$DQ1iQ10f2Q3S!$:|+jf4!#Lm&!#9f%tQ1Df7Q!#LB$!|\'O!#:4$:f9!|_4!#icV3PG!|\,l!$<B$!$;d+!$'4+!|h$7fOO:!|f4PQ2U!|f3!un&!{^&!#8|7!{B'!zoD!#A<Sf!#?~:4O6!xj0!t%>fO7!y-N8!xb-!#Qm&0!$Rc$C!#?7+Gf0O2f!xN/3u!x3-!x,18!#>8%>fSfRO2Q1VO2!wK$OO4!wI4QQ2T!#=wE!#5-+n!#4R%;!#4R&;!$#k/4<!#Q6N!wM:!#Yn<dQ3b!#f>x:!#Fg%!xQC45!#Io$!#P`bB!#;e=!#XJ%3q!#`{$!~1,6!~1-4:f8!~#H!#;T;1n!}v+uQ1o!$5,&!yB$3fOO9!yD4RQ2S!#Q1>!u@3!x|~3!#_U$!#OXSF!yr?J!#81$!yxG!#L~D45Q!#L9&!y@fB012>i2?4__p!#9=$?i2@4__p!#9E$@!wQB!yk&f4!#L4&f6!yz&7!#9/$!z$19!z$1;!z$[!s+$>!s+$?!s+$@!z:&r!z:+tQ1sQ1qQ1p!zC%store!zC+<!zC1!z:-!#8r4!#8g$Q!$3`+\=!w`7O5!wV;Q2Sf0!t?/!#AP$!s$1!$An%QfPO3ei2A5F_ctx!wK$Ai2B4F_ns!s4$Bf1f0O2n211100001012!s/$00!sF$<i2C4F_sh!s4$C!sTED6F_slot!s6$D!sVEE5F_re!t[%E!sUEF3F_c!s3$F!sS'0!sS<G3F_!tW%G!t$EH4F_lo!s4$H!t%=!vw&5f4!vw$I3KF'!wM$IpB!st&!s++i2J1k!sw$Ji2K1A!s1$Ko").
Qed.

Lemma K_low : forall A k, 2147450880 <= A -> A + k <= 2148301824 -> 0 <= k ->      (* [comment removed for export] *)
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma K_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma K_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= shad UB \/ PGE <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#%#\p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Cg003gS14Q!s%&3Q!s2,!s%Bg001mS15O1O1S16O1S17O1!s$7S18!s1,9!sJ9!sC%:f1O2Q!u>$3JS1;f2!s7%2Q!uBF!s%-4!s%R!s}J!ub&<O1S1=O1S1>!u3/?!s/'@O1S1AO1!s$aS1B!v&'2RS1Cf2O2g0030S1DQ11Q1;f4f3!s:$:hS1Ep,2UBO!v^%p,3PGEf4O2O2p,2KFg006Qg004LS1FQ1F!s~%8LS1Gp,2rcO1p,2lo!sc&2log009oS1Hp,2sp!wG$!uL$IO2S1JO2O2S1KQ!sq&!t]&p,1tQ!sH%LQ1:!sr$Q1Bp,1tO2O2!sT'1Q1I!s:%S1M!sc'L!xR1!v[&S1NO1S1O!sq&!xtM!xP;4!x2+PO1S1QO1!s$IS1R!u='!u?&M!u,'!v^'!sB%S1SO2S1T!uc-2!tB$p,1c!v|&1c!s;$>O1S1U!s[%V!sV-Bp,3res!uj&;!s4%!usL4!s2:3Q1N!uD,WO1!s$F2S1X!uW/S1YO2S1Z!t{-!tm+I!z#$AB!v=&!sA%2ABp,!v0%[Q1XO2S1\Q1Fg00:LS1]Q!yu$UBQ1UO2S1^!sg2!vW+n!v&,2UB!s7%S1_Q1[!v\%`!s,%aO2S1b!w@1!vQJ!y:+4!s%F!s_/?!veF!s$BS1cQ!}t$A!}t&Fg00<MS1dQ10Q!~6+Q1;!sM,p,3grzO2O3!ub1!{C&e!sF'!wR+!sn/!vv%O2!#3'$!sK'!s4%!t43sszO2S1f!wH&fQ1B!w3%g!{V%O2S1h!w9'!~f+5nod!zr&WO1S1iO2S1j!~r0!sI%!sg%k!tu'R!s>,S1l!s<'j!zB1m!t:2store!x[1!{E+S!yA%o!tI1!sX$!~$+!tF&!s;&!s6$o!~51S1p!ub'qO2S1r!tP13ctxQ1OO2S1s!t703ctx!t52!s9%!s4$s!#3B4tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zg00<gS1{g00>PS1|g00?0!y;$0O2S1}g00?PS1~!s9%Q1Jp,2spO4Q1|Q1}Q!s?,;!#7T'2!{q4PO1S20O1S2!z`,2!#9q$@0S23!#4n'!s^2!z<+24O1S25!sc,6!uS$27Q1;Q27!sb$<O1S28O2S29!tm7!tj8!}T-!t+'S2:O1S2;O!ty-<O2S2=!sk84Q!sQ1>O2S2?!tOL4Q2:!se,O1S2@O2S2A!sV/4!u#73Q!#9`6S2BO2S2C!tN6^Q1_!s=4!}K$!#6U&!#61$2D!sc6!~G'!~=&!sG5!v11!tx33!s/44Q2!u34!uE7E!y,:!sr1!s53!s%-!yP%F!t:E!s$%S2G!vC6!#4&&j!sB7!#32%oO4g00@MS2HQ1}O1O3!s$5S2If7f6O3f0Q1KQ1z!}|$TQ1yQ1{Q2If;f:!sC%!s:%FQ1VQ1x!sC&?f>!sC%!s:%FQ1ZQ1w!sC&CfB!sC%!s:%FQ1bQ1v!sC&GfF!sC%!s:%FQ1hQ1u!sC&KfJ!sC%!s:%FQ1rQ1t!sC&OfN!sC%rQ1tg00@mS2J!#4V'fRfQO2S2KQ1J!#?o%2spfR!#4O'!sN$2KQ27!#4O$29!sC%S2L!sF1=!sF&?!sF'M!sF1A!sF&C!sF'N!sF01^!#5W%_!sF'O!sF/!#>C'1Q2D!sH'P!sh1!#Fj6!sP&Q!tZ1E!sp&G!sF'R!t:1!#9e&!t_$j!sK'S!sK2!#8j/!sK'Tg00AHS2!}?$VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2g00AdS2^!#8E%!#8f&!#LLR!s%;!#@619!|QE!s$;S2_!#:<-!tt$!s5'!t~|!s%/8!trE!s$D2S2`O2S2ap-0p-!#;o%!s%-|g00COS2bg00D;S2cg00DgS2d!#SW$EPS2e!s1%F9S2fQ!s%'g00FXS2gO!vG$hO1S2iO1S2jO2S2kQ!sf$Q!sa$Q2iO2S2l!s:1hO2S2m!s:1fQ!sv$2S2n!s9'gO2S2o!#4;&pO3g00G7S2qO2Q2HQ2bO1O3S2rg00GcS2s!s8$g00HCS2t!sh$t!u4%HaS2uQ10f4O2S2vf2g00I?S2wQ10O1O4S2xf1!sT%Q!sO%5O2S2yf3Q!sJ+O4g00I]S2z!s7$g00J;S2{g00J_S2|!s;'KJS2}g00KiS2~Q2~g00LIS30g00LiS31Q!sQ&Q2}Q!sG$Q!sB$MMS32!sB:N1S33!u?%N\S34!tt$_!|Z$O?S35g00OfS36!xA$<O2S37!t{$PIS38O7g00PiS39!t+7f7O6S3:!sK$QMS3;Q2~O1Q2{!sS7Q!u49Q!u/9Q!u&$Q37Q35Q!tk%24O2S3<O4Q38O7!s^B<Q!uP$QoS3=!s7$!uV%!#Qv%2S3>Q!v%%1IO2S3?O3S3@!t%&O7Q!uAC!tJ>g00S6S3A!tD-5O2S3B!s4'!#Co%2O3S3C!uU$!tW%BO2S3D!tR&S3E!tS'g00RRS3F!v\V!t,%!uN'Q!x4:8O6S3GO7O8O8O8g00SY!sN+30O2S3Hg00T;f0!{a$Tmg00UGS3Ig00UgS3JO2Q1dQ!s6$VGf0f2O2Q3JO3dg00W!tX$1Cf1O3O4S3Ki204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8i294__p!sl%9!#549FQ11Q2_f3O2f5!#KJ&f4!s2%1f5Q1Hf3!yU$!#>@$1Q1;f2f3O2S3L!x<&!#Z=';f3f!z}$NQ1Hf5!s]&f9O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9f0!#?m'TO2Q2`p,2l!#N:,!sA%SfTf1fKfQO:i2:7__arith!v|$:i2;2H3!s2$;Q2JQ2LQ2]Q!#<O+2a!v97!#8S/Q2bQ2cQ!#8D&WRS3O!s1%X;Q10Q26O2S3P!#7O,!s%%jO1S3QO1S3RO1S3SO2S3TO3!#7}/3QO2S3U!s:'lQ2nO3S3VO3O3Q2qO2S3W!tQ&!s/+!tZ'Q!tU$Q!tH+3RO2S3X!t0+!s},mQ2oO3S3Y!s}-Z!s}'Z!#8z+!s$%Q!#8x%Q!#8s,!s+1uQ10f8O2S3[f9!#8Q+f4!s2-2!sS'!s8%f9!s]&!vK$\O4O4f1!t&<9O2!t#09Q2yO4f3!sz:7O2S3]O4O4O4Q!#9w%!#7Ko!#4n$cO2S3^!#7V,0O2S3_!#5#'`!t'Y!#63'6!#7_$ag00[VS3bQ!#6b%_!sJ'!u^$cO3!t@+d!uE_eO2S3e!uE$c!sx+f!sxY!tw%a!t%'!#\/&S3gO3!vO,1>O2S3h!t;+i!t;Yh!sx$!v:24Q1=!tA%jO3S3k!#<4Hk!sq$!#:2&!s$,Q!#>%vg!t;$7!thI7!#<#,UO2S3l!#=SL!tk:F!xG\>Q3?!x7&!t`%:O2S3m!u@ID!s^$>!xd+nO7S3o!#=B:;O6S3p!u[F!#>m\a!u-I!y}%B!w=ME!#B4^Q3m!t>0S3q!su+!ub^A!x41!#GC$2O2O3g00Xd!z%'!s>%6O2O3O3S3r!v@I!s}%r!se'8O2!y;&!vS,!#BQ$!s$%Q3HQ3K!#AM$!#AA$!#A8$!#A0$!#A$$!#@x$!#@p$!#@h&<4__x!s4%<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?!#A@$!#=tB!#Sf$cf4!#A7%dQ10f5!#v9$6!#j]-ef6O!#jL+f5!#5;+f7!#As'7!s_%8O2S3!#V2%3s!#j0%!s$'S3t!#U,,5O1!tJ%1f4!~G$O!#Yb,1;f4Q1IO2!#g[,!#BD$uO2f;O2!sN&3Nf8!sj%:f3!#C3,4f5O2S3vQ!#xw%Q1:!#Cd$!t+'6!u2%;Q1;f8!y-$Q23f9!xx%2S3w!sq'Q3w!xN$!v2$!#CY8!#CkT<!s+$=!s+$>!s+$?!#D'$f0Q1S!#mr$!#ZZ$!#nl$!#na-!#n@+1cp,1tfSfTf7fCfGfOfQfRO@!#D-$!#D$,MQ2\!#D$2!y5=!#BI02kQ3Y!#Ar%!sB7V!sB'!#B&,S3x!#B%C3]f7!#@v,7!#Aw=7Q2y!#Am6!sE,v!#AY57Q!#BK$O4S3y!#ARZ!#@g<!#?g<!#?/<i!#8I:9O6S3z!#<q&S3{!#;/Z!#9S;:O6S3|O7S3}!#7te!#7Gm!#7A'<O2!#Cf'!#=1J!s`%>!#6|=!#6xX!#6p$!#6h$!#6L%B!#P^=!#6O03!#6O-4!#P/$5!#6O05!#6O-4!#6O,6!#6S$!#6-&~!#5h/!#QI$S40!#5k-3!#P|&S41Q3!$&Y$:f3O2S4!#5{'vQ1;f6!w%%!#5x&6!vV$!$/,%!#4xh!#Qq,SQ1g!#4oE!#4k&GfQfRO=S43!#4j3NQ2[!#4jK!#3~,!~RF!|tE!|:~!|:`@!|:\B!|:~!|:M3~Q!zl%!zb5@!zb1B!zbyQ!z$6OQ2Z!z$6!u>92r!#;$8!#9s%!#:a'vf5!#gP-!#:a+!sO&!#:T'y!sO1!#T}y!#cA,25O2S44!#LN+!s<%FO2S45!yr+!t3::!tMY!#f-$>Q3lO3S46g00YGQ!t<-G!#Q:}DQ35Q44!t:+z!#LFO!}r]46!tA+|!|z'!|x^!|l&i2@4__p!sR%@i2A4__p!sZ%A!zv?!#9l$40!#Im%f5!s8$]Q1Hf2Q1U!||%!#Fj$!#:B$3uf8O2Q!#cv'!#cm'UO2!#HY$!}JX!}>&!s+$@!s+$Af0!~U$_fTO2Q1YQ1`Q1\!$;/%3resp,2UBfSfTf;f?fQO<!}x4PQ2Y!}x9!uz1!#FD'p!#F91!~23uQ10f2O2!#EP2v!#a#/!#rj/!}m~!}m$14!$2A$47O2S48!}u,!#Ve&!#D0:6O6!|h~Q48!tN+:!|h~!|h/!#YP+49Q!#oL+!|kX!#:S&!|]$!yM:!|I'2!|4%!|+&6!|+1f5!#lkW!{v0!{p%2D!{p+a!{h+A!{h/:!{h4QQ2X!{h0!u80!{N&!{L3xf1!{Q&3O2!{$F!ww949!wzB7!#?]1S4:!xs+4:!w~U!wc1!#GK&0f1O2f!#?&$f3f0!#4v$!sD'1!x'$3!sD%4f1!#?@/!wd8f0!$CD&!#F@&!wG$OO5!wC4RQ2W!#po6!w=4!w2$1O2!w0D!#DjD!~J93O6!wSB!#D<$GO2!#D:3!wMF!#\J'1Q1:f0!w#$f2!zr$G!vr:8!#8+%;fTfSO2Q2EO2fTfRO!#Bf4SQ2V!#tVL!#W81!#t81fQ3S!$-s,4;!#s$&T!s/'X!#s:3kQ2n!$:J+!#XG74;!#XG,!sB6!#Y#&S4<!sE&4<!#ss2S4=!#XsD\f8!#9_,8!#Xs6!sO%[!sO3v!#so;3]!s{<!#Y:28!#Yp%O4S4>!#:xZ!#kC_!#k;$iO2O3S4?!zk$!#kC+n!#B3%!#:tw!#uE$a!#G0B!sj@cQ!#tz+aQ3h!#Ns,!suW!#ta$h!sj`A!tg'!#tN&j!su`j!#QU,a!#wx+47!$/,%4@!#Q]G4@!sn$!#t=4S4A!xLD!#?#\c!tkH!u[&!#:X-B!#Uo~!#Uo&!#<@B!{v&!#n16!#Tyi>!#8=0!s%8!#]7,2!}`$!#]4-2O2S4CO2!#Jb$t!#A\&L!#mi$1f8f!#^$$4!#Jz'BO2S4E!#9Q%4O2S4!t/-5!#^_&S4G!s9&7!tB$f5!#kdG!#k^T8f0Q1q!#kXJ!$Fq$fSfTf3f7!#kV%>!#;$3TQ2U!#VhK!s%+!#8~,!#73\|!s@<p!s@<!#?J8<O6!#8A~n!#3E$H!#8A6!t_9=O6O!$$SI!#3[D!~@~!~@OH!~@~!~@0B!#Ll,B!#VCC!~[,f8Q1Ff9Q1Ff:!~j3n!~j'!~`$;!#iM&Q3tQ4DQ4EQ!~9%!~%/n!~%~!#Vq9pQ1mQ1lQ1k!~DLstore!~D2A!~D1!#NA-!#Iv3!#B<$Q!$Ig+\=!xs7O5!xS;Q2Uf0!t?/!#C'$!s$1!$Wa%RfQO3ei2B5F_ctx!xL$Bi2C4F_ns!s4$Cf1f0O2n211100001012!s/$00!sF$;i2D4F_sh!s4$D!sTEE6F_slot!s6$E!sVEF5F_re!t[%F!sUEG3F_c!s3$G!sS'0!sS<H3F_!tW%H!t$EI4F_lo!s4$I!t%=!vw&6f5!vw$J3KF'!wM$JpB!st&!s+2i2K1k!s}$Ki2L1A!s1$Lo").
Qed.

Lemma K_ctx : 
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#'y~p%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,3ctxg000jS13g001HS14Q!s%Og001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;!s4'<O1S1=O2S1>p,1tO2Q11Q12p,1tQ13Q!sT%?O2S1@!tx%O2O2Q10!sM$>p,3res!s[,3res!s]$!u'H3gS1A!s:-A!sI1<!u3,B!u@,!s$=S1CO2S1D!tv85nod!tx/!s6%!tz$BO1S1EO2S1F!sa9store!sa-!s6$!u]1!to+S1GO2S1H!sp,g0000S1IQ1IQ11!s>%f1!su'f2!s2%>!s7$g002RS1Jf2O2p,2KFg006Qg004LS1KQ1K!sJ%8LS1Lp,2rcO1p,2lo!sc$!s0$g009oS1Mp,2spQ!x$%NO2O2S1OQ!si&!uP%@!woJ!w^$A!wd'A!s%L!zM&PO1S1Q!wx;R!s1,S!sJ9!sC%T!vN&!u$J!u15!s%J;!tS=!s$IS1U!|V%O2!w5'1Q1?!s:%S1V!wD-=!uJT!t~5!s>+!w4&WO1S1XO1!s$IS1Y!t{'!t}&V!tk'!yu'!yQ%ZO2S1[O2S1\!uL-3!tE$p,1c!z>&1c!s;$8O1S1]!s`%^!sV-U!#35/D!t3/S1_O2S1`!sT-!#3U'?!{r$AB!tq&!sA%2ABp,1SO2S1aQ1D!sB$g00:LS1bQ!{e$UBQ1]O2S1c!sd2!u,+nO2S1d!sx+UB!s:'eQ1a!v3%!u;%f!uk1!wqP!zCJ!s_/9!x$E!s$CS1gg00:hS1h!ut%1!v@'<MS1iQ1IQ!s@$UBO1Q12Q!sM+p,3grzO2O3!ug1!yv&j!sF'!wQ+!sn/!vx%O2p,3PGEO2S1k!sN%!s7%!t73sszO2S1l!y#&lQ1U!w<,O2S1m!w>'!|B%FQ!~f+U!#7x+!tZ,Y!s;,S1n!s<'F!y~1o!sw-H!sw1!#86%!sw1!#8K-H!sq1pO2S1q!t},r!t%->!t%0!#9L+!t#+!s9%S1s!sU'!t$/tO2S1uO2S1vO2S1wO2S1!sT$yO2S1!vT${O2S1|g00<gS1}g00>PS1~g00?0!xL$IO2S20g00?PS21!s9%Q1Np,2spO4Q1~Q20Q!s?,2!#>3-!{/2W!xj$22!ys+23O2g00@0S24!~T+!s[2!yJ+25O1S26O1S27!sf'8!vO$29Q12Q29!se$!sG$:O2S2;!tm7!tj8!|j-26!t&'<O1S2=!{q-2>O2S2?!sk8AQ!sQ1@O2S2A!tOLAQ2!#@4'!sg%BO2S2C!sV/A!u#74Q!#7L6S2DO2S2E!tN6cQ1e!s=4!|Y$!#5e&!#5D$2F!sc6!}X'!}N&!sG5!v11!tx34!s/4AQ!x|,!s$=S2G!y0:!sr1!s53!s%-!yS%H!t:E!s$%S2I!vC6!#Cr&F!sB7!#CS%HO4g00@MS2JQ20O1O3!s$5S2Kf6f5O3f0Q1OQ1|!~,$\Q1{Q1}Q2Kf:f9!sC%!s:%KQ1^Q1z!sC&>f=!sC%!s:%KQ1`Q1y!sC&BfA!sC%!s:%KQ1fQ1x!sC&FfE!sC%!s:%KQ1mQ1w!sC&JfI!sC%!s:%KQ1rQ1v!sC&NfM!sC%rQ1vg00@mS2L!#4Q&2fQfPO2S2MQ1N!#=X%2spfQ!#4X'!sN$2MQ29!#4y$2;!sC%S2N!sF1?!sF&A!sF'O!sF1C!sF&E!sF'P!sF0!#?#%Q1e!sF'Q!sF/!#=V'1Q2F!sH'R!sh1!{I'!u>&3PG!t:+S!tZ1G!sp&I!sF'T!t:1!#JH/!t=+U!sK2!#8e/!sK'Vg00AHS2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2!}]$^O2S2_O2g00AdS2`!#8K%!#8o&!#FfR!s%;!#?L1S!|QE!s$;!#:?-!tq$!s5'!t{|!s%/R!toE!s$D!wi$ap-0!s%>!#5g&!s%/~g00COS2bg00D;S2cg00DgS2dQ1Ig00EPS2e!s1%F9S2fQ!s%'g00FXS2gO1O1S2hO1S2iO1S2jO2S2kQ!sf$Q!sa$Q2iO2S2l!s:1hO2S2m!s:1fQ!sv$2S2n!s9'gO2S2o!#4N$pO3O3g00G7S2qO2Q2JQ2bO1!s:%cS2r!s5$g00HCS2s!se$!s+,g00I?S2tQ1IO1f4!s;+HaS2uQ1If6O2S2vf6Q!sJ&O4O4f2!s4,f1!su'!sU$5O2S2wf3!sU/g00I]S2x!s7$g00J;S2yg00J_S2z!s;'KJS2{g00KiS2|Q2|g00LIS2}g00LiS2~Q!sQ&Q2{Q!sG$Q!sB$MMS30!sB:N1S31!uE%OfS32!xG$6O2S33g00O?S34Q!s<%25O2S35!ty$PIS36O7Q!s}9Q!sx$Q35Q34g00QoS37!s7$!t+%!#NS%2S38g00N\S39!s>$?O2S3:O3S3;O4Q36O7O7g00QMS3<Q2|O1Q2y!t=9!tT>g00S6S3=!tN-!u>$>!s4'!#Bm%2O3S3?Q34Q!sR/27O2S3@Q!tp&=!sM%A!tm&S3BQ!tiB!wZ<PiS3C!sB7f8O6S3D!s`:Q!s[:9O6S3E!s[R:O6S3F!s[R;O6S3G!s[R<O6S3H!s[R=O6S3I!s[R>O6S3J!s[R?O6S3K!s[R@O6S3L!{iBA!yh$3!{6+!s$3!yV'g00RRS3M!sr9!t1@!zs%!|A'!t|;AO6S3NO7O8O8O8g00SY!sN,}O2S3Og00T;f0f2g00Tmg00UGS3Pg00UgS3QO2Q1iQ!s6$VGf0f2O2Q3QO3dg00W3!|,$Jf1O3O4S3Ri204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>i2?4__p7!s4$?i2@4__p8!s4$@i2A4__p9!s4$Ai2B5__p10!s5$B!#<JTKQ11f3f4O2Q11f4Q1Mf2Q1?!#SX$Q!#E|$1!wK$12f6Q1=O2S3SO2Q1Kf8Q1Kf9Q1Kf:Q1Kf;Q1Kf<Q1Kf=Q1Kf>Q1Kf?Q1Kf@!sn&7!se&Tf5O2!s$5!#G=+!t^&Mf5!tY&fBO2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#Ha'!uh$sg00\aS3!#VN%!uD&VQ1KQ3!#X^'Q1E!v<$Q!#XO%o!sE+!#LW%GO2Q!#W[,3WQ1mQ1fQ1`Q!#`;$3U!#Qq$?O!#[x%^H!s7-Z!s\%XQ1O!tU%p,2loQ!#h]-spfRfSfKfPp,2KFOCi2C7__arith!{o$Ci2D2H6!s2$DQ2LQ2NQ2_Q!#G'+!#C+3!yQ7!#B{%Q2bQ2cQ!#Bl&WRS3Y!s1%X;Q1IQ28O2S3Z!#Aw,!s%+jO1S3[O1S3\O1S3]O1S3^O2S3_O3S3`!#BX/3[O2S3a!s:'mQ!#BQ%3bO3Q2qO2S3c!t\2Q!tW$Q!tJ/3^O1S3dO2S3eO3!t/1\O2S3f!t/-n!t/%g!t/+h!t/&!s/,c!s/4!sJ~!sJN!uy+!w<23dO1S3iO1S3!wC$kO2S3!#Fu03]O2S3!#Fu'kQ2m!u~%n!u~+o!tO=o!uc~!uc;!sJ~!sJ}!vb~!vb3!x{;2fQ3kO1S3pO1S3qO1S3rO1S3sO2S3t!|R'lQ2kO3!xj+u!t+'!s/=!}6,!sk+!~&'!yn+3a!}w$S3vO3S3w!t/-x!su'!s/b!wokx!s/~!s/W!wGF!uN~!uN5!w-d!#S&'!s$~!s$~!s$kQ!#Us%Q!#Un3Q2w!#Ud&!#U0%8O2S3yf8!#U_2!sZ/v!sE/!sQ2!t3+!#Vj%3!sa1!t2$7O2S3z!sk=O4Q!#VE%!#QKPQ!#KDW!#LO$!#R}$TO2S3{!#KO'!s^@!sX%UO2S3|!si$@!#M:'S3!tq=!szFYO2S3~!sz0S40Q3F!#N--!v9~!v9+!#Vr-!#`S$6O1S41O1O2S42!t~'EO2S43O3S44!u'$!v_J!vT$42!vT,45!vTY~!so0S46!sm<G!v=|AQ!v5'7!v5'GO2S48O3S49!v5U7!uD+:O7S4;!v8_!sr,<Q3H!#Ti4!yaS!u5E!v3&7O2S4=!tL+>Q3I!tDz!w8%!$$3&S4?!#W\/!scB3!~`-]O2S4!~$,!||~!||:8Q3:O3S4A!yJT38!w0+BO7S4CQ3J!u8E!#a8D!tIA@!tI$>!tI+D!suD!#7K[!{/-E!sVA!}$&!#78,4F!tf~2!wlH!#5t%!tc/G!tc}!x|-H!tfBA!tf4I!tf+!#`_]=!{<1!|n$23O2O3g00Xd!}1'!s>%8O2O3O3S4J!{XI!s}$4J!se':O2O3!zH0!#a_&!s$1Q3OQ3R!#`c$!#`W$!#`N$!#`F$!#`>$!#`6$!#`-$!#_~$!#_v&E4__x!s4%Ei2F4__x!#^z$F!s+$!#^x$:!s+$;!s+$<!s+$=!#XAK!#y~&3T!$3&,f7O2S4KO!$3%+!s8%Lf8O!#}e/!#_-$EO2!sc/6O2S4MO2S4N!sf,!s;$O!#_F&!se,7!#\3%TO2Q!t@'4Lf;!#_1-KQ4Mf=O!$;z1f6!t@$f6Q!$=u$!td3?O2S4P!t$&!t]$Qf@!ts&2f5!t`%RQ12f<!#^<$4S!sw%=!t$%!sq'>!sD&Tf!$AZ&2f=!u+$f>!#`y0?!sP&U!sP1EO2f?!sP1!$BO$S4Vf;!sP+;!u%&Wf@!sS1:f;O2S4X!$5n$f<!{9$Q24f=!{'%2S4Y!sl'Q4Y!zY$f:O2!#bE9!s+M!#boHE!s+$F!s+$!#b{;f0Q1[Q1_Q1pQ1oQ1t!#`~&!#b$$!#bO&!$BD$p,1cp,1tfRfSf2f3f?fCfGfPfQfTfUfWOG!#a0$!#a&,OQ2^!#a&U~Q!#U9$3b!#T_$4Z!s:-g!s:&[!s:&!s/,Z!s/4!sJ~!sJr!#Y713iO2S4\Q!#^P+4]!sk=]!u#~!u#;!sJ~!sJ5!ur~!ur3!wO3!wB$^Q3w!wO+_!sY'!s/a!t7+4^!s/'\!#^F/4`!sY'!s/>!ulG!u#j!x`~!x`5!urG!uN~!uNX!t^d!#]=~!#]=~!#]=qS4a!#]@>uQ1If4O2f7!s8&3zf7!#[}+S4b!#]@4w!sH1c!s5/!#]CDv!sd1d!sd1O4S4e!#]?Z!s@<40Q3E!#HS$f!#Q3Y!#Y=<!#Xh=!$/k;!#Vy<4<Q3G!#VH$S4g!s,%h!u&[>Q3HO7S4i!sg[CQ3IO7S4j!#ROd!#QzD!#P\D!#OAD!#M{n!#Mu'>O2O3!#MXM!s`,@!#MXG!#MV^!#MN$!#M@f!#M='S!#Jo+Q1KQ4Of7!#HQ$k!#KF/5!#M+35O2S4l!#L3+Yf5!s3$f9!#L#2!#L~+!t3,:!$&@%4m!s,%n!s>$lf<O2S4o!tI3?!sh+l!#Kl$S4p!sD&4!tW%qQ12f:!#KL%rO2S4sQ11f;!sD%t!st&4S!#Kf0GO2S4uf<!tR%v!tB,=!sp&w!sV1EO2S4xf=!sV%y!s|'Tf:!sL+:!t|$!#M`$S4z!sy,9f:O2S4{!sq%2!#N%%!t$&2@O2f9!#LQ_!#LKN!#LEk!#LA-!#L?-ES4|!#LB3PQ2]!#LBT!#:q,!#8{D!#8@D!#6^D!#6?D!#5x~!#5x~!#5xiB!#5x[D!#5x~!#5xp4kQ4nQ4oQ4pQ4sQ4tQ4vQ4yQ!~1+!~$+B!~$1D!~$~!~$NQ!}76QQ2\!}7?!#9$?!s%/~Q!$+x/l!#NE,!s8%!$6h'l!$+x$4}!#Eu$~!#Na&50!sl&!s/+!#PM2pO2S51!s:1jO2S52!$-,22lQ2nO3S53O3S54O!#On'55!t3'!s/>0!s/F!snj!$0J5_Q2mO3S56!u&+7!t1=7!u&O!snk!vb~!vbW!v>~!v>Y!wv~!wv~!wv~!wv~!wvg!v>~!v>X!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!snF!#dP~!#dP~!#dPq!s$~!s$~!s$m!$E_N;O2S58!$DG-S59!#gH4!sR$9O2S5:!$tl-f;!s^/;!$EoI:O2S5<!#g\/5=!sq/!$Er^}!#cg$5>!#dPZ!$AT<!$mD<K!#g==3L!$>G&S5?!tcZ!#T/F!$t6$6O2S5@Q3:!#T2%!s<%HO2S5!$t<&!t3^5A!$?Z&XO2S5BO3S5C!#V=+5!$uW'CO2S5DO3S5E!tD`!$x]$8Q4@O3S5Fg00YGS5GQ!uCEN!#W\J3O3S5HQ34Q5C!#WW+!$C@~34Q5!$K8'5I!$q@:BO6S5J!$AS~!$AS94=!$AS$5KQ!$AS/4>O7S5L!t~;CO6S5M!$AAf!#^v~!#^v+!$>3\!x++!sSA5E!$>01!t`}!$Iu'!t`BK!$?j25N!#ase5F!tLIH!$>yE!#aQkFi2G4__x!#aY$Gi2H5__x!$vg%Hi2I!s5$!$xE$I!#b'AB012>!s+$?!#_5Z!#oS&4r!#po-:O2S5OO2!#<v$P!#oz/9!#nJ$5Q!sW/9!#bg$!$wI,!$;z,!#q=,!s{$!$xT%O2S5R!#qy&2f7!$<b$5Sf8!#r8+2f8!#=v$T!sI&C!t7&Q1bQ1Mf4Q1]O2!sX&fA!u@$qQ5TO!$@A/!tr%8O2S5UfCO!$@,08!#rB,5UO2S5VfE!uO%4RQ4!s8$WQ11f@f6O2S5X!sa,AQ1=O2!$@X,@!$?r$A!uS%Y!sP,B!#r3$5Z!sS1E!$yy$O2S5[!sS,C!sS&\f>!sS+>!uq$f!uu&!sP'D!sP&]!sP1?O2fD!sP1;f<O2S5^Q1Mf=!$C+'!sA$=f>!xX%!$@3c!#gjT!$@9$G!s+$H!s+$I!#h&@!s+$!$|H%!#s8+dQ1qQ1oQ1nQ1u!#s>:1S!%[d%!#sG&p,1np,2UB!#sP';!#sR/VfWOM!#i@3RQ2[!#i@A!}-F~Q!#ek-!#h;'!#iF'52Q4~!#G^&qO2S5!$39&!s/+!$9B-54!sN+!$6$&!s/?_!s/F!snj!$s'43sO1O2Q!#hF,a!t0=a!u%O!snk!va~!vaW!v>~!v>Y!wv~!wv~!wv~!wv~!wvg!v>~!v>X!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!snF!#hF~!#hF~!#hF~!#hF~!#hF~!#hFy!#g5%;Q!#h+%!#gS0!#hj&!#g&,!#g`'5=f4!#gAP!#fzD!#e_~!#e_$41O2S5b!#e_+8!#eTd38Q5@O3S5c!#eI,bQ!#e>$d!#e>d5AQ4@O3Q5G!t}b!$~V$5B!#[\HC!sS$c!#eR~!#eR0b!#eR'eQ3NO!%1b~!%1b?PO2S5f!#eB%g!#eB0!u>Gf!#`U,hQ5J!#eQ~!#eQ~!#eQOb!ykId!#eQ~!#eQ/!wM+!t`Bg!#eQ3i!#eQe!%#f+5j!#3JI!~B$!#e_~!#e_2!s+$G!s+$H!s+$!#eEH!#[4U5PQ!#cp'4P!%\3$!#cf&4f7O2S5kQ!$Vo$!#cf18!#cf$!sX-!$|_%!%|g%5TQ5k!#cs04KfB!#ci-5S!$}h+fDO2Q5WQ5XQ5YQ!#bR'5\!${l0!#bH25]!sF1!#b>'S5l!sI'^!sI1]!#b1~!#b1v!#b'+!#b$En!&=l&S!#b+-2A!#b$>L!#b$3SQ2Z!$LBg!#b-3!$K:%rO2!$LM3e!s/'aQ4}O3S5m!#A\&qO2S5n!#Ge&n!sz3!$Io'!sr/3v!sd0!%Ux&!s/?n!s/<!$K&5m!$K&%p!t1+q!s\'q!t1=!sJ5n!tgF!s/Y!t^Y!sJ}!s/bn!t^a!xK=!tLQ!y;O!#j[&g00Yn!s-%ZW!s-%[8!%CZ%Q3lO3S5r!#j|+!sk&f!%d}%!{,0s!t:3!|M6mQ3b!s[0t!tx'!s/+s!uMW!#ly'!t{6mQ3g!ty2u!t;4!s/+u!tD=t!uW4^!u`=!%iR'k!%iR&5!~T1w!s}'w!uy4t!tm=t!u#=!uK5w!s/F!snG!sJG!u&G!sJG!w=5!u&G!yBF!t^?w!s\6!%]_~!%]_~!%]_~!%]_1!s+$3yf5!#U@,!$?80<O2f<!$~~/!$?205<!$?$/<!%#Q8!sW/:!sK/!s20!$?D058!sO23z!$?2c!$6~\!$?/=!&+p<L!st<;Q3N!#Sb~!$=O%gO2Q!$>v'1QO2S5x!#W@_8g00[V!#X<&x!t$'8O2S5y!$my+!u%^j!u%%5y!srB5J!t4Y3!#ZL,x!&9R,7!&7t%5z!#POHz!sn$|!#Xv1!x<\5IQ!$<\F!sd;!$=];DO6!#W/~!#W/p!$:]D!#S]C!%R-~!#SPDi2J5__x1!sq%J!s+$!$9~~1I!$7:/;!&i{%!$9W+;O2S5{O2f<O2!$9T2!%+L'5O!sC$!&2A+!$:{&u!sF&{!$7T$O!$8h/g!$9g'iQ1If4Q5T!&ck+j!#TX$KfB!s8%f5Q12f8!$;h$|!#Ts%|!&c#1Q1KQ5Uf!&hK$Q5VfFO!$9F'V!s1$fA!%R7,5ZfA!#T&'A!$99$B!#Tm-\!sF1E!#U5'!#Tm'4X!v7%1f=!%P}~!%P}=!#T_4J!s+$!$7pQk!#TnF3ssz!&h>$!&g]/!#Tw'!&gz$!&UP&!#U&'7!%+X1!$8&4TQ2Y!#U$D!{>4~Q!#HZ%pQ2!&Mt/!#nyE2!#@4/2O2!&MO-!&M]4!s2'!%,dCD!#<|Z!#6}84O6!sXR5!sXT6!sXT7!sX>!&Ja<!&JF<!&J'<!%sB;40!%pd/!#<+3!#eZ:I!#?'F2I!#A-%!#8V0!#8FK!#7YHB012@!s+$A!s+$!&C5I1f1f0!#5s$3Q1Kf4Q1Kf5Q1Kf6Q1Kf7Q!&Bi3Q11Q1Y!{K$!%b3,!#64+0f=Q!&_h$2!#4r5!#4B0!&Ar^Q12fSfRO2!&a'%tQ3VQ!&A#1!&@X,fSfQ!&@@$>!#383UQ2X!%^']5m!#T2%}!#OU&}!#3U,!#X1&5!#TZ+~!sN'!s/>}!s/F!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!sn~!snY!#\a~!#\a~!#\a~!#\a1!#CF%7Q!%\i&!#C,-!sI$4c!#[P'4d!$342S60!%J0d!#@<:!$+q\8Q43O3S61!$+f04B!#X[Z~!$#5062Q!%[t$!#UwZe!%[q$63!sg[h!$w0$64!#VK~!#VKL!wr:!&'=B!wg&!$,`L!$+ED!#W9B!tA&!%Lm~!%Lmj!#Uw-3!%[E33O2S6!%[8$!#Eh%!s8$6Q!%Zp$Q!&$s$<O2S67!s3$Qf>O2S68!%Md+!#S|%w!$'N'Q!%YP$!s?'T!%Ys&4W!%YF%69!sB'{f;O2S6:!s3$x!%Y1~!%Y1k!#Sa+!#T1$!%Y1:!#GE3VQ2W!#GE^v!#Fu$6;!s:&!s/>!#GW-!#uG+nO!#Gb'6<!sY'!s/b;!s/j!t^~!t^~!t^~!t^~!t^B!#|77!$/C$!yS&=!sY'!s/~!s/O!u07!$05+6>!sN'>!sW?!|?&lQ2l!ua-?!sb4!s/+!w+>?!s/4!xRG!vu~!vu`!zVl!vb>;!sJ=;!#HP~!#HP~!#HP{!#GU~!#GU[47!#GU%@!#GU1:!#GU<4<!#b]U!#IG_8O3S6A!#IGL62!%}q'!#E0F!#HYD!#H:~!#H:+!#GpZAQ!$NRg!&PdB!y:&!#I$~!#I$3A!#I$~!#I$r!&K%$!&Jw$9!#I92!%2`'!#I/&66!%|w&O2O2Q67Q!#Hn'!#H6%!%2g%!sh$8!#vT$<!#Hr-w!#v1%Q!&JU$EO2!#I:%!#Hy$!#Ho%u!#Ho~!#Hod!%zr1!#I%&!#HoH!#Hf,!#9f&!#X@+!#WS$Q!'B1+\=!z%7O5!yY;Q2Wf0!t?/!#XG$!s$1!'P^%QfPO3ei2K5F_ctx!yR$Ki2L4F_ns!s4$L!#n+$n211100001012!s/$0!%;A$Di2M4F_sh!s4$M!sTEN6F_slot!s6$N!sVEO5F_re!t[%O!sUEP3F_c!s3$P!sS'0!sS<Q3F_!tW%Q!t$ER4F_lo!s4$R!t%=!vw&5f4!vw$S3KF'!wM$SpB!st&!s++i2T1k!sw$Ti2U1!#rd$U!sN5!s+%o").
Qed.

Lemma K_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 208 + c * 80 \/ t + 208 + c * 80 + 4 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#'{Ip%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI3gS1=!s:-=!sU=!tB$>!tP'?!td,@!tq,!s$=S1AO2S1Bp,1tO2O2Q10!u$$<p,5nod!u8/!s6%!u:$@O1S1CO2S1D!s_7store!s_-!s6$!us1!tk+S1EO2S1F!sn'g0000S1GQ1GQ11p,1tf1!sq'f2!s2%<!s7$g002RS1Hf!tL-2f4f3O2Q12!tH$1t!w94=!s+'!xA&I!s,%J!t^,K!tS$@0S1Lp,1c!sh:!se&MO1S1N!sc,OO2O2S1P!u%'Q1P!sg$!yP$QO2S1Rf4!vN/2f5f4O!t}<!t>%!s%%!t5&S1SO1S1TO!x3-UO2S1V!w9,!sp3=Q!sV1WO2S1Xf5!tX16f5O!vW?S!si,O1S1YO2S1Z!tC4=!u57!s2%IO1S1[!sl/!sr'\O2S1]f6O2O2p,2KFg006Qg004LS1^Q1^!x_%8LS1_p,2rcO1p,2lo!tL$!s0$g009oS1`p,2spQ!}<%a!wT%bQ!si&!za&!}>J!wA-!s2/!s%D!y1&cO1S1d!uc5!sD%e!s1,f!sJ9!sC%g!v~&!u$J!u15!s%J>!tS=!s$IS1h!}z'S1i!w8'1Q1;!s=%S1j!wG1?O1S1k!uUT!u15[!tkE!s$%S1l!tq'O2!tm$j!t^'!yk'!u5%mO2S1nO2S1o!u?-3!xI$p,1c!z4&!~{&8O1S1pO2S1qO2S1r!sY-h!#8U/B!t6/S1sO2S1t!sT-!#8u';!{k$AB!tt&!sA%2ABp,1SO2S1uQ1!sB%g00:LS1vQ!{^$UBQ!tV%w!sd2!u0+!uJ$x!sx+UB!s:'yQ1u!v6%!ux%z!un1!w_P!z<J!s_/9!x'E!s$CS1{g00:hS1|!ut%1!v@'<MS1}Q1GQ!s@$UBO!#7?$!sM'p,3grzO2O3!ug1!}}&~!sF'!wQ+!sn/!vx%O2p,3PGEO2S20!sN%!s7%!t73sszO2S2!#:p%21Q1h!w<,O2S22!w>'!|8%DQ!~_+h!#=$+O2S2!t{+l!s>,S24!s<'D!z%025!sz-F!sz1!#=C%O2S26!sz/!#=[-F!st17O2S28!u',9!t+-2p,3ctxQ1kO2S2:!t:03ctx!}1+!t5%!s9%!v'$:!}<22;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2Bg00<gS2Cg00>PS2Dg00?0!xZ$GO2S2Eg00?PS2F!s9%Q1ap,2spO4Q2DQ2EQ!s?,PQ1R!s=6VQ1X!s=6ZQ1]!s=6wQ1y!s=4!xl$!}x'!}W%2G!sc6!yk'!ya&!sG5!#=g1!}+/!s;5!s+%JO!|FE2H!#>&64!sr4!s52!s%/MO1S2I!t:E!s$%S2J!vC6!#E5&D!sB7!#Dp%FO4g00@MS2KQ2EO1O3!s$5S2Lf9f8O3f0Q1bQ2B!z+$oQ2AQ2CQ2Lf=f<!sC%!s:$1^Q1rQ2@!sC&Af@!sC%!s:$1^Q1tQ2?!sC&EfD!sC%!s:$1^Q1zQ2>!sC&IfH!sC%!s:$1^Q22Q2=!sC&MfL!sC$!s:%1^Q29Q2<!sC&QfP!sC%9Q2<g00@mS2M!#Bt+TfSO2S2NQ1a!#9n%2spfT!|W+!sN$2NQ!#EK'R!sC%S2O!sF1!#DN&X!sF'P!sF1!#CQ&]!sF'Q!sF1w!sF&y!sF'R!sF/!#9i'1Q2G!sH'S!sh1!{I'!u>&3PGE!sP'T!sP02H!sp&J!sF'U!t:1!#Kc/D!sK'V!sK2!#4r/!sK'Wg00AHS2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2g00AdS2a!#4M%!#4n&!#BrR!s%;!|\2f!|QE!s$;!#6A-!tq$!s5'!t{|!s%/e!toE!s$D!wi$bp-0!s%2!#5[&!s%-2Dg00COS2cg00D;S2dg00DgS2eQ1Gg00EPS2f!s1%F9S2gQ!s%'g00FXS2hO1O1S2iO1S2jO1S2kO2S2lQ!sf$Q!sa$Q2jO2S2m!s:1iO2S2n!s:1gQ!sv$2S2o!s9'hO2S2p!#4F&g00G7S2qO2Q2KQ2cO1!s:%cS2r!s5$g00HCS2s!sb$s!u-%HaS2tQ1Gf4O2S2uf2Q!s5%6O2S2vO4f1!sQ%!s=&5O2S2wf3g00I?S2xQ1GO1O4O4g00I]S2y!s7$g00J;S2zg00J_S2{!s;'KJS2|g00KiS2}Q2}g00LIS2~g00LiS30Q!sQ&Q2|Q!sG$Q!sB$MMS31!sB:N1S32!uA%OfS33!x$$6O2S34g00O?S35Q!s<&MO2S36!ty$PIS37O7Q!s}9Q!sx$Q36Q35g00QoS38!s7$!sn%!#N?%2S39g00N\S3:!s>$;O2S3;O3S3<O4Q37O7O7g00QMS3=Q2}O1Q2z!t=9!tT>g00S6S3>!tN-5O2S3?!s4'!#Dv%2O3S3@Q35Q!sR0IO2S3AQ!te%B!te&S3CQ!taC!wR;PiS3D!sB7f8O6S3E!s`:!s=<!sr99O6S3F!s[R:O6S3G!s[R;O6S3H!xwBB!vv$4!xD+O!yR$!sw9<O6S3I!sH%!w&%g00RRS3J!xjTQ!x?&!ye'!tA;=O6S3KO7O8O8O8g00SY!sN,~O2S3Lg00T;f0f2g00Tmg00UGS3Mg00UgS3NO2Q1}Q!s6$VGf0f2O2Q3NO3dg00W!y_%Hf1O3O4S3Oi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:i2;4__p!sz%;i2<4__p!sz%<i2=4__p!sz%=i2>4__p!sz%>!#8_G1^Q11f3!#_6$1f4Q1`f2!~X$!#Ac$1Q12f1f2O2S3PQ12f6!~u&QO2Q1^f8!sh$^f9Q1^f:Q1^f;!s[&7!sO&R!#^q$O2O2f<O!#^{/!tE$S3SQ1`f5!tC&f>O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0!#D<'V!#D:%!#Vz$!#VR$zQ!#E[$!uJ$g00\aS3T!#H6+C!sY%!#PA$!#P/$!sE$!#H9%EO2Q!#OJ+!sD'!#OA'Q2!vt&!sF'jg00^H!#a;$;O2!sT$!s2'1bp,1tp,2loQ!#`M-spfUfVfKfSp,2KFO?i2?7__arith!z]$?i2@2H8!s2$@Q2MQ2OQ2`Q!#Bg+2b!xo0!#<G%Q!#<@%Q!#<;,Q!#<+$!#;Y&f1!#;y%3O2S3UO4Q!#;c%!#6q;!#3#\!#8@$!s+%9Q!#:,%KO2S3VO3g00XdS3W!sD$4!sD'OO2S3XO3O3S3Y!#3f'!t:@!t-%Y!sh'QO2S3ZO3!tP$?!#5r'S3[!#9S'3[O8Q3LQ3O!#33$!#3#$!~v%!~n%!~f%!~^%!~V%!w50!{b+0f1O2S3\!#k>$f2!uU$Q1Lf3Q!#j0%3]!}7'Q3]!tl$f0!|N-!}E$!|T$!sa+4!sa+^!sa,^!sa%1O2!|g-!|[8f0p,1cp,1t!yz$QO5!yh%!yb-PQ2_!yb:!y_:!yH$2O2f1Q3UO4S3_!yM~!yM%!yG+UO2S3`O3!x|O!sc+WO2S3a!x|6b!x|,b!x|O!xs3!xj$f2!tu$!#6i'2!tG$!xW5f3!sN13!sN%!xD@!x>$!x:%PO4!x:4QQ2^!x:J!w{~!w{4YO2S3c!w{Z\O2S3d!w{6e!w{,e!w{hY!w{1\!w{;Y!w{1\!w{NO!w{6RQ2]!w{0!#=|4!#>#9!s%12DQ2cQ2d!#NP3!s%5kO1S3fO1S3gO1S3hO1S3iO1S3jO1S3!sD$lO2S3!#OX03jO2S3nQ2nO3S3oO3Q2qO2S3p!tIE3lO1S3qO1S3rO1S3sO1S3tO2S3u!t11rO2S3v!s:&!tN+3!#Pu03gO2S3wQ2oO3S3x!#8o$yO3!t`+z!t`&!s/,p!s/4!sJF!uG+!tt+!tiEhO2S3{!ti&|O3S3}O3S3~!tl,40!t,&!s/+!tH5!sJG!tlWiO2S41!tl$O3S42O3S43!ti-4!tE'4!ti=!sJ~!sJ&!y_23sO2S45!s:1!t}$6!s:1fO2S47!s:'nQ2pO3S48!ub%9!u[+:!v_Fw!sl-oO3S4;O3S4<!vI-=!u5'!s/+:!s/4!sJ~!sJ&!u:+!v>+!v3+41Q48O3S4>O3S4?!u/+@!s|=@!s/4!sJ~!sJ&!}HG!#3`43tO1S4AO2S4B!{[32lQ2n!xc%C!ul+D!sq3!s^,!|M>w!sy-!xu$E!s~%FO!|D/!#6z&!s/,D!s/3!tEQ{Q!t7'H!t70I!s}'I!t-3!#3@O!}1>!u#Y41!u#+J!u#0K!s}'K!v8<!sJ>!u#H!|WG!t:F!sJH!t:G!{}G!sw+!x?=!s/,!yt>!~%~!~%W!sJH!#5s~!#5s1!sJG!#:v~!#:v2!sJQ!#>ei!#ACa!{6Q!#5`E!{Z?!yVk!~N~!~N3!xBG!t^k!yVk!#4-j!yVB!#r>&S4LO3!s$~!s$~!s$~!s$~!s$~!s$X!#bh8!s+%wf4!#\@%9O2S4MO4f2!sH1!sC$:O2S4Nf7!#cB,;!s2,S4O!#xT-!s+%v!sH1Pf3!s~6;O2S4Qf8!sP/R!s_/O4!#dDE0!#Y7l!#uo-!$#N$6O1S4SO1O2S4T!#Xd&CO2S4UO3S4VQ35!s<'gO2S4W!#Y]H!sX%hO2S4XQ35Q4T!#YR+4Y!uJ<K!#tjQ>O6S4Z!vA|=Q!v9'[!uI'EO2S4\O3S4]!uN$!v-I!u{&[!#yu&4^O7S4_!uM;?O6S4`!#vf&S4a!#zKX!u`NNO2S4bQ3;!#^I%!s<$2IO2S4c!uX+!t3\4c!t6'[O2S4dO3S4e!#`Z+4b!v|'AO2S4fO3S4g!tD`!$$;$!#`t'pO2S4hO3S4ig00YGS4jQ!uNE!wb9@O6S4k!#bDJ4O3S4l!xk$e!#|'/!#{c+!xBo!y~&b!y~+m!u=;AO6S4n!tTy!w<&!$HF&S4o!yj,4SO2S4p!to+q!to;BO6S4r!to]!~Zc7O2S4s!$+f$4t!~JUs!uY+uO7S4v!u^;CO6S4w!u^F!#jOa4sQ!#jDQ4sQ!#j964x!ty~!ty+`!tyT!#q154yQ!$3?]!tb&4t!x8+z!su`4s!tn0S4{!vgw!zj&[!zjI]!zj0O7S4|!tc~T!tcIV!tc4}!tc~b!tcIg!tc2!#r~+!{T\4i!tIIl!{>2!$4T$!s$5!$#OR!s+$7!s+$8i2A4__x!s4%Ai2B4__x8!s4$Bi2C4__x9!s4$Ci2D5__x10!s5$Di2E!s5$!$3Q$E!s+$!sP%:!s+$;!s+$<!s+$=!s+$>i2F4__p!t:%F!#t?Y!$Jd'12f9!$09%!$Wn'f9!#vD$^f;Q1^f<!sT0:!$0H$!sT-:O2S4~O2f=!$0;&S5!$[j%Q3Rf8O!$\G+f8f9O2S5!$3y&A!t7&Q1vQ1`f3Q1pO2!sX&f?!sg$SQ51O!$1=,!$bU%f8O2S52fAO!$a:1!s?%3f!$2\%!u-+8!$1`%gO2Q5!tr$4fEO!$nd/6O2S55!v1&!#y@-9!#y@$5!uR%6!sZ,6f7O2S57!v7&!#~q-:!#~q$6!sZ%8!s<&7!tm%9Q12f;!$6B%S5:Q11f<!sA%;!t+,=!$7:$5<fCO2S5=!s=&C!#Gn$5>!w7%!sV,>!sV&?!us%!sS'!sc$@f>!sS1?!sS$!v^%!s7$A!wU$f?!sM1<f=O2S5AQ1`f>!we$!sW+>f?!$8s&!$8Q7!s+Y!$9/HA!s+$B!s+$C!s+$D!s+$E!s+$!$9MA!s+$Ff0Q1nQ1qQ1sQ1xQ28Q25Q24!$8o&!$9>&p,1S!$hi%3r!s5$c!$8:$1np,2UBfUfVf3f;f?fCfGfOfPfSfTfWfXfYON!$#83SQ2\!$#8A!}tE!#[%1!#l~-3y!#lO&5B!sE&!s/+!#\w4!sJG!t+0~!t++C!s`'C!t+=!sJF!t+/4!#n['5!#]]&5D!t+=!sJ~!sJ&!#y|4!#wq'3vQ49!#Y9&!u%$E!uH7<!sE+F!t4'!s/+E!s/4!sJ~!sJ&!uHB?!uH0G!sv=G!s/4!sJ~!sJ&!ztG!#z+44AO1O2S5HQ!#yh+5I!sU35H!w{-F!uz-J!t9'!s/+I!s/3!sk9H!sk-!#gT&!s/,I!uJ4!|^G!zh=!t[BJ!t[-L!sY'L!uH<!sJ>!t[H!zkG!t:F!sJH!t:G!z?G!sw+!ws=!s/,!y+>!|C~!|CW!sJH!#4/~!#4/1!sJG!#81~!#812!sJQ!#;;i!#=1a!{6Q!#4pE!{Z?!yVk!~N~!~N3!xBG!t^k!yVk!#4-j!yV8!#x3~!#x3~!#x3~!#x3~!#x3~!#x3t;Q!#x%%!#wP/!#w;,4Rf4!#vtP!#q&~4p!#pw+9!#[I'!#qy\9Q4bO3S5M!#dq,pQ4fO3S5N!t-`8!sr$cQ4hO3Q4j!t}b!#lv$4d!#^4HeQ35Q5M!#^4+!#pD~35Q!#nS+5OQ4k!t9zo!#a}/S5PQ!#q<^!#oKbcO2S5Q!#oK$5RQ!#oKR5Q!#ez+5SQ!#qeG!#m2a5Q!#o,R5Q!#o,75T!ty~!ty+`!tyT!#o,55U!#o,e5R!z2+V!su`5Q!tn0S5W!vgw!zL&!$%h'5X!zOB]!zO4Y!tf~!#o0N!tc-!t`~p!t`H5N!t`;!{T^!#8c&S5Z!#4&G9!#9F$!#o;~!#o;$!s+$A!s+$B!s+$C!s+$D!s+$!#niG!#cbV!#mQ+Q!%]?$!#mQ&3!#k2$[Q!$zu$!#mQ18!#mQ$3!#l}39!#h~$51Q5[!#m^6!s{$\f@!s_47O2f!%P0&!$gK$R!#mT%\O2fD!#jC'!#mH$8!#mH08!#mH,!sN'7Q!#ma$!#m<-9!#m<,!sK$9Q!#mR$!#m0%]Q11f;!#m0$!#o3,<!#lX%_!#lX&5>!$}D+!#m?$5@!#m5/5?!uY%!se$@!#lY$!#m$-5Af>!sF+!#lW$!#lI~!#lIz!#lC-!#l@=n!%U1&S!#lD22A!#l@@M!#l@3TQ2[!$lRf!#lF'!#`Q51!$^4%!#`Q%`!sP3!#fL&g00Yn!s-%ZW!s-%[8!$2g%Q45O3S5a!#fm+!t',!s/%7!$^G$5b!#JV+!t=$c!#PX&!s/+`!s/3!#g~4!t78!$l?$!t%-d!so'd!sx[|!sx2e!so'!s/a!wK6!$eS&!$bk-48O3S5f!tP0g!si3!s`5!w:+2l!$i@$5h!si0i!t]'!s/+g!s/4!sJ=!tGG3{Q!%BX+!tD&j!so'!s/b!yF4!#oy-!tM&!xC>!$lT'm!zN&kO3S5l!t{2m!t3'm!t3W3wQ!s}%n!s}2o!s}'!s/+!za5!yC=!tIH{!tI&!wE3q!s}'!s/>!zo5!xu5!snG!s\5!x55!v%5!w:4!yIl!s/5i!s/j!~nj!xu6!s/5c!s/F!u`5!{#4!#qq-!{q,nO3S5r!yF-s!sg'!s/+o!t3=!#3=4q!se4s!sA4!#4,4!v75!snG!s\5!#98'!v[+o!sn=!z,+!#9w-!$\q&!s$~!s$~!s$k!#`i>!#`K$Mf5!$YP,!#`W,!$Z'14Q!$Yy/<!#a$-f!t-74Nf6!sW9!$Z,7<O2!sJ0<!s>&8O2!$Z%_!$Ww<!$WB<4`!s@<_Q4k!#^m~!$N]%{O2Q!$NU'1dO2S5!$Fh&!s}Y9g00[V!#XY&t!t$'8O2S5u!#Y>,!u%]~!u%%5u!srB4n!t4Y4!#[C,t!%WS,7!%Uu%5v!#TSHvQ35Q4X!#Rz+!x<a4mQ!$Rh]4qQ!$PnG!sd:!$Qo;DO6!s|E!$P;D!$NbD!$N5D!$M`D!$LED!$K&,!#YA9!#XlC4!#XaG!#X_|i2G5__x1!sq%G!s+$!#XnBB!$HQ^G!$G~2!$HT'4~O2!$HH&f=!sM0;!$D'%w!$HP-!%T9'!#Xk0{!$HJ'}Q1Gf3Q51!%~A+~!#YP$^f!%rc$1f4Q12f8f:O2S5!%zP%5x!%}U1Q1^Q5!#YM'53!#Y=$^Q54fFO2Q56Q58Q5:Q!$FD'5<!sI%!u2$D!u2$!#W}2!sF0C!#W}112f;f<!s[%S5yQ11f>!ue%!#Wx~!#WxOG!s+$!$EIS20!#X/=3ssz!&&t$!&&;/!#X8/!&&\$!%sw&!#XC%7!#XC4!$E[5UQ2Z!#XAD!%nR:Q!#U4/wQ5h!#FQ'z!sE6!#Si${!sH&|!#D0&!s/+!sZ-5n!sL&}!sC'!s/8!#Dh8!#B$>u!#@x/!$ts1w!sC03!#An8!s:%f6!sa1v!sa06!$tIhE!#={^lO2S5~!#kl1!su:!%iW<G!tQX!tF&!#nt'60Q3H!#=VduQ3I!#CR\!$uk<!t=:Z!#l{X!%kj$!wK%kO2!#@yH!vO$3A!#@y,Q!$th$!#p9v!%To/A!#y?R3A!#y?6!tv~!tv+`!tvTa!tvU!%t@D!tI@A!t>0!#ABB!uuG!y`$2H!y`J!sU&J!#K\%!#A|:!#Atc!#AGGi2H4__p!sX%H!#9RM1^f!&<P+f4O2S61Q1^f7!%nz+!s@$5O2!$c&$!#@~0hf4O2f;!#@e$!#Am$^f>!#?0+4!$a9%kO2Q61O2!$^+13SQ12f5!#rg05!#rg$3!#?z04f5O2S62Q!#tz$!#rp-6!#rp$!&Qy%1Q55Q3R!s1$f8f6!#A/+9!&1y-7!#@`S!%png!#?|$!s+$Hf0Q1mQ1jQ1iQ1sQ27Q26Q25Q23!#@,5!#?o$!%^6$3f?!#?W+OE!#?S3VQ2Y!#?S;!xs7!#?J,4>!#>O$63!#??247Q4;!#?^&6!%;q&!s/,3!s/4!sJ~!sJ&!tk'g00WRS65!s1%X;!uL$OO2S66Q3mO3Q5{!u0+7!s}=7!s},5f!sU&8!sU=8!s/4!sJ>!tEI!#cL'42!u#+9!sN'!s/~!s/N!tt/!%c>+6:!sE7}!sE+;!sm'!s/+:!s/4!sJF!#mN5nQ!#v}$!t7&<!sY'<!t7=!sJ>!z34!t@,!$`E'nQ2m!t@-!%FD&!s/?!{DG!snY7!sna!{&>!snP7!t^=!sJ5!|b~!|b3!#4<~!#4<2!sJ~!sJ}!wv~!wvX!yV~!yV~!yV~!yV2!#4s3!#5i445Q!#~;$!#4O%>!sP@!#uw,6?!t''!s/+>!t=3!#7^=!t-9p!t--@!t-4!s/+@!st3!t-,!#9y?!#7C141!#~j$6A!tE-B!tE=B!t3<!s/6!snY!y|5!snG!{8G!snP!{8>!w]G!zlG>!sn=>!sn7!#z/~!#z/~!#z/p!s$~!s$~!s$m!$^j@7!#a}0!s2+!%WF37!#|<A7O2!sJ0!$_G1S6C!%W@~!%W@89Q4UO3S6DQ!$WqR!$L3+6EO7!#as]!so-F!#c>T4_!s@;60Q3G!#bic5OQ3HO7S6G!sg[P!vlBs!wA$h!#Z]'S6H!t9[SQ3IO7S6I!sgC!$ZjD!$Y9E!#`vb!$Z`'VO3Q!&Cs$4sQ!&Ch%6J!#a7M6JQ!&C]66K!u\D!$ZxC!$ZKD!$Y,~!|&-L!sVA!}x%!$WNM!#}3B!sw%!#}3~!#}3-!#bC6!#[zC!#{k-2!%Eh32O2S6M!#aa+l!s8%N!#b<&!sb,6!%Ev36O2S6O!sb/!s8$Pf8!#ba06Of:O2S6QQ!$VG06!#a4$6!%A4%S6!&m+,3Q!t8%6O!#{&%6S!s@&!#b;$7!#bl07!#bl$4!sn%T!#b&&!$W$&!#bf-8!#bf$!%EJ$6U!sQ'7!&Je%9!&Je':!&Je&6!'55'Q6V!&Je$!%ET$6WQ5]Q!$V~'5_f?!t5+?!#}j$!&UA-5<f<!sF+<!#}j$!#~2'5y!s?&=!s?%!#}b~!#}b<!#dF5!#}2%!#d$$5!#cz+!#|c0!#d0$!#c~'!#|Y&Q!#|['F!#d-3WQ2X!#d-Z!#[%%{!s/&2m!$P<$6X!#Jk'Y!#F?&Y!s\,5l!sC&Z!sC'Z!sy365!s+$6!&;e&kO2O3Q5n!s~+[!sa'[!t/3!t8/!te&lQ!t`-\!sN'\!t`-p!sC&]!sC'!s/>\!s/E2dQ6A!sy&^!sC'!s/>!sp5!uD4!snHY!s/F!snY!#Pm'\!snO\!se4!sn5]!sJ=]!sn=!tp5[!sn=Z!s\=!s/5!zS4!z&G!x06!yaj!yV~!yV~!yV4!uNk!w-k!yV>!s/+!xx5!yV~!yV~!yV~!yV~!yV~!yV~!yVn!#[]4!yV>!#6V=!sn5!uN5!#7F=^!sn=^!sn=!xf>!sn>!yVP!snP!yV>!uNG!yVG!w-G!yVG!sn5!yV8!#aE~!#aE~!#aE~!#aE~!#aE~!#aEe!#_w~!#_w94[!#_w%_!#_w04^!#_J<60!#^uT!#ai`\O3S6`!tp1!#a<>6F!#_qO!#_RD!#^aD!#^B~!#^B+!#\P~!#\P+!ws:!#[YC`Q!%5cg!%8XB!zj%!#\in`!#\i~!#\is6!#\i,!#[{&6P!#\U42!#\U,!#]/&6N!#\A/6QQ6RQ6SQ6TQ6UQ!#Y|4;!#Y\$5w!#Yu2!%1`/!#Yu;E!#Yu~!#Yuc!$>i0!#Yu&store!#YuL!&{5-!'$@3!#p~$Q!'C:+\=!zF7O5!yr;Q2Xf0!t?/!#qr$!s$1!'Q9%TfSO3ei2I5F_ctx!yq$Ii2J4F_ns!s4$Jf1f0O2n211100001012!s/$0!&'r$@i2K4F_sh!s4$K!sTEL6F_slot!s6$L!sVEM5F_re!t[%M!sUEN3F_c!s3$N!sS'0!sS<O3F_!tW%O!t$EP4F_lo!s4$P!t%=!vw&8f7!vw$Q3KF'!wM$QpB!st&!s+>i2R1k!t1$Ri2S1!~\%S!sN5o").
Qed.

Lemma K_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= AB \/ (AB + 16 <= A /\ A + k <= UB - 16) \/ UB + n <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#'Q~p%1p%2p%3p%4p%5p%6p'2g0030S10g000NS11g003JS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI3gS1=!s:-=!sU=!tB$>!tP'?!td,@!tq,!s$=S1AO2S1Bp,1tO2O2Q10!u$'5nod!u&&@O1S1CO2S1D!uN0B!sL'!sa3store!ue1!t]+S1EO2S1F!sp4!s[$O2O2g0000S1GQ1GQ11!sN%f1!vj'f2!s2%B!s7$g002RS1Hf!tP/f4f3O2S1Ip,2A!sN$0g004LS1J!tq'2AB!tn$8O1S1KO2S1Lf4!t1&Ig009oS1Mp,2UBQ!sE%N!uZ%!sd&UBp,1nO2S1Of4O2O2O2p,2KFg006QQ1J!s%$1g008LS1Pp,2rcO1p,2lo!sk$!s0$Q!t/$spQ!yI%QO2O2S1R!sd'!uB%<!yKJ!y:$=!y@'=!s%L!{@&SO1S1T!y:;U!s1,V!sJ9!sC%W!v@&!u$J!u15!s%J>!tS=!s$IS1X!{X,!ws&Q1;!s:%S1Y!wD1?O1S1Z!uRT!u-5!s>+!w<&[O1S1\O1!s$IS1]!u''!u,&Y!ts'!yx'!sB%S1^O2S1_!uQ-3!tB$p,1c!z>&1c!{>$O2S1`!sN-X!}L'S1a!}O%!t'/S1bO2S1c!sW-!#51';!{h$ABO2S1dQ!|w0p,1SO2S1e!}k$S1fQ1Jg00:LS1gQ1N!}[+!ty2n!w8&OQ1eO2S1hO2S1i!uY'j!uT1!wWP!z1J!s_/9!wfE!s$Cg00:hS1k!uf%!vm$l!v$%<MS1mQ1GQ!sC$UBO1Q12Q!sP+p,3grzO2O3S1n!uj1!y_$!sF'S1o!w?+!sq/!vp%O2p,3PGEO2S1p!sN%!s7%!t:3ss!sr$q!wE&qQ1X!w;%!wA'r!wA'!|3%DQ!~W+X!#8_0!tZ%]!s;,S1s!s<'D!yo1t!sw-F!sw1!#8f'!sw/!s;&!sV'!{g/S1u!tz,v!s~-2p,3ctxQ1ZO2S1w!t403ctx!t22!s9%!s4$w!|q5xO2S1yO2S1!vL${O2S1|O2S1}O2S1~g00<gS20g00>PS21g00?0!xQ$GO2S22g00?PS23!s9%Q1Qp,2spO4Q21Q22Q!s?,2!u-$1t!{L4=Q1[O1S24O1S25!y{'S26O2g00@0S27!~E%!s^5!yO'S28O1S2!{B+S2:!uS$2;Q12Q2;!sb$6O1S2<O2S2=!tm7!tj8!|o-!t+'S2>O1S2!#@/'O1S2@O2S2A!sk8=Q!sQ1BO2S2C!tOL=Q2!#8s/S2DO2S2E!sV/=!u#74Q!#776S2FO2S2G!tN6NQ1O!s=4!#?F%L!sV6!}M'!}C&!sG5!u|1!tk34!s/4=Q!xl,!s$=S2H!xx:!sr1!s53!s%-!yC%I!t:E!s$%S2J!v66!#E+&D!sB7!#De%FO4g00@MS2KQ22O1O3!s$5S2Lf7f6O3f0Q1RQ1~!}o$_Q1}Q20Q2Lf;f:!sC%!s:$1JQ1`Q1|!sC&?f>!sC%!s:$1JQ1cQ1{!sC&CfB!sC%!s:$1JQ1jQ1z!sC&GfF!sC%!s:$1JQ1rQ1y!sC&KfJ!sC%!s:$1JQ1vQ1x!sC&OfN!sC%vQ1xg00@mS2M!#F1+RfQO2S2NQ1Q!#=9%2spfR!#4B'!sN$2NQ2;!#4B$2=!sC%S2O!sF1A!sF&C!sF'P!sF1E!sF&G!sF'Q!sF01N!#<e&!sF'R!sF/!#=C'1Q1L!sH'S!sh1!{I'!u>&3PGE!sP'T!tZ1H!tZ&J!sF'U!t:1!#9-&!t=$D!sK'V!sK2!#8Z/!sK'Wg00AHS2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2g00AdS2a!#88%!#8Y&!#FLR!s%;!#?D1V!|QE!s$;!#:+-!tq$!s5'!t{|!s%/U!toE!s$D!wi$bp-0p-!#;\%!s%021g00COS2cg00D;S2dg00DgS2eQ1Gg00EPS2f!s1%F9S2gQ!s%'g00FXS2hO1O1S2iO1S2jO1S2kO2S2lQ!sf$Q!sa$Q2jO2S2m!s:1iO2S2n!s:1gQ!sv$2S2o!s9'hO2S2p!#46$qO3O3g00G7S2rO2Q2KQ2cO1O3S2sg00GcS2t!s8$g00HCS2u!sh$!s+,g00HaS2vQ1Gf6O2S2wf4g00I?S2xQ1GO1O4f2Q!s2,1!sc'!sX$5O2S2yf3!sG,O!sd$]S2z!s7$g00J;S2{g00J_S2|!s;'KJS2}g00KiS2~Q2~g00LIS30g00LiS31Q!sQ&Q2}Q!sG$Q!sB$PiS32!sB7f8O6S33g00MMS34!se:N1S35!uk%S6S36!s1%OfS37!xi$7O2S38g00N\S39!s9$AO2S3:O3S3;g00O?S3<Q!sT&6O2S3=!ug$PIS3>O7O7g00QMS3?Q2~O1Q2{!tW7Q!uU9Q!u,9Q!u$$Q3=Q!tH+28O2S3@O4Q3>O7!s^B@Q3<g00QoS3A!s7$!u3%!#Om%2S3BQ!ua&;O2S3CO3S3D!t%&O7Q!uAC!tJ@6!t?-5O2S3E!s4'!#D2%2O3S3F!uP$;!tB&S3G!tC'g00RRS3H!tHV!sz%!u>'Q!yK:9O6S3IO7O8O8O8g00SY!sN+30O2S3Jg00T;f0f2g00Tmg00UGS3Kg00UgS3LO2Q1mQ!s6$VGf0f2O2Q3LO3dg00W!#?@$Hf1O3O4S3Mi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__p!sz%9i2:4__p!sz%:!#5e;1Jf6Q!#>e$5!{w&Nf3!#Ku+f4f5O2Q11f5Q1Mf3!y`$O!#]F'f2f3O2Q12f7!sd$O!#^h,3f4O2S3OQ1Mf5!s^&f:O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0!#@T'TO2Q1a!#V$$!#^9%!#^R,spfSfTf?fKfQO;i2;7__arith!wL$;i2<2H6!s2$<Q2MQ2OQ2`Q!#=<+!#9=&!s%/!vb7!#9X2Q2cQ2d!#893!s%5kO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO2S3W!sr03SO2S3XQ2nO3S3YO3Q2rO2S3Z!tI3!s^'g00WRS3[!s1%X;!sq$:O2S3\!sy'TO2S3]O3S3^!sc'X!tC1PO2S3_Q2pO3S3`O3S3aO3!tJ+b!tJ&!s/,Z!s/4!sJ~!sJr!v`,[!s+$!vE+UO2S3cO3!v91QO2S3!x^+nQ2oO3S3eO3S3f!v@+g!t&4!w0+_!sa-!v}$hO3S3i!sa+j!tn'!s/+g!s/4!sJF!zQA3VO1S3!zP$lO1S3mO1S3nO1S3oO2S3p!ui1mO2S3q!s:1lO2S3r!uT3!sC&RO2S3sQ!uQ%tO3S3u!#N,$!uZ&v!t|'v!uZ=!sJF!v|,pQ3u!t++w!sN'w!t+=!sJ>!{%~!{%{!{MP!y#+3o!#>v$x!vd'WQ2l!wl-y!si'!s/>!zQG!snP!y1G!x'>!t:P!y?b!u&P!sJG!~Yb!zw~!zw~!zwD!xBu!wR>!{Z~!{Z4!wv~!wv~!wv?!#Qi&!s$~!s$~!s$~!s$~!s$5Q!#V#%Q!#Uz3Q2yf4!#UH%9O2S3z!#Uk$!sH/!sC$:O2f7!#Ub+S3{f;!#Uq-f!t'2w!sE/f3!sx6;O2f8!sJ-!su0O4Q!#Ve%!#SpRH!#R'a!#]9$6O1S3|!#;T$}!#SL&CO2S3~O3S40Q3<!s<'WO2S41!#T`H!sX%XO2S42!si$}!#T='S43!uJ<!#RA8=O6S44!s[R>O6S45!v\|=Q!vT&46!ud'EO2S47O3S48Q3<Q!vIJ!v>%46!#V9&49O7S4:!uM;?O6S4;O7!s$%Q!#ZDv!u]%8Q3CO3S4<!#ZR+3|O2S4=!uM+!t'\4=!#[L&9O2S4>O3S4?!#Y8/!t'Y!#[c,2IO2S4@!wb'KO2S4AO3S4Bg00YGS4CQ!u@b!t#%!#~X&S4D!vG,1\O2S4E!xA+F!v3H@Q4EO3S4G!y#$?!|?+!s$%S4H!x\w!}U&8!tz+I!z8;@O6S4J!z2y!v[&=!#3cH=!v?$A!#`oL!~btB!|'&K!~GT3B!w0+LO7S4M!w5;AO6S4N!uSF!#b9[!{f+S4O!sm<!~B_4AO3!uj$!{p,P!ue;BO6S4Q!vbDG!sv2R!xnHG!#g%`8!tC2S!wZw!#9'$!}?+!taB;!#9'/O7S4T!tcx0!tcT!#>$/U!tcxK!tcUB!tc-V!tc+!#k]]6!~l19Q1GQ26O2O3g00XdQ!#4V%!s>%:O2O3O3S4W!u&I!|O%W!se'<O2!|W2!#l]&!s$3Q3JQ3M!#kc$!#kW$!#kN$!#kF$!#k>$!#k6$!#k-$!#j~$!#jv&=4__x!s4%=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x10!s5$@i2A!s5$!#kX$A!#k^$!#kV$i2B4__p!tH%Bi2C4__p!tP%Ci2D4__p!tX%Di2E4__p!t`%E!#h^V!$$`'12f9Q1CO2!$9U,f9O2S4XO2S4YQ1Jf;Q1Jf<!sZ0:Q1E!sZ1:O2O2f=!#lw$!#m@&!#mY%;O2S4Zf6!s=/6f7O2S4[Q3N!s=&gQ1Mf8Q1KO2!sQ/!#>s$f9!#mu'8!tn%\Q4[O!$=}+4]!sW'Xf6O2S4^f@!sk4!s}$1f6!$D{%!uI06!tv$!uI%4^O2S4_fCO2S4`!sJ,5!t%%af:!#o;%J!v-,KO2S4bf5O2fE!tz+<f=O2f5!#p,+4[!sU&AO2S4!$F]$f;f7O!#p3,B!v{$f<!sl,!sU&dfB!#p]0B!x%$f=!sP+=!sP&e!sP3<!wL&ff>!sS+>!sS$f<!sP1;f<O2S4g!$=b$f=!}`$Q27f>!}R%2S4h!si'Q4h!}$$f;O2!#q{9!s+S!#rSH=!s+$>!s+$?!s+$@!s+$A!#rq-!s+$B!s+$C!s+$D!s+$Ef!ua'TfSO2S4iQ1NO2S4jQ1^Q1bQ1uQ1tQ1s!$1b&!$27&p,1n!$SS&S!$JI%!#sj$1cp,1tfSfTf3f;f?fCfGfOfQfRfUfVfWOL!#sc$!#s],PQ2_!#s]>!}wB!#YC$!#iP+!#k=1kO2S4k!#f/,!s/%sQ3e!#UU+rO2S4l!sq3!sh&nO2S4!$-,&3XQ3h!s[-n!s[&!s/,l!s/4!sJ=2dQ3f!sp&o!u@<!u5/3t!u&0p!sx'!s/+o!s/4!sJF2dQ3i!sy&q!sC'q!sy=!sJ=!u4,]Q!#v{+4r!sE7a!sE+s!sm'!s/+r!s/4!sJ~!sJ&!tk,c!tt,2n!w5-t!sP?3`O3S4!#pd'4!#dZ&!s/,t!s/4!sJ=!#qa-!t:,!#n+,4!#f-&!s/?!zBF!y?G!t[+!{n,]!t[1x!sY'!s/>!yUF!snH!y%~!y%3!sJH!x<F!sJ~!sJ5!v>~!v>X!xfG!sJP!#5La!{{G!sJG!wv~!wv~!wvE!~&~!~&4!wvk!#5c@!#pu+S4yO3!s$~!s$~!s$~!s$~!s$1S4z!#p{>vQ1Gf4O2S4{f:!s5&8O2S4|!#q,33zf6!#p~,4}f:!#p~>y!sE/!#p~'3{!s\1O4S4~!#phY!#n^S<O6S5!su=!#nx;4:Q45!#f\%51O7S52!#X~B!#g'[4IQ4;O7S53!sg[MQ4JO7S54!#ZrY!#bCS4P!#cLG!#Zy+Q!#aE$S55!#aHd!#`sD!#_XD!#^=D!#\zn!#\t'@O2O3!#\WM!s`,B!#\WI!#\U^!s+$=!s+$>!s+$?!s+$@!#[}-!#[u$!#[m$!#[e$!#[TQ!#XR,8!#[Q38O2S5!#Z+$f:!#[S&!#\&/EO2S57!#Y-%X!#VN&O2S5!sb$9!#Xs+4Q1;!#X\$!s:&4a!s=&A!#Z+'gQ1Mf7!#[K$!sO,!#Z^&8!#Wb'7!s2$4a!#[H,5:!#[H+5O2S5;f?O2S5!#]P,4Z!tv%5;O2fAO2S5=!uB,4!s\%>!t4%!#Z{,!#]&%!%&N%5>Q1M!#[7&5?O!$K~+:f;O2S5@!%&A&S5A!u\,8!u\&S5BQ11f9f6O2S5C!tM,@!vi&D!#\K$1Q4cf@!sX%E!sL0C!#Yf$!s7&;!#[8$5Ff@O2S5GO2S5H!#Zl,!w:%!#\:%4d!#ZH$S5I!sI&5@Q12f<!{o%!#\^+2B!$Mn$!#Zsc!#Zm`!#Zg;f0!#ZJ\!#ZF-!#ZD0IS5J!#ZG3QQ2^!#ZG]!#>9,!#<SD!#:rf!#:SD!#:4D!#8c~!#8c~!#8ciD!#8c[F!#8c~!#8c~!#8c159Q5:Q5<Q5=Q5AQ5BQ5CQ5EQ5HQ!#3A4D!#3A0F!#3A~!#3AdQ!~B6RQ2]!$ZBA!vXH!#N:$!#][+!$X=&3_Q2oO!#[~'5K!sP&!s/b!t7,s!s/'d!#`I/5L!sk=L!s/4!sJ>!u#j!t^l!uN~!uN~!uNE!t^e!$GB~!$GBL!$DJC!$s2-!sC-4|!#R>-f9!#R;8!s:%!$D-13z!$Dy-!sa1!$D#[!#R=S;O6S5M!s[;!#RW=:Q44!$9u'5N!#<nC!sm:!$Bc;4;!$3fX!$=}$BQ4AO3S5OQ4CQ4!$sP'4JO!$AQ{!$C2%>!$2h&5PQ!$7IG!t9:!$/bV<Q!$9h/4IO7Q!$66$!tRB!$8u\!$wK+!$8rP!zL9CO6S5Q!tGG5O!w-+R!#A'L=!$9j25S!x}H!$7Y[!x}+!$23G>Q3:O3S5TQ!$7g0!tnx0!tnN!t`%!$7d,!t`x<!t`U8!t`5!tI:5RQ!x[$!#FW~!#FW$!#FQ<B012Ei2F4__p!sj%Fi2G4__p!sr%Gi2H4__p!sh%H!#C[Y!#X>-7!#Xo37O2S5U!#Xo$9!#Xt&!#YH/!$5?'56!$/P&!#T2$VQ1Jf=Q1Jf>!#XJ+3!#Vk$7O2f?O!$5a'5UfAO2!tY3!$3v'5UO2fC!#W]%1Q5>!$3g+fEQ!#W['!$4f$S5W!#I#&4[!#WR&!s~,=!#W-%X!#W-,=O2S5Y!sL2CO2S5Z!#W1&5F!$7c$!#J>+4\Q5?!sC&@f8!#J0Y!#I|Z!$1zA!s+$F!s+$G!s+$H!$24%L!$~=$!#V[$iQ1fQ1d!#Vd=!#VW/!#Vs'!#V`1!#V\$!#K=4SQ2\!#K=l!#u35!s/X!#Ed'!sA>!sJG!t^~!t^X!uN~!uN~!uNE!t^f!#JS~!#JSh!#Ii%9!#uu%7O2!#JZ69!#JZD!#KJ&9!#uo54}!#Ka-!#JUF!#Hw~!#HwP4BQ4C!$N:+!t+<F!#I''!#I,~!$X=+5[!#I,~!#I,6!$ga/SO2S5\!$\0$5]Q!$\0R5\!#AG'S5^!#Is~!$S?-S5_!#IvR!#H~G!$[j45`Q5Q!#x['!#I-}=!#I-N=!#I-%a!#I-/S5bO7S5c!#I4}!ttI!tf%!#I4~1GQ!zk&!t`O!zk0d!#I7C_Q5`!#I7~!#I7J!s+$F!s+$G!s+$!#HwZ!#Gw55W!%D:$!#y</!#H&,!sB%4^fAO2Q!$TX'5>!$U@$!#xR,6!#xR'!$TL,9f:!s:%!#Gh,5X!$Vi,9!#wC%e!#GB%!sI&Zf:O2Q!#Gw0:!#wO$!#Gt+:!sX-4\!#H['b!#Gp~!#Gpk!$Rj+h!#GiC!#wO'!#Gm+2A!#GiJTQ2[!%GDQ2s!#?O8vQ1Gf2O2S5ff5!s;03O2f5!#?5>!#?;&!sK-!s23!#@U/5Q4{!%#w`!#[687O6!sX<!#cP<I!t4R:!t4>!#8+?!%VQ$!#=5-TO2!%Uw,7!%TP%5g!#5LHgQ3<Q42!#5L'!#@fa5PQ5M!sdF!#9??>!#<O/!#7'C!vQI!#yC2!#7K]!#73B!#6pDJf5!%TQ%Jf7Q1Jf8!#5}$f1Q3O!#4T$3O!%|41!$0h+3!#xl$!%Tu$!#58$f=!s4%3!#5/;!#4iB!$`?G4i!%kr0bQ1pQ1oQ1nQ1l!%~G$!%~W/res!%l<%Tf7f?fRO>!#4,3UQ2Z!#4,5!vI&!#Mw$2dQ2qQ2!%d[/!#LY=5f!%d-/!%d:1!s2'!#o6Z!%#X;4O6!{aE!$'Z,!#@b:!t+95O6!{OB!$%v$JO2!{W6!{UL!{C'!zw0!z8'1O2!z/%1!&;Z&0f5Q!%qF$2!z96!z31!%[,-Q4i!%r'%b!&<]%T!y6$6!y64VQ2Y!$e|m!$e:'m!%T~$5h!#~$'i!#Um&i!s\4_!s\-pO!#~[+!%D=&!s/?i!s/F!snX!tm,!%TL&!$h>5!$a^'sQ5h!#V#-!u6$k!sz'k!tXO!s\4!$Tq'!sn5!$UX4!sn5!sJ6i!snOi!sJ4t!sn=!$Xp3!sn6!sJ+!$U'3!wpY!x`Y!$W\4!wv~!wva!tp,!snG!wvj!wd,t!sn`!xf6!zFk!w-j!xfk!zFY!{6k!s\5!|w5!v>,!wv~!wv&!$lG5!wv~!wvW!~`6!w-X!wvS!$c2~!$c2~!$c2~!$c2~!$c20!#l3E:Q!$bx0w!$bcD3z!$b^0!#km1S5l!%TH~!%TH8BQ3~O3S5m!#g|04LO7Q51!#j|x!#dO+C!#fI$!$'e,!su]>Q4@O3S5nQ3<Q5a!sx`A!sx$E!$8>%oQ4C!trb!%Nj-24O2S5p!#grNEQ5pO3S5q!uR$n!#V&1S5r!#V'Z[!$fb%s!sg[^!$fb%t!#mh|!w@-!#mer4>!#me4!taG5o!#jU,!#Z|?q!#Op27S5u!#Z;_!tP&!{G'S5v!#[2`!#Z;0S5w!suC!#n{x!#40%!#n{O!#sq+x!#4XD!#mcG!tqF!$i`~!$i`~!$i`52!$7o32O2S5yO2Q58O2Q!%D=$4^!$gi$z!s3$_!$gY${!#m|+9O!#m|09!$gP5;!%D[%!#ln%g!$gD+|!s7$aQ5eO2S5}Q11f:!$g=$~!t1'Df;O2Q5GO!#n$0C!$fQ/!#n$/f!%CT&4e!$kP$S60!st'@f<O2S61!so&<!so%!$fe~!$fe|!$f]<!#nX&!$fe<!#[,3WQ2X!#[,vl!#[,$62!#XB&63!sS&!s/>!#[?5l!#[?/64!sY'!s/b!t[F!snG!#[QR62!#EE-!uH$5!sz'!s/=!#LN'!sA>!sJ,!ts4!sJ6!uc4!snQt!sJ=!#PM3!t:6!sA'!%@A73`!v;-6!sb'!s/a!%?u-!%BO+67!sN'!s/~!s/N!wA,!sA=!sJ~!sJ5!x1+!vo4!xU6!sJF!x^,x!|&-m!x^-8!sk'3!t7=4!st=p!#3<,mO3S69!t&-:!sy4r!sp4p!y>,!sb0;!tK3!|b>!{<6]!u\1<!sk=!t7G!~~O!s/6!#4|4;!s/4<!s/4!#5uF!sn5:!s/4!s\5!t$58!s/3!zHl!|p~!|pW!sA5!s/~!s/G!#6nd!&3g~!&3g~!&3g~!&3g~!&3gA!#\L~!#\L946!#\L$6=!#\L19!#Y=<!%@eV!#^>_47O3S6>!#^>5!%Aa&!#PjE!#YwC!#YXD!#Y9D!#V7D!#UbD!#U5D!vkW!v]&!#Tk'!#T>F!t6X=!t62b!#UN~!#UN&6>!#UN~!#UN~!#UN0!%t7$!%?g52!$ev-y!%?d+!#UY$5zQ5{Q5|Q5}Q!#TC+7!$C+,9O!$dk/A!#TJ2!%@$$!#T1$!#T#-E!#T#~!#T#x!%;^C!#TK&!#T#J!#Sv,!#;y&!#n<+!#m5$Q!&r5+\=!zf7O5!z<;Q2Xf0!t?/!#n%$!s$1!'$;%RfQO3ei2I5F_ctx!y{$Ii2J4F_ns!s4$Jf1f0O2n211100001012!s/$0!%}/$<i2K4F_sh!s4$K!sTEL6F_slot!s6$L!sVEM5F_re!t[%M!sUEN3F_c!s3$N!sS'0!sS<O3F_!tW%O!t$EP4F_lo!s4$P!t%=!vw&6f5!vw$Q3KF'!wM$QpB!st&!s+2i2R1k!s}$Ri2S1!&$i$S!sN5o").
Qed.

Lemma K_obj : forall A k, ((6807552 <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStore ()) [] "#&^Wp%1p%2p%3p%4p%5p'2g0000S10Q10g0030S11g004LS1!sA$NS13g000jS14g001HS15Q!s%Fg003gS16Q!s%3!sF%6g001mS17O1O1S18O1S19O1!s$IS1:f1O2Q!th$3JS1;f1f0O2Q14!tiG!t[16!s%L!tz&<O1S1=!th;>!s1,?!sJ9!sC%@O2!u8$!u&L!u35!s%J!s}J!uT&AO1S1BO1S1C!t}/D!s/'EO1S1FO1!s$aS1Gf1!ux+;f2f1O2g008LS1Hp,2rcO!xO+2RS1If!sR$1!sU&4f3O2p,1t!sg'p,1t!vh$!tm$JO2S1Kf4O!s[05f4O2p,3res!s],3res!yMO!s28!s%/!v9&S1L!ub,MO1!s$ES1NO2S1Of5!u,16f5O2p,5nod!u//!s6%!u1$MO1S1PO2S1Qf6!sc17f6!sc$store!sc-!s6$!un1!ts+S1RO2S1Sf7O2O2p,2KFg006QQ12!s%$3Q!wi+p,2lo!s}$!s0$g009oS1Tp,2spQ!wM%UO2O2S1V!sd'!th%KQ1@!t]&G!x6%O2!t--J!s:%S1W!sW-4Q1LO1S1X!s_&:!s_'!sa&W!sO'!yW,!tJ%YO2S1Z!t,-4!{T$p,1c!u2&1c!s;$CO1S1[!s[%\!sV-G!yL0O!t0/S1]O2S1^!sT-!yl+J!v\$ABO!sA/2ABp,1SO2S1_Q1O!sB$g00:LS1`Q!vY$UBQ1[O2S1a!sd2!u,+nO2S1b!sx+UB!s:'cQ1_!ul%!u;%d!uk15!s%F!#3=-!#3dO6Q!#3'&!s$_S1eg00:hS1f!ut%1!v@'<MS1gQ10Q!s@$UBO1Q1;Q!sM+p,3grzO2O3!ug1!#5,%h!sF'!wQ+!sn/!vx%!~|$PGEO2S1i!sN%!s7%!t73sszO2S1j!y#&jQ1G!w<,O2S1k!w>'!z{%Q!{T0!~$'!tZ,:!s;,S1l!s<'Q!y~1m!sw-S!sw1!~<&!sw1!~Q/S!sq1!yB$o!t},p!t%-;p,3ctxQ1XO2S1q!t703ctx!t52!s9%!s4$q!}05rO2S1!uL$!~+$uO2S1vO2S1wO2S1xg00<gS1yg00>PS1zg00?0!xQ$0O2S1{g00?PS1|!s9%Q1Up,2spO4Q1zQ1{Q!s?,;!#8Q-!{428!xo%}!yx,~O2g00@0S20!~Y+!s[2!yO+2!s'$2!sc+23!uP$24Q1;Q24!sb$AO1S25O2S26!tj7!tg8!|l-!t+'S27O1S28!{s-29O2S2:!sk86Q!sQ1;O2S2<!tOL6Q27O!}//2=O2S2>!sV/6!u#75Q!#C/6S2?O2S2@!tN6aQ1c!s=4!|[$!#5g&!#5F$2A!sc6!}Z'!}P&!sG5!v11!tx35!s/46Q!xy,!s$=S2B!y,:!sr2!s52!s%-!yP%C!t:E!s$%S2D!vC6!#=|&Q!sB7!#=[%SO4g00@MS2EQ1{O1O3!s$5S2Ff:f9O3f0Q1VQ1x!}y$ZQ1wQ1yQ2Ff>f=!sC%!s:%2Q1\Q1v!sC&BfA!sC%!s:%2Q1^Q1u!sC&FfE!sC%!s:%2Q1dQ1t!sC&JfI!sC%!s:%2Q1kQ1s!sC&NfM!sC%!s:%2Q1pQ1r!sC&RfQ!sC%pQ1rg00@mS2G!#@g+UfTO2S2HQ1U!#=Z%2spfU!#4L'!sN$2HQ24!#4L$26!sC%S2I!sF1:!sF&<!sF'J!sF1>!sF&@!sF'K!sF01a!#5T%c!sF'L!sF/!#=X'3Q2A!sH'M!sh1!{I'!u>&3PGE!sP'N!tZ1!sp'D!sF'O!t:1!#DR/Q!sK'P!sK2!#8g/!sK'Qg00AHS2RO2S2SO2S2!v~$UO2S2VO2S2WO2S2XO2S2YO2S2ZO2g00AdS2[!#8B%!#8c&!#L=R!s%;!#?N1?!|QE!s$;Q!#Jq0!s5,!t{|!s%/>!toE!s$D!wi$\p-!#;c%!s%-zg00COS2]g00D;S2^g00DgS2_!#T}$EPS2`!s1%F9S2aQ!s%$g00FXS2bO1O1S2cO1S2dO2S2eQ!s^$Q!sY$Q2cO2S2f!s:1aQ!s]$2S2g!s9'bO2S2h!#3n$g00G7S2iO2Q2EQ2]O1!s:%cS2j!s5$g00HCS2k!s`$k!th%HaS2lQ10f4O2f2g00I?S2mQ10O1O4f1!sN%Q!sI%5O2S2nf3Q!sG+O4g00I]S2o!s7$g00J;S2pg00J_S2q!s;'KJS2rg00KiS2sQ2sg00LIS2tg00LiS2uQ!sQ&Q2rQ!sG$Q!sB$MMS2v!sB:N1S2w!u9%OfS2x!wW$AO2S2yg00O?S2zQ!s<%2!vP${!ty$PIS2|O7Q!s}9Q!sx$Q2{Q2zg00QoS2}!s7$!t+%!#W+%2S2~g00N\S3!xu%JO2S31O3S32O4Q2|O7O7g00QMS33Q2sO1Q2p!t=9!tT>g00S6S34!tN-7O2S35!s4'!#A\%2S36O3S37Q2zQ2y!tO&Q!tH&g00RRS38!tMTQ!sw%!uH+g00PiS39!sX7f7O6O7O8O8g00SY!sI,tO2S3:g00T;f0!ys$Tmg00UGS3;g00UgS3<O2Q1gQ!s6$VGf0f2O2Q3<O3dg00W3!u`$If1O3O4S3=i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8!~f72Q13f3f!#;4$f4Q1Tf2!y,$O!#Y[+1f2O2S3>!sL%!#<8&2f3O2Q1Tf4!sV&f7O2pB1000!s++123!s+$4!s+$5!s+$6!s+$7!s+$8f0!#<r'WO2p,2lo!#U|/spfVfWfKfTO8i297__arith!vB$9i2:2H6!s2$:Q2GQ2IQ2ZQ!#9O+2\p-0!s%+!uq4!#5_%Q2]Q2^Q!#5P&WRS3?!s1%X;Q10Q23O2S3@!#4w,!s%2dO1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO2S3GO3S3H!#5h/3BO2S3IQ2hO3S3JO3Q2iO2S3K!ta2Q!t\$Q!tO+3EO2S3LO3!st1AO2S3M!st$!sq+N!sq4!tQ'3MQ2gO3S3O!sS+P!tFB2aQ3FO1S3QO2S3R!tN+3I!sq&S!sq+T!sq&!s/,!t''!ta+!u]+!s/,N!sS4!sn~!sn~!snz!w^+!zF/3QO1S3UO1S3VO2S3W!y'1CO2S3X!s:'eQ2fO3S3YO3S3Z!wt+[!t8'[!tn=!sJ5!u^5!snk!xv~!xv~!xv~!xv1!sn~!snY!xf=!zq82aQ3VO1S3\O1S3]!#>E$!sO13\O2S3_!s:1DO2S3`!#3{&XQ3M!#QZ&!{-&a!t_=a!s/4!sJ>!zk~!zk,!#Fc'!s$~!s$~!s$kQ!#IT%Q!#IO,!s+'nf4!#H{+f2!sC1lQ10f6O2f7!sJ-!s2-!#Iv-!s:%f3!sh67O2S3b!sk=O4Q!#J=%!#G-;!#Iw7Q!#F5W!#GW-!#P&$AO1S3!#eS$3dQ!#I&%PO2S3eO3S3fQ2z!s<'@O2S3g!#Gj&!t7A!sX%GO2S3h!si$d!#Is'S3i!uJ;!szG:O2S3j!sz0!vA<!#H_89O6!vs|6Q!vk'k!u#'RO2S3lO3S3m!u+$!v`J!vU%k!vU-n!vUYj!so0!v3;:O6O7!s$'Q!#NYB!tVW!uG$!vE&BO2S3o!ta&S3p!td;;O6!t\z!wb%!#pl&S3q!#P00!#Ra@y!{|-[O2S3r!wm+!t{Z!z7^~Q!#Se$s!ytT2~!u,-!wG9<O6S3t!uME!#SK]k!u$I!|K%5!{v-u!tc~d!tcIf!tc4v!tc}!wu+S3w!sVBs!tf4xQ!#Ye]!{R'IO2!t#$6!tW+y!ue[!#4x\!uL'S3z!x9H!{x'S3{!#6sI!t0,!#[s,!yd_4!}e1!vk%~O2O3g00Xd!s>$y!s>&23O2O3O3S3}!zBI!t'%}!se'5O2O3!xm2O8!s$3Q3:Q3=!#[p$!#[d$!#[[$!#[S$!#[K$!#[C$!#[;$!#[3&;4__x!s4%;i2<4__x7!s4$<!#[G$i2=4__p!sn%=i2>4__p!sv%>i2?4__p!s~%?!#Y/E!#[Q,5Q1PO2!#~1,f5O2S3~O!#~0+f5!s3$f7!s_06Q1R!s_16O2S40!s_/6O2f8O!$%['Q12Q3~f:O!$-]1!t/%3f5Q!$0X$!to3JO2S41!t9%3~O2f=!#]c-4!u$$42!s~%!s9$:!#>[$43!$7v4!ts$4!sR1PO2!$6@47O2S45f8!sO+8!tW$!$6+&3Q1If8O2S46!s\$!ui'!sV-f9!v>&S47!vC+!sY$8!t9/9f:O2S49!$$a$f;!{#$Q20f<!zq%2S4!t|+Q4:!zG$f9O2!#`@3!s+M!#`jB;!s+$<!#`v$!s+$=!s+$>!s+$?f0Q1YQ1]Q1nQ1m!#se&!#t:&!$4y$p,1cp,1tfVfWf3f?fCfGfOfPfRfSfUOD!#a=$!#a7,JQ2Y!#a7/!zn,!#N0%!#K82lQ10f2O2f1!s2&3O2O4S4;!#IoB!#7Z,!#4&b!#3|'29O2O3!#3_M!s`,;!#3_7!#3OL!~7-!yj'0f1O2f!yR$<!s9&!#gA$f0!yh%=!sR&3>Q1;f3!u5%!zx'3!tb$!$BK$!yJ;f0!xL+RO4S4>!x?4KQ2X!x?J!wy~!wy?=!wy\?!wyl!wP5=!wP1?!wPCQ!wB6LQ2W!#jl;!#8lB!s%+zQ!#g{/!#c$&3RQ3JO3S4?!#Z_&4@!sS&!s/>!sn,!#[d1UO2S4A!sC'G!sC'f!#hj$4BO3S4CO!#[s'4D!sw<4AQ3S!sP-E!tR'!s/+D!s/4!sJ>@!s/j!t:G!t^~!t^3!vV8!wD23LQ3OO3O3S4F!vo-G!si4L!s/'MQ3YO3S4H!sS+I!udO!sS+G!udr!sw,!t^~!t^O!x|~!x|3!#fC13]O2S4J!xZ4!#ep'IQ2eO3S4K!#`p&!x6$L!st3!si,`!xc$!sP+M!tO'!s/+!sb>!z;>`!~Y$O3S4N!tX0O!t-4!s/+O!s/4!sJ>L!sJ=L!sJO!t^~!t^4!{Q~!{Q|!t^~!t^~!t^~!t^2!~i~!~i3!t^~!t^}!wv~!wv4!~N~!~NX!#4-~!#4-z!yV~!yV,!#v}~!#v}~!#v}q!s$~!s$~!s$m!#yuClQ10!#Yd$P!#yz99O2S4Qf6!#y8,:!s2,S4R!#z$I:O2S4S!#yt-S4T!sq/!#z'^!#wy;3t!#wDQ=O6S4U!s[<n!s^;>O6S4V!#tp&S4W!#s=w!#x:,22O2S4XQ31!#Sj$!s<&CO2S4Y!#T]'!t3\4Y!#v'&!xo$ZO3S4[!#Uu+4X!#gn&NO2S4\O3S4]!tD_!$H[%~Q3rO3S4^g00YGS4_Q!uCD!wW:?O6S4`!#WWI2yO3S4aQ2zQ4[!#WR+!#z+~2zQ4X!#lX&4b!u=;@O6S4c!#x#~!#x#93o!#x#$4d!#o,/Q3pO7S4e!t~;AO6S4f!#wXE!#v=D!#tz}!w@+!sSA4]!#]T1!#xA}o!t`Id!t`2S4g!tcD!#u|q!xh:BO6S4hQ3{O7Q!#thi4^!v3Ia!#swC!#syZ!s+$;!s+$<i2@4__x8!s4$@i2A4__x9!s4$Ai2B5__x10!s5$B!s+$!sO%=!s+$>!s+$?i2C4__p!t1%Ci2D4__p!t9%Di2E4__p!tA%E!#biW!#p>,8!#t`,!#pX$2f:Q12f;!sM09!#tN39O2S4iO2f<!#t?&S4j!#qp&;f6!#so%kf7O!$xA+f7!#?'$l!sI&N!#tO'`Q1Tf3Q1[!$R]$Q12f>!#f5&f4O2Q4lO!#uQ/!tT%7O2S4mf@O!#u=07!tL$!uL&mO2S4nfB!#s,'4!#uJ%!sQ$=!uP$!#u1$S4o!sI'4!sI1!#u''S4p!sI'5f;!sI+;!uB$!%+'/4l!sF1J!uP%!s9&I!v_%q!#uE$fI!sX$9!#u7%rO2Q4iO!uG-:f;O2S4sQ1Tf<!#x#'!sA$<f=O2f:O!#tq^!#twT@!s+$A!s+$B!s+$!#u15!s+$C!s+$D!s+$Ef0!u+$:fWO2S4t!#uP&bQ1oQ1mQ1l!#uV41S!%':%!#u_%tp,1np,2UB!#ud%;f?!#ud%Q!#uf%K!#l13MQ2V!#l1A!|CCzQ!#fm7!#l7'4AQ4?!#Gu&iO2S4u!#M~&!s/=!#`Y-4C!s`+v!sE6!$Un+4w!sm'!s/+v!s/4!sJ>u!s/j!t:G!t^~!t^3!vj0F!vK+x!sN'x!ttO!s\5!vTk!t^~!t^X!x4~!x43!|L,!wq/N!|A-y!sY'!s/~!s/~!s/~!s/%!yw~!yw|!}7~!}7~!}7~!}7~!}7B!t^~!t^}!wv~!wv4y!s/~!s/~!s/~!s/1!yV~!yVQ!#i/~!#i/~!#i/~!#i/~!#i/~!#i/y!#h3%:Q!#i&%!#hQ0!#iS&!#h$,!#h^'4T!$da-!#h?F!#fF~!#fF$3cO2S4z!#fF+~!#f;d2~Q4XO3S4{!#f0,zQ!#e}$|!#e}d4YQ3rO3Q4_!t}cqQ2zQ4Z!#[,H[!sS${!#ev~!#ev0z!tf'4`!$^Y~!$^Y:!#kF$<O2S4}!#ec%~!#ec0!u;G}!#cD+!#goF!#eo~!#eoEz!xyI|!#eo~!#eo/4!$WnH!w`&!t`N!#elq4f!#eQL!$_gC!$HW'rO3!#e2~!#e2'!s+$@!s+$A!s+$!#dq;!s+$C!s+$D!#[3S!#cP'41!%6[$!$Iy'f6O2S50Q!$XZ$!#cF17!#cF$!sX-!$YI%!$W-%4lQ50!#cM040f?!#cC-4k!#c<%0O2fAO2Q4oQ!#bQ-:O2S5!#aL'!#bT7!$YD/JO2S5!#bW&!#bM'HQ!#bB24sf<!#b1+!u>%!#b2~!#b2gf0Q!#az+!#aw<n!%e9&S!#a{-2A!#aw<J!#aw3NQ2U!$O&d!#a};g00Yn!s-%ZW!s-%[8!$ql%Q3WO3S53!#bF,B!#A4&iO2S54!s|4R!$CL22f!%:0%!s[+5!s[&!s/,4!s/4!sJ~!sJ<!u;,`Q!$L-+56!sE4!#eW&!v7/!s`+!$MF$!ue-7!t6'!s/+6!u/O6!se4!snY!sJX!$H~=!us6X!$H~%!uu08!sq6!%9q+59!tA'!s/+8!s/4!sJ~!sJ'!w>}!sn~!snX!sJ~!sJX!uNY!xBF!#fq7!zh+!$R;05:!sv=:!s/4!sJ>!z&Y!vjR!%90~!%90~!%90~!%901!#SS$Pf5!#Sj,!%9B<4S!$></;!%9;8!sW/Q!sK/!s20!$>X6;O2!sV23b!$>My!$=p<4V!st<nQ4`!#Qc~!$<7%e!%$l$!#PD%=O2S5;!#UA_~g00[V!#J'%5;!t$'CO2S5<!$lA,!u%]h!u%%5<!srB4c!u8Yy!#XM+!u6,6Q1BO1O2O3S5=!#OBG5=!sn$h!#Vw1!x<\4bQ!$;%F!sd;eQ4h!#Tv~!#Tv+!$8j~!$8jOCO6!#R<l!y,&!%,6t!#R/@i2F5__x1!%ab$F!s+$!#R>BB!$7q[0!$7M2!$7t+iO2!$7o&f<!#QX,3!$7m-:O2!%+1$O!$6X/e!$7]'gQ10f3Q4l!&1N+h!#Rn$2f?!s8%f4!$8%$9O2S5!%wU%5>!&0b1Q12Q4mfA!s0&nfC!#Qr+2f>!#Qr'>!$76,!$73+!sF0!%,8/!#SS$5!#SL&!%+o&fIQ47!$:r'!sm%9!$77%f<!%'x~!%'x1!#Rs4F!s+$!$6,J!#S#+i!#S&=3ssz!&5w$!&5>/!#S3'!&5[$!%{/&!#S>%7!#S>'!$65:OQ2T!#S<5!|l$!%+u2lQ10f1O2!%#cC!#3/Pz!#32:3!%G[$!#3/F!sg94O6!#:\F2D!%>M%!%$'Q!~R'!}},!%4G,0!%#n$!};&0!{3&f3Q!&#D$!%$18!yI&!$<2%;fWfVO2S5?!&#~'5?!~9$fWfUO4!x;4PQ2S!%+ql!#bPbe!#bP3S5@!x8+5@!%1&[!%0r-P!%0r&!~a&3>f3O2S5A!sI&3!sI%!%0jC!|u%!|E$P!vx6QQ2R!vx~!vxRl!vx6B!vx,B!vxhR!vx/!vn/R!vnHstore!vn$O!vn3!ve/!#3k3!#Is$Q!&#Q+\=!v27O5!uY;Q2Rf0!t?/!#J`$!s$1!&4p%UfTO3ei2G5F_ctx!v0$Gi2H4F_ns!s4$H!&W]$n211100001012!s/$0!$OG$:i2I4F_sh!s4$I!sTEJ6F_slot!s6$J!sVEK5F_re!t[%K!sUEL3F_c!s3$L!sS'0!sS<M3F_!tW%M!t$EN4F_lo!s4$N!t%=!vw&9f8!vw$O3KF'!wM$OpB!st&!s+Di2P1k!t7$Pi2Q1!#BT$Qo").
Qed.
End Kinds.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition bnew (c k n : Z) (p : aptr) (b1 ctx : Z) : xbusy := mkXBusy c k n (BLive p) b1 ctx.
Definition xfast (X : aconc) (c k n : Z) (p : aptr) (b1 ctx : Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass (xc_free (x_cls X c)) (removelast (xc_cache (x_cls X c))) else x_cls X c')
          (bnew c k n p b1 ctx :: x_busy X).

Lemma xfast_busy_of : forall X c k n p b1 ctx c' k',
  busy_of (xfast X c k n p b1 ctx) c' k' = if (c =? c') && (k =? k') then Some (bnew c k n p b1 ctx) else busy_of X c' k'.
Proof. intros. unfold xfast, busy_of. cbn. destruct ((c =? c') && (k =? k')); reflexivity. Qed.
Lemma xfast_busy_slots : forall X c k n p b1 ctx c',
  busy_slots (xfast X c k n p b1 ctx) c' = (if c =? c' then [k] else []) ++ busy_slots X c'.
Proof. intros. unfold xfast, busy_slots. cbn. destruct (c =? c'); reflexivity. Qed.
Lemma xfast_cls : forall X c k n p b1 ctx c',
  x_cls (xfast X c k n p b1 ctx) c' = if c' =? c then mkXClass (xc_free (x_cls X c)) (removelast (xc_cache (x_cls X c))) else x_cls X c'.
Proof. reflexivity. Qed.




Lemma awf_fast : forall L st X c k n cnt b1 ctx,
  awf L st X -> 1 <= c < K_NUM_CLASSES -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k -> busy_of X c k = None ->
  1 <= n <= AREQMAX -> rounded_size n + rz_size n <= size_of_class c -> 0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= ctx < 2^31 ->
  awf L (st_fast st c n cnt) (xfast X c k n (a_next st) b1 ctx).
Proof.
  intros L st X c k n cnt b1 ctx WF HC CNT POS NK NB N FIT B1 AT1 CTX.
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  pose proof (st_fast_fields st c n cnt) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  assert (CACHE : xc_cache (x_cls X c) = removelast (xc_cache (x_cls X c)) ++ [k]).
  { apply cache_split_last. rewrite <- NK. f_equal. clear -LENC CNT. lia. }
  assert (LRL : Z.of_nat (length (removelast (xc_cache (x_cls X c)))) = cnt - 1).
  { rewrite length_removelast; [clear -LENC CNT POS; lia|]. intros E. rewrite E in LENC. cbn in LENC. clear -LENC CNT POS. lia. }
  assert (PNE : forall p ch, a_live st !! p = Some ch -> p <> a_next st).
  { intros p ch Hp E. pose proof (FRESH p ch Hp) as F. subst p. clear -F. lia. }
  unfold awf. rewrite E1, E2, E6, E7.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split.
  { (* [comment removed for export] *)
    intros c' HC'. rewrite st_fast_cls, st_fast_max_count, st_fast_ndist, xfast_cls, xfast_busy_slots.
    destruct (Z.eqb_spec c' c) as [->|NE].
    - rewrite Z.eqb_refl. cbn [xc_free xc_cache c_allocated_user c_mapped_user c_num_freed c_mapped_free_array c_count cls_set_count app].
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
      split; [exact LENF|]. split; [exact LRL|]. split; [clear -CNTB CNT POS; lia|].
      rewrite CACHE in ND, RANGE. rewrite <- !app_assoc in ND, RANGE. cbn [app] in ND, RANGE.
      split; [exact ND | exact RANGE].
    - destruct (Z.eqb_spec c c') as [EQ|_]; [exfalso; clear -EQ NE; lia|]. cbn [app].
      destruct (PERC c' HC') as (B1' & B2 & B3 & B4 & B5 & B6 & B7 & BLENF & BLENC & BCNTB & BND & BRANGE).
      cbv zeta. repeat lazymatch goal with |- _ /\ _ => split end.
      all: first [exact B1' | exact B2 | exact (proj1 B2) | exact (proj2 B2) | exact B3 | exact B4 | exact B5 | exact B6 | exact B7 | exact BLENF | exact BLENC | exact BCNTB | exact BND | exact BRANGE
                 | exact (proj1 B1') | exact (proj2 B1') | exact (proj1 B6) | exact (proj2 B6) | exact (proj1 BCNTB) | exact (proj2 BCNTB)
                 | match goal with |- ?G => idtac "PERC-LEFT" G end]. }
  split.
  { intros c' HC'. rewrite st_fast_cls. destruct (Z.eqb_spec c' c) as [->|NE]; [exfalso; exact (HC' HC)| exact (OUTC c' HC')]. }
  split.
  { (* [comment removed for export] *)
    intros b [<-|Hb].
    - cbn. split; [exact HC|]. split; [exact N|]. split; [exact FIT|]. split; [exact B1|]. split; [exact AT1|]. split; [exact CTX|]. apply lookup_insert_eq.
    - destruct (BUSY b Hb) as [CL M]. split; [exact CL|]. destruct (xb_st b) as [p| |]; [| exact M | exact M].
      destruct M as (M1 & M2 & M3 & M3' & M4 & M5). split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M3'|]. split; [exact M4|].
      rewrite lookup_insert_ne by (symmetry; eapply PNE; exact M5). exact M5. }
  split.
  { (* [comment removed for export] *)
    intros p c0 n0 Hp. destruct (N.eq_dec p (a_next st)) as [->|NE].
    - rewrite lookup_insert_eq in Hp. injection Hp as <- <-. exists (bnew c k n (a_next st) b1 ctx). split; [left; reflexivity|]. cbn. auto.
    - rewrite lookup_insert_ne in Hp by congruence. destruct (LIVE p c0 n0 Hp) as (b & Hb & R). exists b. split; [right; exact Hb| exact R]. }
  split.
  { intros p ch Hp. destruct (N.eq_dec p (a_next st)) as [->|NE]; [clear; lia|].
    rewrite lookup_insert_ne in Hp by congruence. pose proof (FRESH p ch Hp) as F. clear -F. lia. }
  (* [comment removed for export] *)
  intros b0 b2 [<-|H0] [<-|H2] EQ [p Hp]; [reflexivity| exfalso | exfalso | exact (UNIQ b0 b2 H0 H2 EQ (ex_intro _ p Hp))].
  - cbn in EQ. destruct (BUSY b2 H2) as [_ M]. rewrite <- EQ in M. destruct M as (_ & _ & _ & _ & _ & M5). exact (PNE _ _ M5 eq_refl).
  - cbn in EQ. destruct (BUSY b0 H0) as [_ M]. rewrite EQ in M. destruct M as (_ & _ & _ & _ & _ & M5). exact (PNE _ _ M5 eq_refl).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ablocks_fast : forall L st X LB c k n cnt b1 ctx,
  awf L st X -> ablocks L st X LB ->
  ablocks L (st_fast st c n cnt) (xfast X c k n (a_next st) b1 ctx) (HB (a_next st) (aslot_addr L c k + rz_size n) n :: LB).
Proof.
  intros L st X LB c k n cnt b1 ctx WF (BH & BF & NDI & NDL).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _ & FRESH & _).
  assert (OLD : forall p A n', In (HB p A n') LB -> (p < a_next st)%N).
  { intros p A n' Hin. destruct (BH p A n' Hin) as [(b & Hb & Sb & _)|(mb & ms & Lp & _)].
    - destruct (BUSY b Hb) as [_ M]. rewrite Sb in M. destruct M as (_ & _ & _ & _ & _ & M5). exact (FRESH _ _ M5).
    - exact (FRESH _ _ Lp). }
  split; [| split; [| split]].
  - intros p A n' [E|Hin].
    + injection E as <- <- <-. left. exists (bnew c k n (a_next st) b1 ctx). split; [left; reflexivity|]. cbn. unfold xb_user, xb_alloc. cbn. auto.
    + destruct (BH p A n' Hin) as [(b & Hb & R)|(mb & ms & Lp & R)].
      * left. exists b. split; [right; exact Hb| exact R].
      * right. exists mb, ms. split; [| exact R]. pose proof (st_fast_fields st c n cnt) as (_ & _ & _ & _ & _ & E6 & _). rewrite E6.
        rewrite lookup_insert_ne; [exact Lp|]. intros E. pose proof (OLD _ _ _ Hin) as F. rewrite E in F. clear -F. lia.
  - intros cls A n' [E|Hin]; [discriminate| exact (BF cls A n' Hin)].
  - cbn. constructor; [| exact NDI]. intros Hin. unfold hb_ids in Hin. apply in_flat_map in Hin. destruct Hin as (b & Hb & Hp).
    destruct b as [[p|cls] A n']; cbn in Hp; [| destruct Hp]. destruct Hp as [E|[]]. subst p. pose proof (OLD _ _ _ Hb) as F. clear -F. lia.
  - constructor; [| exact NDL]. intros Hin. pose proof (OLD _ _ _ Hin) as F. clear -F. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition unbx {P : Prop} (b : boxed P) : P := match b with Box _ p => p end.

Lemma aheap_pres_fast : forall (CI : list (Z * Z)) sp t c AB S UB PGE n nodes store res ctx lo grz ssz (LB : list ablock) m m',
  kfacts sp t c AB S UB PGE n nodes store res ctx lo grz ssz ->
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
  - eapply disjoint_outside; [eapply (K_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); lia | lia].
  - destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
    eapply disjoint_outside; [eapply (K_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); unfold AIMG_HI in *; lia | lia].
  - destruct BLK as (b & Hb & R). eapply disjoint_outside; [exact (HBK b Hb) | lia].
  - destruct SH as (a' & Ha' & ->).
    pose proof (shad_div a') as SD. pose proof (shad_div ATOP) as SDs. unfold ASHOFF in *.
    destruct Ha' as [ST | [CIa | FK]].
    + eapply disjoint_outside; [eapply (K_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: clear -ST SD SDs F_sh PSP; Z.div_mod_to_equations; lia.
    + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3). cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (K_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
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



Lemma arng_fast : forall L RNG st X c n cnt, awf L st X -> arng L RNG st -> arng L RNG (st_fast st c n cnt).
Proof.
  intros L RNG st X c n cnt WF (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & RC & RPA & RSC & RPSH).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FRESH & _).
  pose proof (st_fast_fields st c n cnt) as (_ & _ & E3 & _ & _ & E6 & _ & E8 & _ & E10 & _).
  unfold arng. repeat (split; [assumption|]). split; [| split].
  - intros c' Hc'. pose proof (st_fast_counters st c n cnt c') as (E1 & E2 & _ & E4 & E5). cbv zeta. rewrite E1, E4. exact (RC c' Hc').
  - rewrite E3. exact RPA.
  - split; [| exact RPSH]. eapply RSEC_perm; [apply Permutation_sym; eapply (sec_chunks_of_insert_prim st _ (a_next st) c n); [| exact E6| exact E8| exact E10]| exact RSC].
    destruct ((a_live st) !! (a_next st)) as [ch|] eqn:E; [| reflexivity]. exfalso. pose proof (FRESH _ _ E) as F. clear -F. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.

Theorem store_fast : store_fast_stmt DI AQ ASEC AFK CI.
Proof.
  unfold store_fast_stmt. intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X n lo c cnt k b1 maxc csz. cbv zeta.
  intros ALO ARNG AR BL HFK N HC0 HCNT POS NK NB KR HMX HCSZ B1 CEIL LO LHJ TL SHpre SHsuf CSa CSc ms' PM.
  clear SHpre SHsuf. unfold AMALLOC_STACK in LO.
  (* [comment removed for export] *)
  pose proof (small_facts n N) as (PRIM & NS & RZR & RZE & RSR & RSM & NSR).
  pose proof (class_small_facts n c N HC0) as (C16 & HC & SZC & NSZ).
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
  pose proof (max_cached_le16 c ltac:(clear -C16; lia)) as MC16.
  assert (CNT16 : 0 < cnt <= 16) by (unfold max_count in CNTB; rewrite CIN, HCNT in CNTB; clear -CNTB POS MC16; lia).
  (* [comment removed for export] *)
  set (S := size_of_class c) in *.
  pose proof (slot_in_region L st c k ltac:(clear -SZC C16; subst S; lia) (proj1 A1) KR) as (G5 & G4 & KS0). fold S in G5, G4, KS0.
  set (AB := aslot_addr L c k) in *.
  assert (G1 : al_space_beg L <= AB) by (unfold aregion, K_REGION in G5; clear -G5 C16; lia).
  assert (G2 : AB + S <= al_space_beg L + K_SPACE_SIZE).
  { unfold aregion, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF in *. generalize G4 A1 A2 C16; clear; intros. change (2^37) with 137438953472. lia. }
  assert (G3 : AB mod 16 = 0) by (subst AB; apply slot_aligned; [exact SAL| exact HCK]).
  assert (EAB : AB = aslot_addr L c k) by reflexivity. clearbody AB.
  assert (ES : S = size_of_class c) by reflexivity.
  pose proof (rz_size_small_cases n N) as RZC.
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
  { rewrite GR1, GR2, SS8, RMQ. generalize NSZ NS RSR RSM SZC C16 N RZC. clear. intros.
    destruct RZC as [E|[E|E]]; rewrite E in *; destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0]; Z.div_mod_to_equations; lia. }
  assert (GR7 : shad UB = shad AB + grz).
  { rewrite GR1, EUB. rewrite !shad_div. generalize G3 RZC. clear. intros. destruct RZC as [E|[E|E]]; rewrite E; Z.div_mod_to_equations; lia. }
  assert (GR89 : 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fef8000 /\ shad AB + shlen S = shad (AB + S)).   (* [comment removed for export] *)
  { rewrite SS8, !shad_div. unfold ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA in *. generalize G1 G2 G3 SP1 SP2 SZC C16 ES. clear. intros. Z.div_mod_to_equations. lia. }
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
        destruct (slots_disjoint L c (xb_slot b) k ltac:(clear -KB; lia) ltac:(clear -KR; lia) NKb ltac:(clear -SZC C16; lia)) as [D|D];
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
  assert (KF : kfacts (bv_unsigned sp) (al_t L) c AB S UB (PG + room) n (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo grz (shlen S)).
  { unfold kfacts. subst PG. unfold AMALLOC_STACK, K_SPACE_SIZE in *. change (2^37) with 137438953472 in G2.
    generalize CEIL LO TL1 TL2 TL4 C16 RES RHI RSP G1 G2 EUB RZR N NSZ NS RSR ES GR8 GR7 GR3 GR4 GR5 GR6 GR9 GR11 DL1 DL2 DL3 DL4 DL5 DL6 CL1 CL2 CL3. clear. intros.
    unfold iclr, AIMG_LO, AIMG_HI in *.
    repeat split; first [lia | assumption | match goal with |- ?G => idtac "KF-LEFT" G end]. }   (* [comment removed for export] *)
  pose proof (K_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (K_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (K_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (K_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (K_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_c_t) (unbx D_c_res) (unbx D_c_n) (unbx D_c_s)) as Kctx.
  pose proof (K_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_t_res) (unbx DL7) (unbx DL8)) as Kt.
  pose proof (K_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbx D_t_res) (unbx D_n_res) (unbx D_s_res)) as Kres.
  pose proof (K_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  (* [comment removed for export] *)
  change (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st)) (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)))
    with (st_fast st c n cnt).
  set (b1' := Z.lor (Z.land (hdr_b1_mid b1) 243) 0) in *.
  pose proof (b1'_range b1 ltac:(clear -B1; lia)) as B1R. fold b1' in B1R.
  set (X' := xfast X c k n (a_next st) b1' id).
  pose proof (st_fast_fields st c n cnt) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  (* [comment removed for export] *)
  assert (WF' : awf L (st_fast st c n cnt) X').
  { apply awf_fast; [exact WF | exact HCK | exact HCNT | exact POS | exact NK | exact NB | clear -N; unfold AREQMAX; lia | | exact B1R | apply b1'_at1; clear -B1; lia | clear -IDR; lia].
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
  { eapply (aheap_pres_fast CI); [exact KF | exact CI_OK | exact MUn | exact WM | exact HBK | exact HFS | exact PSP]. }
  cbn [fst snd]. exists UB, (repeat (Z_to_bv 8 190) (Z.to_nat n)).
  split; [reflexivity|]. split.
  { unfold ablock_range. unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    split; [unfold ablk; right; clear -G1 SP1 EUB RZR UBN G2 SP2 N; lia|]. split; [clear -N; lia|]. split; [clear -UBN G2 SP2; lia|].   (* [comment removed for export] *)
    rewrite EUB. clear -G3 RZC. destruct RZC as [E|[E|E]]; rewrite E; Z.div_mod_to_equations; lia. }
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

(* [comment removed for export] *)
Definition amalloc_fastP := amalloc_fast DI AQ ASEC AFK CI store_fast.
End S.

End CANSEC1.
