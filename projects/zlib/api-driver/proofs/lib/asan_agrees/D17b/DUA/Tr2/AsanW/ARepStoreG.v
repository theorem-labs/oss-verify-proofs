(*                      (                      ): r2 port (ASan pin) of         D17b/AsanW/ARepStoreG.v (md5                                 , replay 0) by           's relabel_a1 + repath_a1, then hand rules (   ,                  ): the 11-15 image top -> (addr! AIMG_HI) (7x), its shadow -> (addr! (shad AIMG_HI)) (KG_low, the fake region's shadow floor), iclr's image low bound -> AddrA.img_lo (aobj4_int); Section S's CI_OK -> the tier's ratified CI_OK text (                                ), weakened in store_prim's one use;     speed: KG_ctx / KG_t / KG_res / KG_obj close with only the band disjunctions their windows need, and the fake_untouched closing runs one sentence per element (proof only). Names and statements are kept otherwise. Where the text rewrites by shad_div it imports D17b/DUA/Tr2/FrameShA (   ), as ARepFrame does; where it closes ARepFrame's rt_hulls / rt3_hulls it unfolds r2's named cells (GOT_PGSZ / GOT_CFLAGS / ATP) and computes the closed RELRO shadow block, as          's ARepExt does. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_amalloc_icpt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_amalloc_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_amalloc_tailg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepStore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 (   ): shad_div, which 11-15 took from ARepFrame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (* r2: addr! (image names) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ARepStoreG () := KReplay.lz_vm "##EgI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!t6@1!u6,4Init5Logic2or!u2>3add!tHG!t&93and00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW5ABase7AIMG_HIC>!szg:ARepStoreG7CANSEC16KindsG7kfactsGC9!t6T3Lib8RunConst4ATOP!v|=sub!yM=ge!tLV4Spec9AsanEmbed4shad!xf9eq00!uUZ5Frame=disjoint_fromK!t319Datatypes4list02I!sF<prod00K!sFA1!vc=mul!tKB1K!z\<!zw94True!v=X6Common7RunDraw:atop_rangeI4!u7&9micromega:ZM!s1';!uL%!t3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!vl<3nat!sEC1!u2N1I!w~A!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<6option!yF8!tW24!t7F6!smE3!x}<8B!sm&!sH6!|R-CZ!sT$Checker_soundK!#82:!|r>bool!#6w>!sF$1!tZA=!tZ0!sR6!|d&4find!y%D!#40%5!sOK7!w4E5!zFI4!tAK4!tA>3Pol!#9c-!#Bc53!t]I!{:G1".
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
  exists k, 0 <= k <= 1 /\ (addr! AIMG_HI) <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma aobj_int : forall a n, aobj a n -> AddrA.img_lo <= n ->
  (addr! AIMG_HI) <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= AddrA.img_lo + j * 18446744073709551616 /\ (addr! AIMG_HI) * j <= a).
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
  /\ (sclr nodes 1048576 /\ (addr! AIMG_HI) <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ (addr! AIMG_HI) <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ (addr! AIMG_HI) <= ctx /\ ctx + 65536 <= ATOP).
Hypothesis KF : kfactsG.

Ltac kind := pose proof KF as KF'; unfold kfactsG, AIMG_HI in *; unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF';
  destruct KF' as (F_lo & F_t & F_c & F_res & F_slot & F_sh & F_ns & F_ctx);
  cbn [disjoint_from]; repeat (split; [lia|]); first [lia | exact I].

Lemma KG_img : forall A k, AddrA.img_lo <= A -> 0 <= k -> (A + k <= ADEPOT_LO \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI)) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#$iWp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Og001mS14O1O1S15!s,%6O1!s$'S17!s/'8O1S19!s4':O1S1;f1O2Q!tQ$2RS1<f1O2g0030S1=!s=%3JS1>f3f2O2S1?Q12!tH/3gS1@!s7'!s/5!s5+@!s>-@Q!t{'A!s,%B!t{,!s$;S1C!tf$4LS1DQ11!tU/!tJ7!tP8!s%23!tV+EO1S1F!tRC!s$'S1Gf3!vS$Q1?g004gO2O2O2p,2KFg006;Q1D!s%$1g007cS1Hp,2rcO1p,2lo!s`$!s0$g008hS1Ip,2sp!uH$!wg$JO2S1KO!w6$L!sq'=!t=$>p,1tQ!sH%M!uz4!s%;@!wI1!s%J4!ud'N!u};O!s1,P!sJ9!sC%Q!vK&!t}J!u-5!s%J9!tS=!s$IS1Rp,1t!wA%S!x4+Q1J!s=%S1T!wP'MQ1;!uMT!wI2!s;%A!tL,UO!toBO1S1V!tq'O2!tm$T!t^'!y|'!u5%W!s,%X!u<-2!xC$p,1c!zB&1c!u4'!xR$S1Y!s[%Z!s[-Rp,3res!ub&>!s4%!z9O!s283Q1:!uI,[O1!s$F2S1\!u\/S1]O2S1^!t{-!tm+J!}E$AB!vB&!sA%2ABp,1SO2S1_Q1\O2S1`Q1Dg009ES1aQ!}@$UB!uS$6O1S1bO2S1c!so2!vd+n!v2,2UB!s7%S1dQ1_!vd%e!s,%fO2S1g!wM1!vYJ@!yI4!s%>!s_/7!vmF!s$BS1hg009aS1i!uw%1!uy$g00:hS1jQ10Q!s@$UBO1Q1>Q!sM+p,3grzO2O3!ug1!#6j%k!sF'!w_+!sn/!v{%O2p,3PGE!sK'!s4%!t43sszO2S1l!wM&lQ1R!{}%S1m!s/'n!w>'!#6>'5nod!{#&[!y\%oQ!#4P'R!sF'!sd%p!tr'V!s>,S1q!s<'o!zL1r!t72store!x]1!{O,2S1s!tF1!sU$!tF%t!tF/!s>&!s6$s!t@1u!u]'v!s,%w!tP13ctxQ1;O2S1x!t:03ctx!#3F'!t5%!s9%!s4$x!#3Q0O2S1yO2S1!w4${O2S1|O2S1}O2S1~O2S20g00;BS21g00<MS22g00<m!y8$0O2S23g00=MS24!s9%Q1Kp,2spO4Q22Q23Q!s?,>!#;%'!vT/!#>^'S25O2g00=mS26!#4m-!s%+EO1S2!{d+S28!u6$29Q1>Q29!sU$5O1S2:O2S2;!tP7!tM5!}E1!t+'S2<O1S2=!|@-2>O2S2?!sk8@Q!sQ1@O2S2A!tOL@Q2<!se,O1S2BO2S2C!sV/!#6^1!#9C/S2DO2S2E!t?6cQ1d!s=4!|t$!#63&Q1bO2S2F!sc6!}p'!}f&!sG5CQ1G!t+6!}<'o!sB7!|G&sO4g00>JS2GQ23O1O3!s$5S2Hf6f5O3f0Q1LQ20!{9$XQ1~Q21Q2Hf:f9!sC%!s:$1DQ1ZQ1}!sC&>f=!sC%!s:$1DQ1^Q1|!sC&BfA!sC%!s:$1DQ1gQ1{!sC&FfE!sC%!s:$1DQ1nQ1z!sC&JfI!sC%!s:$1DQ1wQ1y!sC&NfM!sC%wQ1yg00>jS2I!}k+fQfPO2S2JQ1K!#=;%2spfQ!}d+!sN$2JQ29!}d%2;!sC%S2K!sF1?!sF&A!sF'L!sF1C!sF&E!sF'M!sF0!#>b%Q1d!sF'N!sF/!#;Z'1Q2F!sH'O!sh1!y2'!u>&3PG!t:+P!sP1!tZ&1G!sF'Q!t:1!#6z&!sK$o!sK'R!sK2!#6#/!sK'Sg00?ES2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2g00?aS2]!#5Z%!#5{&!#F<R!s%;!#=M1!#G`=!s$CS2^!#7Q-!tt$!s5'!t~|!s%/O!trE!s$D2S2_O2S2`p-0!s%%!#3A&!s%'22g00@nS2ag00AZS2bg00BFS2c!#SI$BoS2d!s1%CXS2eQ!s%'g00D7S2fO!vJ$gO1S2hO1S2iO2S2jQ!sf$Q!sa$Q2hO2S2k!s:1gO2S2l!s:1eQ!sv$2S2m!s9'fO2S2n!#4<$oO3S2pO3g00DVS2qO2S2rQ22Q2aQ2rQ2GQ2a!#4x$S2sg00EBS2t!s:$g00EbS2u!sy$u!uE%F@S2vQ10f4O2S2wf2g00F^S2xQ10O1O4S2yf1!sT%Q!sO%5O2S2zf3Q!sJ+O4g00G<S2{!s7$g00GZS2|g00H>S2}!s;'HiS2~g00IHS30Q30g00IhS31g00JHS32Q!sQ&Q2~Q!sG$Q!sB%lS33!sB:KPS34!u?%L;S35!tt$^!|n$L^S36g00MES37!xU$5O2S38!t{$MhS39O7g00NHS3:!t+7f7O6S3;!sK%lS3<Q3!sH$|!sS7Q!u49Q!u/9Q!u&$Q38Q36Q!tk&EO2S3=O4Q39O7!s^B=Q!uP$ONS3>!s7$!si%!#SW%2S3?Q!v%%1JO2S3@O3S3A!t%&O7Q!uAAg00P1S3B!uFTg00PUS3C!t`-4O2S3D!s4'!#Ho%2O3S3E!uq$!ts%CO2!tk&S3F!vh<!wk98O6S3G!vNB!t;/VO2S3H!t>+IO7O7S3J!v3+!uoV!t/'!w%'!tz;9O6S3KO7O8O8O8g00Q8!sN+3!w~$Lg00QZf0!}<$RLg00RfS3Mg00SFS3NO2Q1jQ!s6%ff0f2O2Q3NO3dg00TR!uU$<f1O3O4S3Oi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__p!sl%8i294__p!sl%9i2:4__p!sl%:!#71;!#;Q$2^f3O2f5!#J_&f4!s2%1f5Q1If3!{A$!#@@$!#@e&2f3O2S3P!yg$S3QQ1Df8Q11Q3P!xe&RO2O2S3S!sZ,3f!za$TQ1If5!sz&f:O2pB1000!s+2123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0!#B8'S!#?a'SO2S3UQ2_p,2l!#OA,!sN%RfSf1fKfOO;i2;7__arith!we$;i2<2H2!s2$<Q2IQ2KQ2\Q!#?#+!#:z:!#8e%bQ!#:h&U1S3V!s1&Z!sH$8O2S3W!#9s,eQ2iO1S3XO1S3Y!}f%Z!#:A/3XO2S3[!s:'jQ!#::%3\O3Q2qO2!tF2Q!tA$Q3WQ3[O3!s]-!s/%l!sf+]!sf;Z!s[4kQ2mO3S3^O3S3_!tFC!uT+3Y!#41$!sG'[Q!sh%`!sh+!#<-+O3O3Q!#<&%!#;I&yf1!#;N%!z+$aO4Q!#;=%!#8io!#4[$!#WQ&Q36Q38!#8kH8!#5C,Y!#6X'!#8EC!#6vQ6O6S3b!s[<!s=:;!#6]X!#9I$?Q3@O3!uT-;O2S3c!v4IH!s^$?!#8F'dO7S3eO7Q3G!v;H!u,:F!xL_G!xG&D!td+fQ!#:/&g!t`D!t/@c!t#2h!#:~fC!wS1!#BK$5O2O3g00VC!z<'!s>%8O2!~1%i!wgI!se%i!se':!}Z$!u;/!#;~&O8Q3LQ3O!#:v$!#:j$!#:a$!#:Y$!#:Q$!#:I$!#:A$!#:'$!#9{$!#9s?!#eS-!#q5%f3!|T%2Q1Df5!sI$Df6!#97,!#BB%j!#kr+Vf3!#:9$f7!#:?&3Q!t''G!#=K$R!s@%1Q1;!t7%!sv'!#;,%>Q1>f6!v|$Q26f7!vn%2S3k!s]&>Q3k!vD$f4O2!#:N9!#:TB!#:N3WQ1TQ1Sp,1cp,1tfRfSfCfGfOfQO;!#9~$!#9x,LQ2[!#9xB!#75'3`!#7F13_!s73]!s73\!#777S3l!#7:2vQ10f!v=$mf1Q3aO4S3n!#7=Z!#5F85O6S3o!#5FRbQ!#3j$;!~3%p!~3D!~UE!~$n!}z+>!}b$!}]N!s`+@!}]<!}[R!}UDDf!#lZ$Df4!#Cy,!}4$!}1/!xt$q!}4$5!|@%r!sU,1!sE%s!#DP%!#iy'Gf1O2S3uQ11Q3s!#D[%!#if$3w!}\&!s3$x!sr&3TQ1>f5!vX%!}G&f5!v,$!~[%!}@L!}:>!}6%!}4%9S3y!}74MQ2Z!}7C!|;-!{yF!z_~!z_`B!z_\D!z_~!z_03rQ3wQ!y85B!y81D!y8aQ!xu6NQ2Y!xu9!#Mw82s!#6>2!s+%!#Zl$f2!s6'wf5!#[%-!#[L+!sO&3!s6'z!sO/S3zO4!#G;y!#VY,27O2S3{!#DA+!#Va$FO2S3|!y@+!#E]<!tMW!#Yb$!#YR'b!#M0$}g00VfQ!tD-G!y{$!#H?[!#DhERO2S3~!un${!tE+K!#FEv!#;T8:O6!#F$&40!~Ng}!#Y1A;O6S41!}qZ!#D/$7!}}5i2=4__p!sR%=i2>4__p!sZ%>!|SB!#90$3jf4!#DI-aQ1If2!y1$f4O2f6O!$/j+1Q1Rf4O2S42f8!#DE,f:!#D='!#3@'If5!yv%2f<!#W3f!s+$=!s+$>f0!tZ$dfSO2Q3UQ1]Q1eQ1`!$-:%3resp,2UBfRfSf;f?fOO=!#3z3OQ2X!#3z;!vG0!#T?+pQ2qO2S43!s:&43!#Ca-!#4B13mf!#4M1wf4!#3l+!#hL0!#3s~!u=$@Q15O1O2S44!#3x+!#P[&Q3b!~Kz!~@$44!t6+;!t6F!#cPg!#S-'45Q!#c8$S46!#N9i!|z$!|i=!|f'2!|Q%Q1DQ4!|W$Q!#`F'3Tf5!#`5W!{z6!{t%2F!{t/f!{l+A!{l/!#Lp4PQ2W!#_jE1!#_m2!#]\'g00WM!s-%X6!s-&W!#[:&2kO3Q2o!|'%!|H$7!|H'7!|H>!s+/3!#=1/f2!s2-!#=d;!s6&5Q2wO4!|l|!#:f$h!#XP%!|t%NO2S48!#=SB!s}@?g00Y5!}s&48!t$'6O2S49!#Dq,!u%]k!u%%49!}L/!#>,/46!#:@l!#9vA1h!#V<$DQ1jQ10f2Q3T!$:r+kf4!#Lu&!#9f%tQ1Df7Q!#LJ$!|\'P!#:4$:f9!|_4!#ihV3PGE!|\+m!$<8$!$;Z+!$'9+!|h$7fOO:!|f4QQ2V!|f3!un&!{^&!#8|7!{B'!zoD!#A<Sf!#?~:4O6!xj0!t%>fO7!y-N8!xb-!#Qu&0!$Rf$C!#?7+Gf0O2f!xN/3u!x3-!x,18!#>8%>fSfRO2Q1VO2!wK$OO4!wI4RQ2U!#=wE!#5-+o!#4R%;!#4R&;!$#p/4<!#Q>N!wM:!#Yv<dQ3b!#fFx;!#Fg%!xQC45!#Io$!#PhbB!#;e=!#XR%3q!#a'$!~1,6!~1-4:f8!~#H!#;T;1o!}v+vQ1p!$52&!yB$3fOO9!yD4SQ2T!#Q9>!u@3!x|~3!#_]$!#O`SG!yr?K!#81$!yxG!#L~D45Q!#L9&!y@fB012>i2?4__p!#9=$?i2@4__p!#9E$@!wQB!yk&f4!#L4&f6!yz&7!#9/$!z$19!z$1;!z$[!s+$>!s+$?!s+$@!z:&s!z:+uQ1tQ1rQ1q!zC%store!zC+<!zC1!z:-!#8r4!#8g$Q!$3e+Y\!w`7O5!wV;Q2Tf0!t?/!#AP$!s$1!$As%QfPO3ei2A5F_ctx!wK$Ai2B4F_ns!s4$Bf1f0O2n211100001012!s/$00!sF$<i2C4F_sh!s4$C!sTED6F_slot!s6$D!sVEE5F_re!t[%E!sUEF3F_c!s3$F!sS'0!sS<G3F_!tW%G!t$EH4F_lo!s4$H!t%=!vw&5f4!vw$I3KF'!wM$IpB!st&!s++i2J1k!sw$Ji2K1A!s1$Ko").
Qed.

Lemma KG_low : forall A k, 2147450880 <= A -> A + k <= (addr! (shad AIMG_HI)) -> 0 <= k ->      (* [comment removed for export] *)
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma KG_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma KG_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= shad UB \/ PGE <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof. intros. kind. Qed.

Lemma KG_ctx : 
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof.   (* r2 speed (   ): kind with only the band disjunctions this lemma's window needs *)
  intros. pose proof KF as KF'. unfold kfactsG in KF'. unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF'.
  destruct KF' as (F_lo & (_ & _ & F_t) & F_c & F_res & F_slot & F_sh & _ & F_ctx).
  cbn [disjoint_from]. repeat (split; [lia|]); first [lia | exact I].
Qed.

Lemma KG_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 208 + c * 80 \/ t + 208 + c * 80 + 4 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof.   (* r2 speed (   ): kind with only the band disjunctions this lemma's window needs *)
  ltac2:(KReplay.run1z (kr_t_ARepStoreG ()) [] "#%skp%1p%2p%3p%4p%5p'2g0030S10g000NS11g003JS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$'S19!s/':O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI3gS1=!s:-=!sU=!tB$>!tP'?!td,@!tq,!s$=S1AO2S1Bp,1tO2O2Q10!u$$<p,5nod!u8/!s6%!u:$@O1S1CO2S1D!s_7store!s_-!s6$!us1!tk+S1EO2S1F!sn'g0000S1GQ1GQ11p,1tf1!sq'f2!s2%<!s7$g002RS1Hf!tL-2f4f3O2Q12!tH$1t!w94=!s+'!xA&IO1S1JO1S1K!ta,L!tV$=mS1Mp,1c!sk:!sh&NO1S1O!sc,PO2O2S1Q!u+'Q1Q!sg$!yS$RO2S1Sf4!vQ/2f5f4O!u$<!t>%!s%%!t5&S1TO1S1UO!x6-VO2S1W!w<,!sp3=Q!sV1XO2S1Yf5!tX16f5O!vZ?T!si,O1S1ZO2S1[!tC4=!u57!s2%!w6$\!sf']!su1^O2S1_f6O2O2p,2KFg006;g004LS1`Q1`!xe%7cS1ap,2rcO1p,2lo!tO$!s0$g008hS1bp,2spQ!}B%c!wW%dQ!si&!zg&!}DJ!wD-!s2/!s%D!y4&eO1S1f!u]/!ug/g!s1,h!sJ9!sC%i!w%&!u$J!u15!s%J>!tS=!s$IS1j!~$'S1k!w8'1Q1;!s=%S1l!wG1?O1S1m!uUT!wT+]!tbGn!tb'O2S1o!ta$l!tR'!y_'!sC%pO2S1qO2S1r!u3-3!x=$p,1cO2S1s!#4G$!~u+!xL$S!uT%uO2S1v!sa-j!#8W&S1w!s7$B!tA/S1xO2S1y!sW-!#8z';!{j$ABO2!sA-2ABp,1SO2S1zQ1!sB%g009ES1{Q!{]$UB!tf$8O1S1|O2S1}!sl2!uC+nO2S1~!t$+UB!s:&20Q1z!vL%!v3$21!v%1!wfJ=!wl-!s%D!s_/9!x?C!s$ES22g009aS23!ut%1!vH':hS24Q1GQ!s@$UBO1Q12Q!sM+p,3grzO2O3!ug1!~+%25!sF'!wY+!sn/!vx%O2p,3PGEO2S26!sN%!s7%!t73sszO2S27!{c%27Q1j!w<,O2S28!w>'!|?%DQ!~f+j!#=5+O2S29!t]'n!s>,S2:!s<'D!z102;!sz-F!sz1!#=P%O2S2<!sz/!s>&S2=!s\'!sw/>O2S2?O2S2@O2S2AO2S2BO2S2C!t8-2p,3ctxQ1mO2S2!uB13ctx!tD%E!tD-!s<%S2F!v=$!u;2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2Og00;BS2Pg00<MS2Qg00<mQ1GQ1!si$Rg00=MS2S!s9%Q1cp,2spO4Q2QQ2RQ!s?,QQ1S!s=6WQ1Y!s=6[Q1_!s=6}Q20!s=4!y%$!~='Q!}l$2T!sc5!z$+!yv&!t+5!#>-1!s/;!}Y/KO!|[FU!#>I6!s//!t%8!s%/N!t5E!s$'S2V!v@6!#ET&D!sB7!#E7%FO4g00>JS2WQ2RO1O3!s$5S2Xf9f8O3f0Q1dQ2O!z/$rQ2NQ2PQ2Xf=f<!sC%!s:$1`Q1vQ2M!sC&Af@!sC%!s:$1`Q1yQ2L!sC&EfD!sC%!s:$1`Q21Q2K!sC&IfH!sC$!s:%1`Q28Q2J!sC&MfL!sC%!s:$1`Q2CQ2I!sC&QfP!sC%!|\$29Q2B!sC,UfTO3pB1000f0!sC&1`Q2:Q2A!sL,YfX!sL/!sC$1`Q2;Q2@!sL,]f\!sL/!sC$1`Q2<Q2?!sL,af`!sL/!sC$1`Q2=Q2>!sL,efd!sL/!sC'1`Q2EQ2H!sL&ifh!uQ%!s:$1`Q2FQ2G!sC&mfl!sC%FQ2Gg00>jS2Y!#F$+pfoO2S2ZQ1c!#D,&spfpO2!#7C%!sN$2ZQ!#HW'S!sC%S2[!sF1!#GZ&Y!sF'\!sF1!#F]&_!sF']!sF1}!#7f%0!sF'^!sF/!#<k'1Q2T!sH'_!sh0!~6+!u>&3PGE!sP'`!sP1U!sp&V!sF'a!t:1!#Nr/D!sK'b!sK2!#N^-F!sK'cg00?ES2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2g00?aS2m!#7=%Q1!#>aO!s%D!#3I1h!#3AD!s$;S2n!#94-!tt$!s5'!t~|!s%/g!trE!s$D2S2!{X$pp-0!s%2!#8N&!s%:2Qg00@nS2qg00AZS2rg00BFS2sQ1Gg00BoS2t!s1%CXS2uQ!s%'g00D7S2vO!vb$wO1S2xO1S2yO2S2zQ!sf$Q!sa$Q2xO2S2{!s:1wO2S2|!s:1uQ!sv$2S2}!s9'vO2S2~!#7H&g00DVS30O2S31Q2QQ2qQ31Q2WQ2q!#7z$g00EBS32!s7$g00EbS33Q1GQ!s+-g00F@S34Q1Gf8O2S35f4g00F^S36Q1GO1O4f2!sW'!sL$:O2S37f6Q!sG+O4f1!sz/!sO&9O2S38f5!sO,f3!sA&7O2S39O4O4g00G<S3:!sH$g00GZS3;g00H>S3<!s;'HiS3=g00IHS3>Q3>g00IhS3?g00JHS3@Q!sQ&Q3=Q!sG$Q!sB%lS3A!sB:KPS3B!uv%L;S3C!w#$n!}b$L^S3Dg00MES3E!y1$=!#W<$3FO2S3G!u'$MhS3HO7g00NHS3I!t47f<O6S3J!sK%lS3KQ3>O1Q3;!sS7Q!tx9Q!ts'PUS3L!vz$!ta%eO2S3MQ!u/%1EO2S3NO3Q3DQ3GO4Q3HO7Q!t@^Q!t;0IO2S3O!t;'CO2S3P!t;S!wk8Q!vX:=O6S3Q!tpNNO2S3R!tp'AO2S3SO3S3T!ts0!tus>O6S3U!tuB!to%!{X$V!t\$!tr%tO2S3W!tgbg00P1S3X!xNb6O2S3Y!th';O2S3ZO3S3[!t~-iO2S3\!x\+!t&@!sX%jO2S3]!si$Y!s^&S3^O7S3_!w-R?O6S3`!s[R@O6!tuB[!y32!y7_!t7@G!t7$!w2%OO2S3a!vfIaQ3Dg00ONS3b!wu-!#^t%2S3cQ!wo%d!y^M!y'L5O2S3e!s4'!#U2%2O3S3f!uE$[!xB+g!tC,!zHW!su%!u9'!x=;AO6O7O8!s$1g00Q8!sU,?O2S3hg00QZf0f2g00RLg00RfS3ig00SFS3jO2Q24Q!s6%ff0f2O2Q3jO3dg00TR!ub$Hf1O3O4S3ki204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6i274__x5!s4$7i284__x6!s4$8i294__x7!s4$9i2:4__x8!s4$:i2;4__x9!s4$;i2<5__x10!s5$<i2=4__p!t[%=i2>4__p!t[%>i2?4__p!t[%?i2@4__p!t[%@i2A4__p!t[%Ai2B4__p!t[%B!#B1S!#Fi$2nf8O2f:!#E%%2f7Q1EO2f9!s7/C!sH'`f>!s<,AO2f;!#Ks%f@Q11f;Q!#pX&!#Y&+f8!#4e%l!#X~,f8!s^'BQ1`fCQ11Q3lf=O!#\#%!tk%f>f?!sX$f?Q1b!so&!sE%!tR%!#AM$mQ12f:!t4&nO!#ly,8!#@w$oQ1b!sG&O2fGO2!#O<$!s+P123!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#Od'rO2Q1lQ1oQ1sQ1wQ2op,2lo!#Ic+p,1c!#Lo&!#MD&!#eF$p,1t!sk%qfrf1f;fDf[f_fcfgfoOHi2C7__arith!{y$Ci2D2H8!s2$DQ2YQ2[Q2lQ!#Lz+2p!yF0!#F<%Q!#F3%!#E+54O2S3pf2!#E+,1!sA&3O2S3qO4Q!#D}%!#5Z;!#4T\!#5w$!s+%c!#;/&LO2S3rO3g00VCS3s!sD$!#<='PO2S3tO3O3S3u!#8FH!t-%u!sh'RO2S3v!#BO%e!#89'S3w!#6w+wO8Q3hQ3k!#4Y$!#4M$!#4D$!#4<$!#44$!#4+$!#3|$!w?0!{5+0f1O2S3x!#xj$f2!uU$Q1Mf3Q!#wY%3y!|''Q3y!tl$f0O!#ut/1f!sN$z!sj&3!sj+4!sj+{!sj,{!sj%1O2!|C-!{q8f0!zW%1t!z<$mO5!y{%!yu-\Q2k!yu:!yr:!yQ$2O2f1Q3qO4S3|!yV~!yV%!yP+VO2S3}O3!y,O!sc+XO2S3~!y,540!y,+40!y,O!x|3!xs$f2!tu$!#5f'2!tG$!x`0!xW$f3!sN13!sN%!xD@!x>$!x:%lO4!x:4]Q2j!x:K!w{~!w{3ZO2S41!w{Z^O2S42!w{63!w{,3!w{hZ!w{1^!w{;Z!w{1^!w{Nk!w{6^Q2i!w{0!#>lJ!#Wh$2r!#XU3!s%8yO1S44O1S45O1S46O1O1S47O1S48O1S49O1S4:O2S4;!sw048O2S4<!s:14O2S4=!s:'|Q2~O3S4>O3O3S4?O3Q30O2S4@!tr<4:O1S4AO2S4B!t%19O2S4C!s:'z!t2-}O3S4DO3S4EO3!t2+F!t23!sw+!sl+4=Q!s^%G!s^-H!s^4!un'!uc,{Q4>O3S4IO3S4J!sa+K!sa&!s/+!tJ>!uL&5O2S4L!tU&M!tU-N!sr'!s/+@!s/4!sJ5!tP4!uE+!v-+4@!#]p-!s$?!#>z8p!#]\+!#>v$f6Q38!#]R69f5Q35!#]C$!#]x+!#3eC!#O~V!~z%OQ3Z!~o&!#N&$JO2S4O!#3e'!t$\4O!#N|,eO1O2S4PO3S4Q!#5,,OQ3SO3S4R!t>`!#QU$!#5<'|O2S4!s}$Tg00VfS4UQ!uHE!#O_8;O6S4V!#6dJYO3S4WQ3DQ4Q!#U//!#U1y!#X-$!uQ'S4XQ3J!t9z!vy%!$%s&S4Y!#We/S4ZQ3Q!tI]!#\2\R!#W'$4!#YE$!#[iI!vV%!z3'S4\O7S4]Q3U!u8F!#=`bRQ!#=URRQ!#=J7^!ty~!ty'!#DMRRQ!#DB7_!#[_`!tb$4!#[9'4`!suaR!tn0S4a!vgw!zO&O!v\H4R!zO0!zD/!x2\4T!tIIW!wt2!#]|2!#OAT!s+$!#[y$!#[q$!#[i$:!s+$;!s+$=!s+$>!s+$?!s+$@!#ZvK!$7:%f5!#X^$4bf7!#YE&Q!#Xx$5Q1A!#YZ'{Q1bf2Q1|O2!sO&f9!#Eo&f3O2Q3mO!$75'!t+'jf6O2S4cf;O!$<A1f8O2S4df=O!#[J07!t\$!#[G-7O2O2S4e!#[$$!sN'4f5O2S4fQ!#[~$ZO2S4g!#G%'8!#Hr%h!$J[$S4i!s`,5!tb%jQ12f9!#N|$4k!s`+9!#NQ$4l!$Ic$S4m!s?&6f7O2S4nQ3nO2S4oQ11f;!s:%p!t',<!u5$!uL%!s7$=!#^<$<O!#Sb/9f:O2S4qQ1bf;!vr$!sW+;f<O2S4rf9!#I6/!#\t~!#\t-!#\n5f0Q1qQ1uQ1xQ1~p,1S!$B9&c!#\=-1np,2UBfqfrfW!#\=%kflfofpfuOF!#K&3_Q2h!#K&8!zu?!#F[;!#GP'CQ4?!#Ds&0O2S4s!#Ih<A!#<s$tQ4E!sU+u!t24tQ4G!sE+v!tQIJ!tQ0w!#G#&w!t'7M!sN+x!sN'!s/+s!s/4!sJ5!t+4!ts+!uC+4s!#HH`!#Y\,!|L$yf4Q39!$#=-!#H_%9!#H_9!sE&!#Hd~!#Hd-!#9,%cO!#F+A!#EfH!#HN$\O2O3S4z!t$$T!t$`b!tr$OQ4SO3Q4U!twb!#Ds$4P!#:GHQ!sS$z!#:G+!#G~^4\Q4V!#GQx!#GA%V!uL+!#Ha]_!#G|H!#CobY!#EjSY!#Ej8{!ty~!ty'!#EjRY!#Ej8|!tyDg!#E=`Y!#E=1}!v:x[!#Dh/!sSB!$,g$Y!#E=n!~`+S4~!#4EI4S!wU4!#EK~!#EK9!#EBO4!#AU$!#DP,2f2f6O2S50!sF&!#EH17!#EH$!s:&4dQ!#Et$50!#EC65O2S51!#yw%!#EC-7!#Ba$!#E@/6!#E@,4cO2f>!#C$'!#E,$7!#e,07!#e,$!$h\-!#Ds$8!#jR08!#jR$!$gR%1Q4n!#E-%!#{H%1f:!#Gg$!tW';!#HO$5!tq&!#Dv&!#{{,!t;%q!#Gl$!sZ'|!#|j$!#DR~!#DRF!#DL,!#D2'!#DR$!#DM02A!#DI:E!#DI3`Q2g!#hMW!#DO<g00WM!s-%X6!s-&W!#Y|%Q4;O3!#dS24L!#D\&{Q2}O3O3S5!#AY'0O2S5!$Sb$qQ!s/>!tU,!#h{17O2S55!t94zQ!$Ca+!t4&6!sq<!sf/4>O3S57!s^-8!tZ'!s/+6!#D1:!#eCC!s+%8f:!#}F,!$D%?!s+%5f7!sW-!$D11!sO/7!t$0!s2-!#f3{C!w5$2O2Q3D!$6P,7O1O2S59!#Cc_cg00Y5!#7N%59!#f=+3F!t,%:!#<g,!u3]5!u3%5:!srCJ!t4YY!#>l+!u;,=!u;&O3S5;!#;sG5;!sn$]!#EF1!#EH\X!#dP^4Z!#b|H!sd:]Q3`!sdE!#b1D!#`XD!#`'D!#_V-!#?]84~Q4}!#>S4!#>Qu<!#>W5B!#\|O!$8t'!#\L&Q2!$'Z$Q3m!$mv'25f8!sC$f!$ku%f3Q12f7f9O2S5!#<+%5<!$m21Q1`Q4c!#>>&4d!#>#$`Q4ef@O2Q4iQ4mQ4oQ!#Zf'3o!$:D%f;!$95$!#<J~!#<J1!$7l;!#Y|-26!$ox$!$po$!$p6-!#<b03PGE!$^p+fqfrfS!#<m0!#Z65aQ2f!#<kN!#:='5!#9q$!#:N3!#:|-}!#:@'!sM<4=!sM/S5=!#:^&=!t9-7!sC&>!sC'>!sv@~!sv-?!sY'?!#;VT4yO4S5@f!$3>05O2S5A!#W{Q!#80D1nO2S5BQ3!#tJ-5C!#Md_!su&!#LV+!#SVX^!#x6:8O6!s|]!sy99O6S5D!s[<!srP:O6S5E!#u~^!$N'%5F!vf$!wn%mO2!#;QHB!#OP05GO7O7Q4V!#;UF!$2z,!sH;0!#So`fQ3DQ5F!y1K!#A:@!#QO/!#R~f!#A'$U!w1J!sU&V!#Cg%!#S$<!#;Sc!#;;U1Q1n!#3;$HQ5HQ1`Q51!#:w0`f;!#O\&b!yv$Q5HO2!#m^1!#Q\$6!#Q\06!#Q\:7!#Q\07!#Q\43l!#;;$9!#QU,3o!$pV-!#;S~!#;;;pQ1lQ1kQ1x!$KS<fqfrf<fHf[!#:y,B!#:y3bQ2e!#:y5!wj7G!#9O54E!#99%I!#9c1g00U1!s-&Z!se$PO2Q55O3!#mP,5J!sy7I!sC&!$6u,4M!s:&L!sW'!s/+K!s/3!#o:146O2Q4D!tA+M!sV'M!sh4>!sA4M!sA4!sJGK!sJ=!t|4!uH?!sw+!vE+I!sA-!#nzH!s$CS5N!#=r1!#=b,!#=X$9O4O4S5O!#=VB!#<vD5G!#K+Z\Q5DO7S5P!#<7Z!#5p>!#ju%M!#6EHM!sS$!$hp+S5Q!tc[_Q5EO7S5R!#:fC!#itC!#hCE!$U4hYQ3rO3Q!$T|%MQ!$Tq%5S!v\I!#SC$SQ!$Tf65T!u:D!#jWC!#j&~!#@5,U!#APJPO3S5!$oF$!#j;L!#ifB!sw&!#i[>O!#R4l!#=e&!#8g=5H!#=Y%3!#Pj'9O2S5W!#hC1!$c_$f9!$c1%S5X!#Q+%<O2S5Y!#=4+!$-7&4h!$,K%5Z!sC'nQ!$,r&4l!%Ni$S5[!#=2&m!$YQ%:!$YQ'=!$YQ&5\!#>$&Q5\!$YQ$!$/n$5]!#=m%5!s4$^Q11f<!u6%_!#ha+=!#kn$!tw$!#kn&<!$et$=!#?@-rf=O2S5a!s],C!#i+&!#>eU!#>wZ9!#>}-!#S-%x!$cD0!#Rr+!#>y$!#>o,!#Rl&mfofpftOD!#>u3cQ2d!#>uK!#9Y,!#9<E!#8rC!#9^E!#8uC!#7ZD!#7;~!#7;+!#5I~!#5IC!#4tLNO3S5b!#4trb!#4t~!#4tU!#4q$!#J/&nf6O2Q5WQ5XQ5YQ5ZQ5[Q5]Q5^Q!~v%!~e/E!~e/!~[/E!~[~!~[W!$nq3!~m%!~[<s!~[3!$bU-!$bL3!#[3$Q!%3}+Y\!xo7O5!xC;Q2df0!t?/!#oW$!s$1!%C#%pfoO3ei2E4F_c!x}%Ei2F4F_c!$x'$Ff1f0O2n200100001012!s/$0!$xY$Di2G3_H!sS%G!sS'11!sS;H4F_s!t7%Hi2I4F_s!sb%I!t7EJ3_H!s3%J!t7EK4F_n!t7%K!t%+!sT<L4F_n!tW%L!sTEM2_H!s2$M!tVC!tvEN4F_sh!s4$N!sTEO6F_slot!s6$O!sVEP5F_res!s5$P!sUEQ3F_c!s3$Q!u|ER3F_!tW%R!t$ES4F_lo!s4$S!t%=i2T3KF'!zu$TpB!sg&!s+>i2U1k!s|$Ui2V1A!s1$V!sN5o").
Qed.

Lemma KG_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= AB \/ (AB + 16 <= A /\ A + k <= UB - 16) \/ UB + n <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof.   (* r2 speed (   ): kind with only the band disjunctions this lemma's window needs *)
  intros. pose proof KF as KF'. unfold kfactsG in KF'. unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF'.
  destruct KF' as (F_lo & (_ & _ & F_t) & F_c & F_res & F_slot & F_sh & (_ & F_n1 & F_n2 & _ & F_s1 & F_s2) & (_ & F_c1 & F_c2)).
  cbn [disjoint_from]. repeat (split; [lia|]); first [lia | exact I].
Qed.

Lemma KG_obj : forall A k, (((addr! AIMG_HI) <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  disjoint_from (Wn sp t c AB UB PGE n nodes store) A k.
Proof.   (* r2 speed (   ): kind with only the band disjunctions this lemma's window needs *)
  intros. pose proof KF as KF'. unfold kfactsG in KF'. unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF'.
  destruct KF' as (F_lo & (_ & _ & F_t) & F_c & F_res & F_slot & F_sh & (_ & F_n1 & F_n2 & _ & F_s1 & F_s2) & (_ & F_c1 & F_c2)).
  cbn [disjoint_from]. repeat (split; [lia|]); first [lia | exact I].
Qed.
End KindsG.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aheap_pres_prim : forall (CI : list (Z * Z)) sp t c AB S UB PGE n nodes store res ctx lo grz ssz (LB : list ablock) m m',
  kfactsG sp t c AB S UB PGE n nodes store res ctx lo grz ssz ->
  Forall (fun iv => AddrA.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI ->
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
Hypothesis CI_OK : Forall (fun iv => AddrA.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrA.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.   (* the tier's CI_OK (                                ,                  ) *)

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
  destruct THR as (T0 & T40 & CACHES & CSTATS & STATS0 & UNW & TFS & TSH).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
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
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, ATP, GOT_PGSZ, GOT_CFLAGS; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  assert (INST' : ainstance L (st_fast st c n cnt) m').
  { eapply ainstance_frame; [exact MUn | exact WM | exact INST | exact E3 | exact E4 | | |]; apply Kimg; clear; unfold AINSTANCE, AIMG_HI; lia. }
  assert (THR' : athread L (st_fast st c n cnt) X' m').
  { unfold athread. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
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
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARepFrame.u32arr_frame; [| exact MUn | exact WM |].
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
    - exact UW'.
    - destruct TFS as (fs & TF1 & TF2). exists fs. split; [| exact TF2]. eapply cells_frame; [exact TF1 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear -C16; lia.
    - eapply wr_at_transport; [exact TSH | exact WM]. }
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
              repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ; lia | match goal with |- disjoint_from _ ?A _ => let v := eval vm_compute in A in change A with v end; apply Klow; clear; lia] |]); apply Forall_nil].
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
                    /\ (addr! (shad AIMG_HI)) <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296).   (* [comment removed for export] *)
      { split; [| rewrite shad_div, shlen_div; unfold ASHOFF; clear -FKO FKi FKs; Z.div_mod_to_equations; lia].
        pose proof D_f_res as DF. unbox DF. destruct DF as [D|D].
        - left. rewrite GR7, shlen_div, (shad_div (al_fake L)), (shad_div AB). clear -D RSP G1 GR3. Z.div_mod_to_equations. lia.
        - right. eapply Z.le_trans; [exact PGB|]. apply shad_mono. clear -D RSP G2. lia. }
      destruct SHF as (SHF1 & SHF2 & SHF3).
      (* r2 speed (   ): the 11-15 do-10 closing as one sentence per element (same tactic) *)
      do 10 (apply Forall_cons; [shelve|]). apply Forall_nil. Unshelve.
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
      + cbn [fst snd];
        clear -CEIL LO TL1 TL2 C16 G1 G2 RSP RES EUB RZR N GR8 GR7 GR3 GR11 PGB GR10 GR9 DL1 DL2 DL4 DL5 FKO DTO D1 D2 D3 D4 D_t_f D_f_res D_n_f D_s_f SHF1 SHF2 SHF3 UBN TBND TIMG NBND DL3 SBND DL6 RHI FKi FKs DTs DTi;
        (* [comment removed for export] *)
        first [ lazymatch goal with
                | |- context [al_t _] => unbox D_t_f; clear D_f_res D_n_f D_s_f D2 D3 D4
                | |- context [al_nodes _] => unbox D_n_f; clear D_t_f D_f_res D_s_f D1 D2 D4
                | |- context [al_store _] => unbox D_s_f; clear D_t_f D_f_res D_n_f D1 D2 D3
                | |- _ => unbox D_f_res; clear D_t_f D_n_f D_s_f D1 D3 D4
                end; unfold AIMG_HI in *; repeat (split; [lia|]); lia
              | unbox D_t_f; unbox D_f_res; unbox D_n_f; unbox D_s_f; unfold AIMG_HI in *; repeat (split; [lia|]); lia ].
    - intros cls FA sz. cbn. split; [intros [E|Hin]; [discriminate| exact Hin] | intros Hin; right; exact Hin]. }
  (* [comment removed for export] *)
  assert (PSP : PG + room <= shad ATOP).
  { eapply Z.le_trans; [exact PGB|]. apply shad_mono. unfold AMALLOC_STACK, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *. clear -G2 SP2. lia. }
  split; [apply fp_le_refl|].
  do 15 eexists. exists m'. split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split.
  { eapply (aheap_pres_prim CI); [exact KF | (eapply Forall_impl; [| exact CI_OK]; intros iv (H1 & H2 & H3 & _); exact (conj H1 (conj H2 H3))) | exact MUn | exact WM | exact HBK | exact HFS | exact PSP]. }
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
