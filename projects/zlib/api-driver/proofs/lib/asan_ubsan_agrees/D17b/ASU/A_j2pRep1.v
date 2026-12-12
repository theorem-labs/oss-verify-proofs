From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pRep1 () := KReplay.lz_vm "##SwC47Corelib4Init5Logic8eq_ind_rI!sD+7Numbers7BinNums1Z00K!sb19Datatypes3nat02!sEA1I!tH73and00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC<!sqZ4D17b4DUAU3Tr25AsanW4AImg5asegsK!v8?2!sD=8positive!sKI1!sKG3!w0<4list02I!vn_5Cells4cell00K!spk1C45stdpp9bitvector;definitions7Z_to_bv!w,>N!yx>!un%1C56Stdlib6ZArith6BinInt1Z3pow!uAl3!spl4!spl2!z^@1!{|p5ABase5ATP88!t#v4ATSD!x8=mulC:!tC_3ASU9A_j2pBase2jV!t:=addK!#4d;1!tUe7!tU$Kb8j_kcells!#5z74True!#6|3!sB/1C!y^e8!tO$_wf!t682eq!#7h3!#8/10I!s_;0!tmf:!tm%sizeC!tU;6lengthI!#3p?2bv!t_h;!t_%bytes!v7<4bool!#<#=!sF%!y`n9k!t_$_ok!tb<:comparison!th>!sL/2!sLH3!#?A76!#?A$!y285False00!s_89!sC$_ind!}V<2le!sB<6of_nat!vxe8!vx$Sym>!#?I&_conv8!t$a2AS:MainExport2zvK!sun4zexp01!syu4!syu2!whltk6j_find!tso5mfact01C4!y~&5Lists4List7existsbI!t>u0!yto9!sz$_eqb!w2e=MainFactsAsan>!sO$mem_facts!|{|!z6v3!#?'n6jV_241!syu0!#B>val_VK!s~u7alayout!#EDw6al_ctx!v,zt!#PDqRep7arep_rt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition jst (L : ABase.alayout) : astate := ainit (ABase.al_space_beg L) (ABase.al_ptr_array L).

Section JR1.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  Ltac jsymcs :=
    lazymatch goal with
    | |- rw_cells _ _ _ [_] => jsym1 en inp w V m mo J
    | |- rw_cells _ _ ?A (?c :: _) => apply rw_cells_cons2; [ jsym1 en inp w V m mo J | jsymcs ]
    end.
  Ltac jany :=
    lazymatch goal with
    | |- rw_cells _ _ ?A ?cs =>
        lazymatch constr:((A, cs)) with
        | context [V _] => jsymcs
        | _ => jauto en inp w V m mo J
        end
    | |- _ => jauto en inp w V m mo J
    end.
  Ltac jL_unfold :=
    unfold L, ABase.al_ctx, ABase.al_t, ABase.al_space_beg, ABase.al_ptr_array, ABase.al_fake, ABase.al_nodes,
      ABase.al_store, jL; cbn [ABase.al_V]; rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
      ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]).

  Lemma j_arep_rt : ARep.arep_rt L m.
  Proof using J U usp.
    ltac2:(KReplay.run1z (kr_t_A_j2pRep1 ()) [] "#$c%p%1p%2p%3p%4p%5p'2g0000S10g000NS11p,1Vg000lS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Kg001KS13O1O1S14O1S15O1S16O1!s$%S17!s1,8O1S19!s4':!s?,;!s1,<!s1'!s$KS1=!sKE!s$~!s$~!s$~!s$VS1>O1S1?Q11g001jS1@g002ES1Ag003PS1Bp,1mg004hS1Cg005FS1DQ!s%'g005kS1EQ!s%,D!s%:!sA%Eg006PS1F!tL%GO1S1H!tZ'IO1S1J!s4'K!u#9Lg0075S1Mg007US1Ng008_S1Og009iS1Pg00:OS1Q!tS7!tE&RO1S1SO1S1T!s7%UO1S1VQ1C!u,7!uQ/E!uE2!sJ-!t,,WO1S1X!s2%Y!u<7!s$/S1ZO2O1g00:mS1[Q1NO1O3S1\O4S1]Q1@Q1AQ!wM%!tn7!tw/!vP&S1^!t13_Q1MQ1NQ1OQ1PQ!u`3!u<2D!x94EQ!u>3S1`O1S1a!s<1O1O2O1!t:C!t7>!s;+!y&$S1b!t@/cO1S1dO1S1e!tE3S1f!tH\!s++bO1S1gO1S1h!t-3!t8/i!t8GD!uN:EQ1g!sw3jO1S1kO1S1l!s?-!t3C!sv%!s]$m!s]Q!t4-S1n!sX%!z6'!s$,S1oO4S1p!z@A!uI%!z-4q!tRC!wG2!s%/I!ss3r!s71!u#1S1sO4S1t!tu>!t'/!s;2!#3s'u!t22!s=&v!u>7!yY5j!sZ/w!ts7xO4S1y!tsA!v22!ta:z!ta7TO1O2S1{!tC1|O4S1}!v8DDQ!w%3S1~!|YI!{P5E!s/1GO1S20!t$-2!uK6!s$&!zy@E!tD:EQ!sxC!{A,S22O4S23!yBJ!t/%c!t$7S24!ty2g00;MS25!su'!#8Y$26!t,1WO1S2!#At&2!uh,g00;jS28Q!x1%!t$$28!|J=U!t+%9!s,%:O1S2;!xq$2<!sy-=4S2=!sk$QQ1SO1S2>!ss$F!v9%S2?!yD-2@!~V&2AO4S2B!vC2f!s|+>>S2C!{u1!s%}F!w6'D!wM7!sA%E!sA;!sI,F!yu0!u5/!vb$!sA::!sA4!wd-CQ!w2%!#682S2GO4S2H!y{;!#3D1!#:i42I!tZ61DQ!xP$1S2JO2S2K!u$4g00?HS2LO2S2MO1S2N!sm9!vz,X!tE-!#8S3S2OO4S2P!u=5!#4X1!uC+d!u@3O1S2QQ2@O4S2R!sn2i!#3f?!s%F!xdE!#7%12SO4S2T!w]>E!wc4!s5+!#>O/S2U!t81S2V!u]&W!#C6CEQ!sd'S2!wG+S2Y!sg&Z!tn=!sU/[!xJ'N!uX/\O4S2!#Da8w!s^%^!s^'?Q2@O3S2_O4S2`!sY2n!wc7E!s%N2F!v?1!s$3S2a!#8>2!zr%b!tn'b!#7^0cO3S2dO4S2e!x/A!#AA,S2f!|W:DO1S2g!y85hO4S2i!x1F1!{g/!s/+!yM-!#82'!s$@S2j!tp'=Q1PQ2>Q2L!#7@$k!wo,!s/&k!}V3lO4S2m!t|2Z!vp-K!uT1nO4S2o!uTD!s%%!#IO3S2pQ2cO4S2q!#@TC!s2+`O1S2!#?B,S2s!s/'t!~_c1!t=2!s%F2!#HI1!s$X!yJ2uO4S2v!v18EQ!ue,w!~>&x!ytGEQ2!#Fr21S2y!}Lc!t%&!#Nr4!s$7!u]2zO4S2{!u30g00?fS2|!te2g00A?S2}!sh3~O4S30!uu12}!sc5BWS31Q2Jg00C4S32p,3uspp,1V!#]\N>O1S33!uT;S34O1S35O3S36O2S37!#;G14!~cJ!w|1!s5820O1S38!tY;!s$1S39Q2\O4S3:!w23DCS3;Q37!t[$SO1S3<O2!sS$!tw-!sH,!tY2R!t41=O2!yd3!w;$f0O2S3>!x&23?O4O2!s$Wi201zpB0120Q10Q!#j,$Q33O1S3@Q11!u[$!#:P$!#Pw$!#O-$!#M?$}Q1@Q!#H|$!#Ee$!#B3$!#?z$!#?8$!#=f$!#<e$!#<&$!#;F$!#:q$!#8{$!#7x$!#6$$!#5V$!#4q$!}l%!}H%!{A%!z]63?!xz%!wV2!w/$>Q!wI;>Q!w$<Q1?O2S3A!w%3B!w%[!v|%g00D`S3C!vl~!vlf!v/83@O2S3D!}83S3EQ!w?:D!w?$S3F!|:&G!sF5=O2S3HQ3BO4S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cg00E;S3dp,2enp,3inpp,1wp,1Vp,1mp,2mop,1JQ1LQ1\Q3Cg00FNS3eQ3eg00FjS3fQ3fO4S3gg00GFS3hQ1\O1eg00HRS3ig00HlS3jQ17O2S3kg00IKS3lQ3jg00IeS3m!sW$g00K3S3ng00KSQ2>O1S3og00L6S3p!sH$S3qO2S3rO3dQ!s~$MES3sg00MeS3tO2S3uQ3lQ!s9$NES3vQ1LQ3qO2Q3t!sZ$lg00OYS3wg00P?S3xg00PeS3yO3g00QKQ3wQ3x!s+$wp-0f0g00QgS3zQ3eQ3zi211cn0112100030!s#$i221e!{R$2Q3fQ3yf0O6Q3zg00RDQ3zf0O2i231HpB2123i241x!sU$4S3{g00RcS3|Q2LQ1LO2dQ3{Q3|Q3;Q1Lg00S?S3}Q3rO1O2Q25Q!#Te%UO1O2S3~O2dO>Q3CQ1pQ3bQ!x4G_Q1oQ3CQ3!|C$!s+>3eO2S40O2S41O2S42O2S43O!u[%!sf$43!s2-!s>/1!s2-0!s2$gO4S44O4S45O4S46O4S47O4Q3hQ1oO1eQ3iQ3jQ1=O2!x0$jQ3m!s@$Q3nQ3oQ3p!s4$S48O2S49!x;$!xZ&Q3vQ1_Q48!xU,!va$2LQ1_!vp1_Q3}Q49!vk$!v[/tQ3a!v[HqQ1sQ3g!u,$s!u,$k!t}-s!t}0sO1S4:O2S4;!t}4qQ4:!t}6q!t}1q!t}$;!t}4yQ3`!t}HvQ1x!t}'x!t}4x!t}0xO1S4<O2S4=!t}4vQ4<!t}6v!t}1v!t}$=!t}4}Q3_!t}HzQ1|!t}'|!t}4|!t}0|O1S4>O2S4?!t}4zQ4>!t}6z!t}1z!t}$?!t}323Q3^!t}H~Q22Q4!{&$22!{&-!xb$@!u0,22!u0/22O1S4AO2S4B!u04~Q4A!u06~!u01~!u0$B!u04BQ3]!u0G24Q2AQ46!u0$A!u0-9!}4/2A!u,0AO1S4CO2S4D!u,324Q4C!u,524!u,024!u,$D!u,4HQ3\!w7HfQ2GQ47!u,$G!u,-;!u,0G!u,0GO1S4EO2S4F!w44fQ4E!w46f!w41f!u,$F!u,4PQ3[!w4HIQ2OQ45!u,$O!u,-8!u,0O!u,0OO1S4GO2S4H!w44IQ4G!w46I!w41I!u,$H!u,4RQ3Z!u,HQQ2@!}D&2@O1eS4I!u0'2Q13!t#%!u5+@!u50@O1S4JO2S4KO3dS4L!u81QQ4J!u86Q!u81Q!u8$KO1S4M!u;2TQ3Y!yIHiQ2S!u;'S!#3Y22S!u'0SO1S4NO2S4O!yA4iQ4N!yA6i!yA1i!u$$O!w:4WQ3X!w:HVQ2@Q4IQ!vO3V!vO9V!vO1VQ!vG4ZQ3W!tHHY!tH:Y!tH9Y!tH1Y!tH5]Q3V!tHH[Q2\!wi'\!y~$P!y~'6O2S4Q!ww-\!ww0\O1S4RO2S4S!y|$T!u11[Q4R!u16[!u11[!wz$!xj$U!u92`Q3U!u9H^Q2_!#8X&_!~@-4!|10_!u30_O1S4VO2S4W!~@4^Q4V!u06^!u01^!u0$W!z+4eQ3T!|'HnQ2d!#4G&d!u,-<!u,0d!u,0dO1S4XO2S4Y!|34nQ4X!|36n!|31n!u,$Y!u,4iQ3S!w4HfQ2h!yG'hO1eQ!y90h!t}0hO1S4ZO2S4[!w+4fQ4Z!w+6!#8M02!#8M$[!t}4mQ3R!t}HjQ2l!w+'l!w+-5!w+0l!u,0lO1S4\O2S4]!u,4jQ4\!u,6j!u,1j!u,$]!u,4oQ3Q!y3HZQ2n!w+'n!#683n!t}0nO1S4^O2S4_!y'4ZQ4^!y'6Z!y'1Z!t}$_!t}4qQ3P!w+HpQ2c!}9'c!y'$!#B`-c!t}0cO1S4`O2S4a!v|4pQ4`!v|6p!v|1p!t}$a!t}4vQ3O!t}HtQ2u!v|'u!v|4u!t}0uO1S4bO2S4c!t}4tQ4b!t}6t!t}1t!t}$c!t}4xQ3N!t}Hw!#8l9w!#8l8w!tM1w!#8l4{Q3M!tHHyQ2z!vG'z!vG4z!vG0zO1S4dO2S4e!vG4yQ4d!tx6y!tx1y!vG$e!vG330Q3L!t}H|Q2~!t}'~!t}4~!t}0~O1S4fO2S4g!t}4|Q4f!t}6|!t}1|!t}$g!t}4EQ3Kg00S_S4h!#e~+U9S4ip!$Nt$VHS4j!#ee6E!s21E!#gg0!s5'!#g\JO1S4kO2Q2}Q!tI+W[S4lQ4jQ2JO1S4mg00XnS4nQ33O1O2S4oO2Q3Dg00ZAS4p!w:Cg00[SS4qQ4kQ17Q4oO3S4r!vl+g00\gS4sg00]CS4tg00^WS4uQ4rO1g00_mS4vO3!w0%O9Q3iQ11Q2}O2!s1&3DO2O9!vu$:Q3J!xtG39Q2\Q4PQ!#?x139!#?x739!xD039Q!#?p23GQ3Ig00aL!#b'&!vl+bfS4wQ4oQ4jQ3<!v_%xO2Q3F!sJ&!w0$L!y9$2LQ!vnEQ4qQ4xQ16!s_+3S4y!u>,4sQ4tQ4uQ4yO1Q!vZ63F!vZ+2L!vZ$!zC+!ta+!u$+=!u$%zO2Q3H!sE+lQ4mQ4nQ1>!sE%{O2Q3A!u3Kz!xv${O3S4|!u-7|!u-:H!xb,AO2O9O4!s$WQ!#mO$3cO2S4}eQ4}eQ36g00d9!#s7+O2O6Q!#sH/34O3g00eL!sK2!#nE~!#nEf!#jW6g00f_S4~g00h7!u]0!{c$p,1UO3S50Q35O2O2S51!#u;6!#j~551!#o?:51!#o?=4~Q50Q3!#o,&!t80O2!s$W!$'r$!w^~!w^rg00iTS52p,1!~i$!w4I!sU&!w:<!sF+!w@5g00jn!t<9!v|E!s$7eg00lFp,1Lp,1mO2eo").
Qed.

  Lemma j_ainstance : ARep.ainstance L (jst L) m.
  Proof using J U usp.
    unfold ARep.ainstance, jst. cbn [a_nres a_nsec ainit]. jL_unfold.
    repeat (match goal with |- _ /\ _ => split end); jany.
  Qed.
End JR1.
