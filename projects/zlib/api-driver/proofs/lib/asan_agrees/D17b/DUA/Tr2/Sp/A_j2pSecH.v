(* The asan instance's literal cells at main's entry (ASec.asec_inst at jL): the pointer-array cell, one state byte, two junk
   blocks, three zero bytes and a last junk block, each read from the start-up facts or the image, addresses by name. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep ASec AHeapP ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pFldC A_j2pShd A_j2pImg A_j2pKb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pSym A_j2pRep1 A_j2pRep2 A_j2pRep4 A_j2pRep5 A_j2pLay.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pSecH () := KReplay.lz_vm "##Z8C47Corelib4Init5Logic8eq_ind_rI!sD+7Numbers7BinNums1Z00K!sb19Datatypes3nat02!sEA1I!tH73and00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC<!skT4D17b3DUA3Tr25AsanW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3addK!vH?2!sD=8positive!sKI1!sKG3!w@<4list02I!v~Y5Cells4cell00K!sje1C45stdpp9bitvector;definitions7Z_to_bv!vy>N02!w\=mul!v#B!zB92ex00I!ti@2bv!uxh4!zckRep7junk_at!zH@1K!}+<1!tZc2Sp8A_j2pSym>!}<'_conv8C:!t%Y2AS:MainExport2zvK!soh4zexp01!sso4!sso2!wQmtk6j_find!tni5mfact!y]:2eq!|a4!}%-bool!#9'=!sF%!}I;q00C4!~H&5Lists4List7existsbI!uTo0!zmi9!st$_eqb!sv^=MainFactsAsan>!sH$mem_facts!wL:x!~&h7!yW$Kb8j_k!~%$!w`84True!xD4!sB/1C!#5~^8!#3L$wf!yn<3nat!#>q[!t3%:!t3%sizeC!t5;6length!t6`;!t6%bytes!whn9k!sx$_ok!vC<:comparison!}9>!sL/2!sLH3!#Dn76!#Dn$!yG85False00!s_89!sC$_ind!#=m;2le!sB<6of_nat!#>Q<pow!#4N<list!#=lg5!to=to!to$!xjm6!xj%!vl,!#5s$7ListDef6repe!t?h!#9F$Img;j_img!#H2h!s~0m!s}$overs!|tZ7InitMem:rw!|s%_b!#;=o3!#8gh8!#8g$ok!u]b?!#BC'recastC4ELinuxProcessSemantics?!s<2>Riscv!sE+@word_to_le!#4Ik9!xD$Exit;ro_!#NQ'!#=X6forallb!{zoimg_wr!{z;3seqK!#IUC!#KcAD!#Kc%_obligation_1!vWlBase2jV!tQA;bv_unsigned!xiK3Run5en_sp!tzp6jV_239!#L<h5ABase4al_VK!swn7alayout!#ASd!#N3&Sec9asec_inst!xjrL".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSECH.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).

  Lemma jh_asec_inst : ASec.asec_inst (jL (bv_unsigned (en_sp en)) V U) m.
  Proof using J.
    ltac2:(KReplay.run1z (kr_t_A_j2pSecH ()) [] "##k~p%1p%2p'2g0000g000NS10p,1Vg000lS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Hg001KS12O1O1O1S13!s/%!s3%4!s3,!s9'5!s93!sI56!sIC!s$~!s$~!s$~!s$vS17O1S18Q10g001jS19g002ES1:g003JS1;p,1mg004[S1<g0058S1=g005VS1>Q!s%$g006;S1?Q1?Q!s:'!s2'?!s/7>Q1?g006`S1@!th=A!s95BQ1=!t1-!st+!sl$S1CO1S1D!sW+2S1Eg007ES1Fg007eS1Gg008iS1Hg009mS1Ig00:SS1J!s|1>!s|,O1S1KO1S1LO1S1MO1S1NO1S1Og00;1S1P!ta4!s%%!sK$Q!sf%R!u8,Sf0O2O2O1g00;NS1TQ1GO1O3O4Q!wA$;ng00<HQ1JQ!tE%UO1S1VQ1VQ1:Q!wT%Q1<Q!v%&Q!u]%WQ1FQ!uS$<kS1Xf0O1Q!t%-i203srtpB0120S1YO2S1Z!t>%=oS1[!s{2!v{/K!wG-2S1\!sG$!u|$]O3S1^Q19Q!sg@!wU$S1_!sj,`!sJ$RO1S1aO3S1b!sj$!uS6?!sm-_!tV1c!ug%Q1XQ1IQ1Ug00?BS1dO2S1eO1S1f!sG'!s//!v0'S1gO3O3S1hO4S1i!u7>!u@/C!tQ-!tW+j!sV$!y2$kO3S1lO2S1mO2S1nO2S1oO2S1pO2i211z!wF$1g00?`S1q!ui/E!ts'H!uE$OQ1PQ1SQ18O2S1rO2!x=1Q1pg00@;Q!}S+AVS1s!#?9%B_S1t!wM4!}8+!|d4O1S1uO2!tS$!sj'ClQ1tQ1S!ze$E9Q17!ud%vO2Q1rg00FFS1wp,2enp,3inpp,1wp,1Vp,1mp,2mop,1Jg00GYQ1uQ14Q1vO3S1xg00HgS1yg00IAS1zg00IaS1{O2S1|g00JAS1}Q!s>$J[S1~g00K7S20g00LES21Q1x!tb$MUS22O3Q1{O3dO9Q1yQ10Q1EO2!s1'rO2O9Q1qQ1ZQ1og00NmS23!|V$YQ1eg00OGS24!u:CQ1WQ1gQ1qg00P[S25Q25g00Q7S26Q26O4S27g00QSS28Q1gO1eQ!uT$RYS29Q11Q12O1O2Q1}Q29g00S8S2:!sO$g00T@S2;Q!w8$T`S2<!s>$S2=O2S2>O3dQ1|Q!v,'UiS2?Q1WQ2=O2!un%Q1}g00W>S2@g00WdS2Ag00XJS2BO3g00Y0Q2@Q2A!s+$@p-0f0g00YLS2CQ25Q2Ci221cn0112200030!s#$i231e!zi$3Q26Q2Bf0O6Q2Cg00YiQ2Cf0O2i241HpB2124i251x!sU$5S2Dg00ZHS2EQ1dQ1WO2dQ2DQ2E!|i$Wg00ZdS2FQ2>O1O2g00[D!zg'@O1O1!s3$N!z%$2GO2dO>O4!x1$^Q1nQ23g00[aQ1VO1S2HQ2H!|Q/\!#5Y'\AS2Ig00]ES2JQ1]O1S2Kf0O2!#5i062bs!u-$6g00]eS2L!sk$6O2S2MQ!y0G!tA&Q2IQ2KQ!sf%!x>$Q2MO2O2!t@/S2N!u@$}Q29Q16Q2KO3Q25Q1yQ29Q2KO2!yd$Q28Q2N!y\%!sP%!yR'Q2:!s@$!t0'<!s4$S2OO2S2P!yC/Q2?!tX$O!y>+!wJ&dQ1\!wY1\Q2FQ2P!z`$!w81bQ1mQ23Q!w-4`!uk-JQ1aO1!vy3!vs+_7!|}$e!#ECR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%w7!#=e4!#=m'2Q!sC=!s$~!s$~!s$~!s$~!s$~!s$dS2RO3S2Sg00_V!#;9D!#8L-!#9~$SO2!s'%!#;1,T!#:&+1~Q20g00`n!sc$<Q1`Q2F!#:c,TO1S2UO2S2V!#>7$WO2Q!#Cb+!#A9-bFQ1;!sg$U!sE,!#<B&2RQ2R!#<B/RO2S2X!#<E+TO1eQ2X!#<=,TO1Q2V!#;h0`!#;h+2W!#;[%?!#;[%iQ1lQ!#FvGcPQ1tQ1cO1Q13!s1$d!v9%Y!v92Q21Q2YO1!ui-O9g00d^!#<`$!t$$Q2YO4g00em!#<u'c!wO,13g00g<!t7$!#J[$dO2O2S2Z!w\1[Q1hg00hD!sh'2Zf0!v~/i]!v7$9g00j9!wr$cQ2Ff0O1O2O1i271ipB0127g00kKQ12!x5'ZO2O!u5,5Q1q!wM$9!s+,25O2S2\O2Q26!sE&2\Q26Q27O4!wf%1h!#A,&H!uR$Vg00kgQ1UQ1dg00lJ!s1%O2O3S2]!sI%Q!s/0TQ1VO1O3!s$$!#Am$HQ2<!t$$!z&$[O1!yJ$y!xo'[!uQ$9!#FH$!#@}7j!#@}0kO1S2^!#A$8Q2L!sV$!ua$_!#DpG!t+/^!sf&!vr&_!#Dp4`!#Dp,5Q2^!{T0^!#Dp-`!#Dp,5!#Dp/`!#Dp/`O1S2aO2S2b!#Dp3jQ2a!#Dp5j!#Dp0j!~+$b!#Dp0!s$,g00m=S2cg00nMQ1Og00o7!v6$!~K%dp,1VQ2QO3g00oiQ!s7%O2O6!#Uk1!#S$8g011=g012NQ2c!sc+Q1{p,1UO3Q2Q!vd%!#SF3O2eg013dg0159!s_&!sZ%p,1mO2eo").
Qed.
End JSECH.
