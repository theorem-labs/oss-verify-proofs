From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShz. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFake. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pPenv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pGsh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStack. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pAux. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pHeap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pDepScan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pDep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pMain () := KReplay.lz_vm "##h;K47Corelib4Init5Logic2ex01I!s@19Datatypes4list00I45stdpp9bitvector;definitions2bv00!t',7Numbers7BinNums1N02!sD=8positive!sKI3I!u;73and00!sA82eq!s@4!uV,3nat00C!sE;6lengthC56Stdlib6ZArith6BinInt1Z6to_nat!ur>Z02C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegs!w8G1K!y3A2I!uV_5Cells4cell00K!spk5!u&B1!x`,5Lists7ListDef6repeatC!{V@7Z_to_bv!xe@1K!zg<1C4!yf&!tK%4List=!tH%_!z0&!t%,Classes9MorphismsNReflexive_partial_app_m!sF&I!td?0!t#?:respectful!sM-Program6Basics4flip!sD=impl!|{<6option00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!u:A@r!v;,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#4e`3ASU8A_j2pDepA!#5a&_of_bytes!z,<:comparison!#:=-!sL>2!sLH3!#8}1!~8%6eq_ind!#9z75False!#:?94True!to4!sB/1!t?89!s{$_ind!#:=;2le!sa88!tz%_r!s`<3ad!s}=6of_nat!sc=pow!sC34Znat5Z2Nat2idI!#5W&9micromega:ZM!s1';!sY%!y?$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!xj5!#9k,uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#E_9q!#E_>bool!}}>!sF%1!tZA=!tZ0C!yQ<4find!|H3Peano2lt!tQ<!#:}&1!#Cw_3Mem3mrdC<!#Cqc3Tr25AsanW4AImg5asegs!tkd2wa!#3[73notC!#=oI>Riscv!sE+5wview!vwD!#Gp\6Common7RunDraw:atop_range!v,`8RunConst4ATOP!yf6;Zify!#;X%7rew_iff!#7T=!#6Q=max!t-B5mkrel!#6v8Nat2Z6inj_lt!smEapp!sK68ZifyInst@!#8M$_!#Lj$_eq!tB>9is_nonneg!uQ<8max_spec!#N}8or!#677!#8}:2!#5MC5Psatz06!sOK!#>S<3nat!sEC1!u2N1!#;1?3!sD@2!#;1E8!sJF6!sJF5!sJF3!#:@D2!#:@H!#:gI5!#E;jImg:j_img_none!u=E3!#P;@;bv_unsigned!#6zc;wa!ss,!ufd<!#G{&Scan;allz_pos_ok!t%e9!t%$Main:stage_scan!u$r3s3z!syr8s3z_byt!#8eaPropExec7seg_rom!#;]Y<find_s!#RU$C!#S:V<seg_writable!tTZ?!tO&!v6$_a!tWY9seg!#Nm$!#8V;4to_N!#;G<sub!sa=of_N!tfX8!tf$ase!#Z169nth_error!sD7@!sD+_!#[{&!#313!#<G-;!#>>%_rev!#c09x00!#C}i2Sp:A_mainStmt@A_READ_STAGE_LEN!t4x<!t4/".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition j2p_fp {rc : runConstT} (RNG : footprint) (usp : Z) (L : ABase.alayout) (argv envp : list (list byte))
    (top : word) (execfn : list byte) : Prop :=
  (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat)

  /\ rng RNG (usp - MainEntry.A_STKW) (ABase.al_top L - (usp - MainEntry.A_STKW))
  /\ rng RNG (usp - MainEntry.A_STKW) (usp + 8 * Z.of_nat (length argv) + 16 - (usp - MainEntry.A_STKW))
  /\ rng RNG (shadow_of (usp - MainEntry.A_STKW)) (shadow_of (ABase.al_top L) - shadow_of (usp - MainEntry.A_STKW))
  /\ rng RNG (shadow_of (usp - MainEntry.A_STKW)) (shadow_of (usp - 48) - shadow_of (usp - MainEntry.A_STKW))
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
  /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (ABase.al_t L) 4096 /\ rng RNG (ABase.al_ctx L) 65536
  /\ rng RNG (ABase.al_nodes L) 1048576 /\ rng RNG (ABase.al_store L) 8388608
  /\ rng RNG (ABase.al_space_beg L + K_SPACE_SIZE) K_SPACE_EXTRA
  /\ rng RNG (ABase.al_fake L) 11571200 /\ rng RNG (shad (ABase.al_fake L)) (shlen 11571200)
  /\ rng RNG (ALayout.al_dtls L) 4096
  /\ rng RNG (shad (ABase.al_space_beg L) - 4096) (shlen K_SPACE_SIZE + 4096)
  /\ rng RNG (str_base top argv envp execfn) (total_arg_bytes argv + 8)
  /\ CalleeF6a.win_shad_rng RNG (str_base top argv envp execfn) (total_arg_bytes argv + 8).

Lemma stage_scan : allz_pos 65536 AddrAU.d_read_stage = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Section JMAIN.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Hypothesis HSEC : SECRET = entry_secret en.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_amp_stage : (exists sj, length sj = Z.to_nat A_mainStmt.A_READ_STAGE_LEN
                                  /\ rw_cells psegs m A_mainStmt.A_READ_STAGE [CB (Z.to_nat A_mainStmt.A_READ_STAGE_LEN) sj]).
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_j2pMain ()) [] "#$+Vp%1p%2p%3p'2g0000g000JS1!s-$jS11g001MS12g001kS13Q!s%$g002PS14O1O1O1S15O1S16O1S17O1S18Q18g0035S19g003PS1:g003jS1;g004IS1<Q17f0O2S1=g004iS1>g005IS1?Q!t4'!s%C5!tM'@!s/%!s$1S1AO1S1BO1S1CO3g005gS1Dg0072S1Ep,1mQ!t;1g008BS1F!s7'FQ!s2,3!s2'F!s%73Q!v&'!s$KS1Gg008gS1Hg009GS1Ig00:QS1JQ1Cf0O2g00;[S1KQ1IO1O3O4O2i202sjpB0120g00<;Q17g00<ZQ16g00=@S1LO2S1MQ1CO3S1Ng00=^S1OQ1:Q1;Q!w<$Q1NO2S1P!sJ&QQ1DQ!v,'GQ1HQ1IQ!tS$!sO&RQ!tR+S1SO4g00>9!sn$!t5'TQ1Qg00>[S1Ug00?VS1VQ10!s[$p-0i212cspB1121S1W!tZ$VO1g00@4S1X!sP-!sA$!s4%O1S1Yg00@[p-0!s%%g00A9S1ZO4S1[O4S1\!u1,O2Q1UQ11Q12Q1@O1S1]O1S1^g00AWS1_Q!zW%`pB1000S1aQ1VQ1W!s5'b!tH$aO1S1cQ1X!sC%!tw'Q1\O4S1d!t<%O1!t8$0g00B9S1eO1Q1aQ1b!sq'f!u;'e!u;%g!sv$aQ1bQ1cQ1dO4S1hQ!zF$C8S1i!sR'Q1f!si'jQ!v4&!s=%Q1gQ1hO4S1kg00CeS1lQ1jQ!s4$D[S1m!sR0hQ1m!t>'d!s2$!uB%\Q!sO&!w1'[g00ER!s1$Zg00FC!yz$!s$%3Q1DO4Q1Eg00G4S1n!t1,EO2O8!yD%nQ1a!wC%O8!yR$n!t;$GO2Q1S!y`-P!y`&o!y`,Q1i!sD$!t^%!s-'i221l!y?$2S1pi231a!s4$3S1q!v2$IQ1p!v~$!s[$X!sf3Q1YQ1YO4S1rO4S1sQ1lQ1qQ1s!ur$!sc%r!u~-!s^-g00G`S1t!z>,!v#'H!sI&RQ1o!u,$;Q18Q1Ii242b!{=%4S1ui251n!s4$5S1v!tk$;Q1u!}0%!t|&8!tS$:Q18O1!u='O4S1wO4S1x!t|$vQ1x!tp$!sc%w!s2$!s^+!tW$t!s^&!tm%!}`%Pg00HO!s\$!t>%g00I!tH'P!#3X$6Q1N!s%$n!sx$NO2O:!wX'!s-,n!v3,!ws&2O:O;i265lemmapB0126Q1Tg00Ii!#3='NQ1:g00KFS1yg00KlS1zg00LRS1{O3g00M8S1|Q1yQ1z!s+$yp-0f0g00MTS1}g00N1Q1}i271cn0112700030!s#$i281e!tF$8g00NMQ1{!uE%!s]$iQ1}f0O2i291HpB2129i2:1x!sW$:S1~g00OHS20Q1L!z[$dg00OdS21!vM$CQ1;Q20g00PBS22Q1Gg00P_S23f0O1O2g00Q?!#8w&4O1O1!s3$@O1O2S24O2!t6$5Q21!{c$BQ1VQ20Q!sp$f0O2Q24O2i2;1z!sO$;Q1~!sF+Q1BO2S25!sJ$dQ23Q1C!x%$Q\!sp$Kg00R:S26!zi%26!sC$RfS27!#6A&SDS28!s3+bS29g00TFS2!#6c'U1S2;g00UPS2<Q2<g00V0S2=g00VPS2>Q1Vg00W;S2?!u8$LO2S2@g00W^S2AQ!s<&!tw$BO4g00XES2CO7g00XeQ!t6&Q2=O2S2Dg00YGf0f2g00Z9S2Eg00ZSS2Fg00[3S2GO2S2HQ1:Q!s9%Sf0f2O2Q2GO3dg00\!tR&f1O3O4S2Ii2<4__ff!xG$<i2=8__varmap!s8$=i2>5__wit!s5$>Q!xU&BO2f0i2?7__arith!sD$?O2O6!{u$TO6Q1;g00\^S2Jf0Q1PO2Q1|!y$$P!y$$Jf2f0!xL'f0!y?$TO6Q2Jf1Q1CO2!x`$`g00]6S2K!#;W$O2S2LQ1`Q19!}?$!sE$XS2Mg00^]S2Np,1mg00`5S2O!xr&23f3!yc%PO1S2QO3f0!|@$a9S2R!sm+aRS2SQ!sh%Q2Q!sH$bOS2T!#:y$2UO!sl$i2@1o!u'$@g00c1S2Vp,2rcO1Q19!v<$!#B>L!s%AF!#AB<F!s%L!#Al?S2W!sE?!s$Ig00dDS2X!u|&O2!}4$!s5'!v,~!v,&FQ!u<gO2O2S2Yg00eOS2ZQ2Jf3!zD$S2[g00f6S2\!y`&g00fRS2]!{n'S2^O2S2_g00foS2`!{J$VQ2JQ23Q2\g00gTS2af3!sf&Q2E!sF$!zU+b!{b$VQ!sy$!{z+:S2cQ1BO1S2dg00h6!}o$!t%$1VQ1>Q1Vf0!sP%!t7$cg00h[Q1BQ1B!t1&1BO2O<S2eO<f1O4S2fQ!tu$iHS2gf4O1!~+&23f4!tY%hg00im!uP,ig00jOS2j!{C$\!s?,k!#CC$Q2^Q1BO3O2!{d'B!#57%l!sG-LO3!v~%m!s5$V!#EE$!u@'HQ26g00jig00kUS2n!#6/$l>S2o!s1&gS2pQ!s%$g00mFS2q!w|'Q!sU$Q!sP$!sH$q!s<%!s6%qO2O3!~$$meO2Q1KQ26!#AT$!#8;'nQS2r!sS$!s+%!#8G$f2g00noS2sQ1Vf!u2$tO4f1!sF'O4Q!#8d+oMS2u!#7O+;Q2<!s%$=g0101!s?;US2v!sB:19S2w!sB7f4O6Q29!sA7Q!#9_%11]S2x!vw$3!~`,S2yO2S2zg012@Q2BO4Q2CO7O7Q!tS9!t3@Q2BQ2AQ2@!sl&Q!t{:5O6!t1%TQ2<O1Q!vC9!t9B@!t9$!uG%4O2S2{!tD&S2|!t$a{g012gS2}Q2z!u@+!sw'!v4:|!szCQ2}!v}/S2~O8O8O8Q2DQ2I!#<S$!#<G$!#<>$i2A4__x1!~#$Ai2B4__x!~_%Bi2C4__p!sB%Ci2D4__p!sB%D!|Q0!}U$f2!}$%f1!}H/lf!}1$!~G%f1O2S30Q2\f2f!}j-L!s3$2\f3!#39$2!#M?$!s+212A!s+$B!s+$C!s+$Df0!tD,LO3Q2kf1Q23f8O1f2f3f4O7!#>Y$i2E2z0!s2$Ei2F2H!s2%Fi2G4cstr!s4$Gi2H3Hi!sA%!#EB%!ts+Q23f2!~<%\!s2&!t}&g013Np,2enp,3inpp,1wp,1Vp,1mp,2mop,1JQ1GQ25Q2HQ2Q!#D{%2P!v_$!t-%!#D{%\f0Q25!u{%012;Q!#=v+2YQ!#8h$4!#@-%\!#68%Q2^O2S31Q!#8K3Q2af4!sL+!#8F&4!u<$1CQ2dQ2eO<f2O4S32Q31Q2gf5O!#7>,5O!wz$3Q2iQ!#6=&!s%$!#4y$!#4w&Q!#4W$!sR$!#4I'!{}<~!{ND!{K@!#Dq$GO2S35Q2Ag014dS36Q1VQ35Q2{O3S37!|`+!sq?37Q2}Q!sa,BO3!|I+!|B=!|:%!x%-L!x%,!y#%S38!xE+!#JH%!v9$9!w|%39!xQ+!{B,f0Q23f9O1f6O2S3:!zu%!zo%!zi%!za%!zZ/g015GS3;Q1]Q2Q!zG$61Q2P!yK1!xH0!x9E!x/~!x/&@Q2AQ!wiP!xb&!#CRj!s%nA!#C\?!s$hS3<O2!zVP!z=,LQ!z3-!sn$!z30Q!y~IO2O6O<!#Kq$!#Kf&1Q2UO3g017>Q1AQ1Gg018Y!#3r'!#4d45!#4d-5O!#4d&=!#4d85!sL+!#4d&5!#4d23O4Q3=Q2gf6O!#4a,6!#7J$!{Ko~!w;M!#:}$1!#:g2!~?+:O1f7O2!w<H5!#SN&1:0!#P[+4O1O2O1Q2G!wE$;C!sA,!#7T%>f0!wG76!wG/6!wG+?!wG96!sL+!wG'6!wG34O4Q3?Q2gf7!wG/7!wGu!#8u\!#39I!#lv02yO!}NH@O2!#4y~!#na-F!s2-3!toJ!s$%S3A!#3EZ3@!#3E/A!{99;O1f8!{9J3!#Y0,1<[S3BQ2NQ2OQ3>O1S3!z^$LO3Q!#Xg&Q2SQ2NQ1^Q2UpB0000S3DQ3CO3Q!#X`&!sx+Q!ss+!{w+!zq$O1S3E!t#:3DQ3E!ss+!sq,2M!#Z%'!su-7!su'FO3!su7!sW$!sC%!tk&!#Ev%!tj78!ss%!tg=!sS/9!sS&!tx,O!tx@:!tx'G!tx&S3H!t{8G!sy+S3I!#^1$Q2UQ1`!sQ&1_Q17Q1`f0Q2K!#wz&3J!uF6;!tA'KO2i2I1bn10112:00021012I00!tX$!#]S$f1!tN'1S3Lf6O6Q3He!tO0!t}+!tR-3J!s4$e!yW%=i!vI$;Q1]Q3KO2!|e$4!vE%F!sI%>mf0O1g01?og01A6!s4&B5g01BS!sb&!u=/<!w]'g01C0g01CNf0!|X$!ws&Un01!#i-$20100Q2Ui2J3seg!uf/112J00!ux4!#;{$O!#Mi$@f0Q!uq'IeO4i2K2W!sA%Ki2L2R!s2%Lf1f0O2n211!tF$1012!tO&!|c$3i2M1S!s1$Mi2N2HN!s2$Ni2O1R!s1$Og01DL!#xi$f2O3g01Dj!#x0'f2!#8{/g01EOQ2[Q2_!#8g8!#\6+bQ1CQ2^Q2eO<Q2f!sX$!#Zv%h!#8N3!#JR5!#X@$t!#W}6!#SYYQ2}Q!#V|+!#;p$!#T]%3M!#9E'3M!#5\B!#R_$!u-&2\f0f!#O^$f1f!#5Y1!#QI$f0!#Q,+4O3!#5a@O4!#5c%5O6i2P2Hi!s6$P!tC$Pi2Q1i!s1$QO6O2O4O4g01F:Q18!s%$!#4P$;Q1=Q1>g01FTS3N!#\C$!#{s&g01H:!#wF,>Q3NO!y[$Q!$#U/!t4$0O2eo").
Qed.

  Lemma j_amp_exit : ExitA.exit_kitA UnregA.UPRE_A m.
  Proof.
    split; [|exact (j_upre en inp w V m mo J)]. apply (j_exit_cells en inp w V m mo J).
    jpvar V J 44%nat P. change (2 ^ 31) with 2147483648. lia.
  Qed.

  Lemma j_sm_free : forall c, 0 <= c <= 10 -> FrameOccA.sm_free LL [] c.
  Proof.
    intros c Hc. exists 0. split; [|intros []]. split; [lia|]. unfold AFake_iface.fk_nframes.
    apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem j2p_amain_pre : forall FREE RESV RNG (s : PStateA),
    incl (RESV_of LL) RESV -> j2p_fp RNG usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp) ->
    psa_m s = jst LL -> psa_so s = Stdio.stdout_init ->
    A_mainStmt.amain_preA RESV (AInstanceF.AI_of FREE) GlobShzTopA.glob_shzTopA (ExitA.exit_kitA UnregA.UPRE_A)
      LL RNG s [] m usp usp (j_lo en) (in_argv inp).
  Proof.
    intros FREE RESV RNG s HRV FP HPM HPS.
    destruct FP as (H0 & Rstk & Rsp & Rstks & Rsps & Rimg & Rimgs & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                    & RA & WA).
    pose proof A_J2P_U_len as HU.

    pose proof (MainEntry.launch_bounds en inp HSP HVA HVE LOK) as (S1 & S2 & S3 & S4 & S5).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity. rewrite P47 in S3.
    pose proof (j_afake_geom en inp w V m mo J HAT A_J2P_U HU) as GEO.
    constructor.
    - eapply j_amp_argv; eassumption.
    - exact (j_amp_argc en inp w V m mo J).
    - exact HVA.
    - rewrite AInstanceF.AI_of_E, HPM.
      exact (j_aheap en inp w V m mo J HAT RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10).
    - intros b [].
    - exact (proj1 (proj2 GEO)).
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - exists 0, 1. change (AFake_iface.fk_nframes 3) with 2048. split; [lia|]. split; [lia|]. split; [lia|].
      split; intros [].
    - exact (j_amp_traces en V).
    - exact (aresv_of LL RESV HRV).
    - exact (j_amp_mtr en V).
    - exact (j_amp_ftr en V).
    - exact (j_amp_trm en V).
    - exact (j_amp_trf en V).
    - exact (j_amp_zal en V).
    - exact (j_amp_dslc en inp w V m mo J).
    - split; [exact j_amp_stage|]. split; [exact (j_stage_shz en inp w V m mo J) | exact (j_stage_win en inp w V m mo J)].
    - exact (j_amp_aefI en inp w V m mo J).
    - exact (j_amp_errno en inp w V m mo J).
    - exact (j_amp_stdout_ptr en inp w V m mo J).
    - rewrite HPS. exact (j_amp_stdout en inp w V m mo J).
    - exact (j_amp_stderr en inp w V m mo J).
    - exact (j_amp_cli en inp w V m mo J).
    - exact (j_amp_egot en inp w V m mo J).
    - exact (j_amp_ssp en inp w V m mo J).
    - exact (j_rt_cells en inp w V m mo J).
    - exact (j_amp_artc en inp w V m mo J).
    - exact (j_amp_relro en inp w V m mo J).
    - exact (j_gsh_top en inp w V m mo J).
    - exact (j_amp_gshS en inp w V m mo J).
    - exact (j_amp_dslw en inp w V m mo J).
    - exact (j_penv en inp w V m mo J).
    - exact j_amp_exit.
    - exact (j_inv _ _ _ _ _ _ J).
    - eapply j_amp_auxv; eassumption.
    - split; [lia|]. change (2 ^ 47) with 140737488355328. lia.
    - rewrite P47. pose proof (InitMem.total_arg_bytes_nonneg (in_argv inp)).
      lia.
    - eapply j_amp_stk; eassumption.
    - eapply j_amp_lo; eauto.
    - eapply j_amp_sp0; eauto.
    - eapply j_amp_shz; eauto.
    - eapply j_amp_shw; eauto.
    - eapply j_amp_usp; eauto.
    - exact Rstk.
    - exact Rsp.
    - exact Rstks.
    - exact Rsps.
    - exact Rimg.
    - exact Rimgs.
    - unfold AFake_iface.afake_rng. split; [exact R7|]. split; [exact R8 | exact R9].
  Qed.
End JMAIN.
