(*                      (claim            ,                     ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Sp/ASpMachI.v = THE r2 PORT of         D17b/DUA/Sp/ASpMachI.v (57 lines, replay count 0): the ASan arm
   machine at THE instance, part 1: AI_I, aci_I_eq, img_factsI (r2 ASpMachOf.img_factsA at AI_I and
   GlobShzTopA.glob_shzTopA), lawsI. Symbol plus offset only.
   BY HAND (no relabel base): imports D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.DUA RTlsA / StdioFilesA / LibRepFullA ->
   D17b.DUA.Tr2; D17b.DslSpec.ArmStmtA -> D17b.DUA.Tr2.ArmStmtA; D17b.DUA.Sp -> D17b.DUA.Tr2.Sp. RULING      the five
   11-15 hex row bounds of the aci_row calls -> r2's ADslRanges.drv_img_ranges rows by AddrA name (checked by my private
         PrAsanLawsAI, type-check l4); aci_row is a Tactic Notation with constr arguments (AddrA's names are notations,
   which a plain Ltac argument cannot take). lawsI: r2 LibRepFullA.lib_lawsA_full (librepFullA = LibRepInstA.librepC_A
   ZdRepA.srep_defA, the RA-1 ed.2 LIB).
   The 11-15 header below describes the 11-15 text (its row addresses there were 11-15's; written here as [a1115]). *)
(*              (          ,           /         arm_machA's assembly and its block C wiring are mine): the ASan arm
   machine at THE instance, part 1.
   - AI_I := AInstanceF.AI_of AInstanceF.AHI_free (the allocator instance, as g-residue's A_infwAllI and        's
     census), glob_shzA := GlobShzTopA.glob_shzTopA, librep := LibRepFullA.librepFullA, hp := LibRepA.hpA.
   - [img_factsI]: ASpMachOf.img_factsA at it. GS_FRAME by GlobShzTopA.gs_frameTopA (aci AI_I = drv_img_ranges is
     AInstanceM.aci_I's definition); the five client-range cells each lie in one drv_img_ranges row (stdout FILE [a1115],
     its buffer [a1115], dsl.c's statics in the row [a1115], errno [a1115], auxv [a1115]);
     the RELRO cells by RelroCellsA; GS_SPINE by GlobShzTopA.gs_spineTopA.
   - [lawsI]: LibRepA.lib_lawsA at it, LibRepFullA.lib_lawsA_full.
   Part 2 (the arms with their Section laws, block C of        's census              ) and the record by
   ASpMachOf.arm_machA_ofL follow. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF AInstanceM ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA StdioFilesA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA RelroCellsA ASpMachOf.
(* KEEPC_I (                 ,            ): keep_siteC at the instance; all placed *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteC A_ksiteL.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASpMachI () := KReplay.lz_vm "##m'I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>6option00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp8A_ksiteC:keep_!s1$!s}f7LibRepA8librepAH!szdZd6ZdRepA9srep_defA!szei6Zi!sz,infAC;!sza6ZtRepA5trep!ssk4tfpA!w[n3hpAC=!yQfSpMachI!s/+4AI_I!twf;GlobShzTopA<glob_s!s3%!t&c3D6A=AsanCalleeF6aE!sQ$memset_run6aF_ok!t6~cpy!t6m!xC-9ll_frame!z4d;!sx%FullA<!}v%!s2$H!t#o?lib_lawsAH_full!v$n6ll_vmA!vzrarena!s{sclear!s{skinds!s{o;ll_hp_none!s}vsome!uyszstr!xptbytes!|lp>lr_file!{jm9!#71%Of<if_gs!~q'!#8<v:img_factsI!u0taci_dslcA!t$p=!t$&errno!t%q>!t%&gotstdA!v/xstdc!t$yauxv!t$y!{E$!t$p;!t$&bufAI!}Cb8ArmStmtA5actxA00I9!swT7DslSpec6DState6dstate00C!sqU4Spec8AsanCtrl4aptrI8!t_XZlib2zt00!sf^4zobj!#Kk?N00I:!t-T8Zlib!vP$zmodel6ZIface5zstrm!sxh<Deflate!wW$=d!s3%_!w^&!#Mm15Logic2eq00C!tHU6Common3Dsl8Dsl!t?$3h_p!sqeBytes4nthNI!tei6handl!zWY!{J23d_h!vKj7h_emptyK!#RKB1K!{0c3!#45e!#S5&L@kill_stmtAH_of_x!#5:g_h!#D@$=A_DEFLATE_END!ww_ZArmsD:zkillD_def!#58U3DUA6ModelA7P!w|$A!y\X!sn-8amallocD!sma6afreeD!wBdZd8ZdKillA6:!xG$def_!#Cqprep!#L^$_fullK!#438x01!#4M73and00C46Stdlib5Lists4List2In!utc5AsanW=AM!wX$_iface3aciC5!t=&6ZArith6BinInt1Z2leC!}e;3fstK!#]m>2!sD=8positive!sKI1!sKG3!u<<3add!u==sndK!#`L@1K!wp<1!wYi:AInstanceF<AI_of_DRV_CI!t+t8AHI_free!zU9or02I!s@;!#<>85False00!sw<!v\92eq!s@4!#e+22!sFB!wClDslRanges>drv_img_r!s5$!#fT<bool00!z0=lebK!scA1!sc<6leb_le!#ATfIn!#AT,in!#AT/!#<Tc4!#;OrIN!#;Ouinf!#9'di8ZiKillA2!#9'$inf_A".
Open Scope Z_scope.

Section ASpMachI.
  Context {rc : runConstT}.

  Definition AI_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free.

  Lemma aci_I_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI_I
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges.
  Proof using rc. reflexivity. Qed.

  (* one drv_img_ranges row covers [P, P + n); r2: constr arguments (AddrA names are notations) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Theorem img_factsI : ASpMachOf.img_factsA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    constructor.
    - exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq).
    - aci_row (AddrA.d___stderr_FILE) (addr! (AddrA.d___stdin_used + 8)).     (* __stdout_FILE, 232 bytes *)
    - aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)).         (* its buffer, 1024 bytes *)
    - aci_row (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrA.d__ZZ8logDWARFE3log + 2)).
                                                                               (* dsl.c's statics [A_DSLC_LO, A_DSLC_HI) *)
    - aci_row (addr! (AddrA.d_builtin_tls + 0x20)) (addr! (AddrA.d_builtin_tls + 0x28)).   (* errno, 4 bytes *)
    - exact RelroCellsA.got_std_lawA_ok.
    - exact RelroCellsA.stdc_lawA_ok.
    - aci_row (AddrA.d___libc) (addr! (AddrA.d___libc + 0x10)).               (* __libc.auxv, 8 bytes *)
    - exact GlobShzTopA.gs_spineTopA.
  Qed.

  Theorem lawsI : LibRepA.lib_lawsA LibRepFullA.librepFullA LibRepA.hpA.
  Proof using. exact LibRepFullA.lib_lawsA_full. Qed.

  (** KEEPC at THE instance (                 ;       's printed-type census found no owner): the Section
      hypothesis KEEPC of A_ksiteL.keep_siteA_of_C / A_kcurA / A_kcurDA (rows A_A01 / A02 / A07, A_A20's KCUR), at their LIBH / hpA. In         it
      was only a dispatch line of ASpMachTac (l.224-225: `intros HA; eapply A_ksiteC.keep_siteC; try discJ`); here ONE named
      lemma. keep_siteC's Section hypotheses: MSETF / AMC (AsanCalleeF6a), the LR_* laws at librepAH HA
      (LibRepFullA.lib_lawsAH_full HA's ll_* fields, lr_fileAH_full), GS_FRAME and the ACI rows (img_factsI, drv_img_ranges
      rows by AddrA name), AM_KILL_DEF / INF (A_ksiteL.kill_stmtAH_of_x over ZdKillA6.kill_def_A / ZiKillA2.kill_inf_A, whose
      own Section hypotheses are rep_lawsA (LibRepFullA.rep_lawsA_full) and the same rows). *)
  #[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Local Ltac discK :=
    first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
          | exact LibRepFullA.rep_lawsA_full
          | exact (LibRepFullA.lr_fileAH_full _)
          | exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_frame_sA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_beginA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_emptyA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_staticsA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_fa_readyA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (ASpMachOf.if_gs_frameA _ _ img_factsI)
          | exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq)
          | exact (ASpMachOf.if_aci_fileA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_bufA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_dslcA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_errnoA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_gotstdA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_stdcA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_auxvA _ _ img_factsI)
          | aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000))
          | aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8))
          | aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)) ].

  Lemma KEEPC_I : forall RESV HA,
    A_ksiteC.keep_siteC_stmt RESV (LIBH HA) LibRepA.hpA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    ltac2:(KReplay.run1z (kr_t_ASpMachI ()) [] "##qPp%1p%2p%3p'2g0000g000Pg0010S10Q10O2S11O1Q10g001NS12Q10O1pB1!sS%20p,2rcf1g003Gg004[S13g005oS14g007CS15g008PS16f0O5g009\S17g00:kS18g00<ES19g00=ag00?Ig00A1g00BFS1:f0O1Q!sT$C_S1;f0O1O3g00E;Q!sC+Q!s>-FM!s>9Gb!s>9I7!s>9JL!s>9Kc!s>9M:!s>9NO!s>9Odf0O1g00Q?!v`$Q18Q!u{$RYS1<O4S1=g00T9!sC-Q!s>%>g00US!s>5?g00Vn!s>5@g00XJ!s>5Ag00Yd!s>5Bg00[>!s>5Cg00\X!s>5Dg00^1S1Eg00_Bg00`MS1Fg00aSS1Gg00bSS1HO3S1Ig00cUS1Jg00d3S1Kg00eE!yr%feS1LQ12Q1H!v5$g?Q1Hg00hJg00iV!s=$f3g00jfQ1FQ1GQ1Hf4O4g00kl!sD$O4O2S1Mg00m;S1N!se%m]f2f1O2O2!w<$n_S1O!u9&3Q14Q15Q16!wa$8Q19f7g010<g011Wg012dS1PQ1Fg013l!{N%8O2S1Qg0153S1R!s:$O1f3f2O6f1f6f4f5g0168!t2&!t/+!t+$8g017OS1SQ1=Q1>Q1?Q1@Q1AQ1BQ1CQ1Dg018jS1TQ11Q11g019DS1Ug019_S1VQ11f0g01:6!wK'O2S1WO3S1XQ!sM$;NS1Yg01;jS1ZQ!}w$f0O3S1[g01<GS1\g01<eS1]Q!s%'g01=JS1^!s7'!s/5!s5+^!s;1^g01=oS1_O1O1S1`!s,%aO1!s$,S1b!s,%c!s8,d!s,%e!sL/fO2Q!u/$>TS1gQ1fQ1\!t8-_!sN'hO1O2S1ig01?1S1j!uY/k!xS$2i202ivpB0120S1lg01?NS1m!sP%!t$4^Q!tW1nO4S1og01?nS1pQ!w:$Q1oQ!w+%qQ1UQ1YQ!vz'Q1oO3Q!u4&Q1iQ!t`'!s?$O2O2S1rg01@IS1s!wz$g01AgS1t!yO&Q!t:$CAS1uQ1L!t:$!tx+\!wF1!s%>hO1S1vO1S1w!uB,!uF%x!s3/y!s{O!s%%!xa%_!s}1!s$9S1zO4S1{!ur$g01C[S1|!uL@^!t1-]!s21!y~0Q1`O1S1}O1S1~O1S20!tL62!s50!u`4^Q!sG1O4S22!ty$S23Q!twB!{e/^!s54^Q!t_7!s$/!w>:!|a5!s>+!u]$4!sn3S25!s924S26!u<&7!u<K!sk3!w[7!w^=24O1S28!ta,9!ta2!tg+:!tg&;!tgI!s2-!sz5S2<O!ty'^Q!s3%O4S2=!t2&>!t2O!x74!uE%S2?!tE5@!s1'!su-^Q!s=,O4S2A!tS&B!y^L!s81!tF3S2C!s3,!wd3!sB/O4S2D!tK&E!tKF!w/41!ti8!s/+!#6v&2F!to1!s$5S2GO!wf-!s3$O4S2H!tl&I!tlI!wc2!w{8!wx%!t`D!s$'!#5J<!t82!s>2]Q!#:i0!s$/S2J!s924S2K!ua&LQ!#5MI2JO1S2M!sn/!#4e6M!t73N!t7&O!t7-o!s:&P!xtLd!u81!~cC^Q!#=Z,2Q!sc1O4S2R!#;S%!tMI2QO1S2S!tP=!sL%S!t43T!t4N!w1-!s/,bO1S2U!s}/S2V!s51W!v&4!zC7!sk'S2X!se/!s;'YO4S2Z!#;R&D5S2[!#@-$S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2Q1uQ23Q2e!s/$7Q2d!s/$;Q2c!s/$>Q2b!s/$BQ2a!s/$EQ2`!s/$IQ2_!s/$LQ2^!s/$OQ2]g01DRS2fQ2PQ2\g01DlS2g!y^%O2O3!s$7!#AA'g01EFS2h!s4${Q!s/%22!s/'6!s/':!s/'=!s/'A!s/'D!s/'H!s/'K!s/'N!s/&1o!s8'R!s/'T!s/'Zg01EfQ11O1!tz9!s$%S2iO3e!u-/FFS2jO3eO4S2kQ1pQ1YQ1fQ1fO2S2l!#CI&nO2S2!ym+UQ1Lg01GfS2ng01HFS2of1f0O2g01HcS2pO3Q1Y!#K'$!#Rt$S2qQ1Y!sK%Q1LQ2nQ2o!sG%Q2pO3S2r!sO%Q2rQ1Yf3f2!sa'g01IC!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2s!t~&2qpB1121!s+$2S2tf!#Fr$fQ2g!tW$pO2S2u!te+!uv'!tg$dO3S2vi232H0pB2123Q2sQ!sj%iQ1nQ!s_0!vI%!s_,w!sY%O4Q1reO4O4S2xQ!#L9&!vg$X!#Ge&[Q2WO2S2y!s4$g!#4P9!}+$!|l7!sV$wO1O2S2zQ!#Io&!#Ii$Q2ZQ!#I/'2Z!#I/$2{!#I/22ZO3!tS&|Q1YQ2z!#I2+2ZO3S2}!}c%~Q!#I0%Q!#I'+2ZQ!#H~+{!sr%!#4@'22!sg%30!s:-6!s:&1!s:-:!s:&2!s:-=!s:&!sv/A!s:&4!s:-D!s:&5!s:-H!s:&6!s:-K!s:&!#DJ,2N!s:&8!#95/!s:%9!sN-R!s:&:!s:-T!s:&!#CY,2Z!s:&<Q2[O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3H!#5?$30Q3H!s/$1Q3G!s/$2Q3F!s/$3Q3E!s/$4Q3D!s/$5Q3C!s/$6Q3B!s/$7Q3A!s/$8Q3@!s/$9Q3?!s/$:Q3>!s/$;Q3=Q2fQ!u%$Q!#5P$2Z!#5P:!s$%!yh,!#3]-2ZQ!#3X&3I!#3X%2W!yo%3J!yo&2YO2!|W+!sD$!|W0!sV&!|W+3K!}22!si$!sY1!s{'!sY%!}/+2~!}/%3L!}/<1y!#Qc%g!#AO<!}A8}!}>5!}J4x!}J$3M!}J2S3NQ1{!}M,1{!}M%3O!#SV3{O3!tq+3M!#SV,{!#SV%3P!}G61{Q2f!}G,!sl%!}G-!s726!s73:!s73=!s73A!s73D!s73H!s73K!s73N!s721o!sH3R!s73T!s73Z!s7%!#?3&!s$7!{7&1{O2!zu+1{!zu01{!zu,Q!#;O&y!w?$S3R!wB'zO2S3S!#8Q+yQ1y!#8Q0!sY%!zx,T!zx2!sl$!sY0!s~&!sY,U!z{+3P!z{&Vf6f5f4f3f2f1f0OJO@i241H!yc$4i252p!#Z~$5i262ds!s2$6i271z!s1$7i281i!s1$8i291d!s1$9i2:1F!s1$:Q1EQ1IQ1JQ1Kg01Ic!yy$!#b\'Q1MQ!#av%1KC!#av+Q!#aqCLEg01M`Q1PQ1FQ1QQ!#aY<Nm!sr,!#aY-Q!#aT<Q2xQ3LQ!v?7!v:%!v4';2st!s2$;!v/%!v&%!u}%!ux'!~~%l!zD$pQ1qQ1rQ!#AL$2lQ2m!x2%Q2v!wf$4!s5'!#={$4!#={+!#3o5!#=m8!#G[$V!#3:3!sG/!s+%v!#3b12S3W!#=|8!#=n$!#=X$3WQ!#=J%3XQ!#73$!#7$$3W!#7$,Q!#6\%4!zb,W!#6\2!sW+!#6\,4O4Q3X!uh/!#5&'3OQ3PQ!|V%3RQ!|@'Q!{t&!vY'!{P&4!{P,OOi2<2HA!uI$<i2=4RESV!s4$=o").
Qed.
End ASpMachI.
