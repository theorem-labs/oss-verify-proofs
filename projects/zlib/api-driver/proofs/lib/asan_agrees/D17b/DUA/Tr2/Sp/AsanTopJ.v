(* The ASan top's start, main and whole-program lemmas at THE instance, the r2 edition of the earlier tree's j1_main /
   j1_impl / j1_start (the earlier AsanTopI's last three lemmas), over r2's AsanTopI.j1_spine (the frozen hand-off
   A_TopSpine.A_TopSpine_stmt) and r2's A_mnTopA.amain_okA. j1_start's glue is AsanTopJS.j1_start_of_impl, which also
   holds MS0 and the shared Section J1 header (word for word here).
   - j1_main: amain_okA's 18 premises: TR by j1_spine, EK / GSF by ASpMainI's EK_I / GSF_I, the two stderr calls by the
     DUA diag lemmas, the 13 client-range facts ACI_* by ASpMachTac.discJ, one sentence per goal (no raw image numbers);
   - j1_impl: A_j2pMain.j2p_amain_pre gives main's pre at the start-up layout LL, j1_main runs main, then exit by
     UnregA.exit_specU (stdio_exit_proofA); main's entry registers are bound from MS0 itself (no literal restated);
   - j1_start := AsanTopJS.j1_start_of_impl .. j1_impl. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF AcctCore ITreeAU2 ITreeAU2s NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AProto AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require SpineStmtA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
(* AsanTopI's closure, one module per sentence (plain Require: binds no names; as r2's AsanTopI loads it in parts) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepANoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require SpineA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S01_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S02_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S03_L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S04_FL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S05_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S06_VOP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S07_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S08_TD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S09_E.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S10_SRE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_TopSpine.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReset2A4 ZdSetHeaderA3 ZdPrimeA5 ZdGetDictA2 ZdReadPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsA14 ZdParamsStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdTuneA3 ZdSetDictA14 ZdResetA7 ZdRead17A ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetDictA15 ZdParamsA9 ZdDeflW4A ZdDeflW4TopGA ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpSegI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopI.
(* A_mnTopA's closure and main's start-up, one module per sentence *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagFwP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagFpC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnRdAllA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnXitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnMainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMainI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ExitA UnregA A_stdioExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase A_j2pHeap A_j2pFldC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA MokAstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopJS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachTac.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_AsanTopJ () := KReplay.lz_vm "##ahC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp8A_mnTopA9amain_okA!s|f9A_j2pHeap7RESV_of!s{lBase2jLC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<23Run5en_sp!w/qA_J2P_UC9!s{T7DslSpec8ZArmsGen;z_stepD_allI!svU3DUA6ModelA7PStateA00!tfV4!tc$AsanCtrl4aptrC!t\`8amallocD!sma6afree!skcpsa_so!ska:set_so_psa!xf^6!xf$D:zkillD_def!ssminfC:!{MY!sx':!sx$!ug$3ZSD!suqI!#6BgSpMachI4AI_!swg;GlobShzTopA<glob_s!s3%!#38g!t{&33EKA!#50+4Init5Logic2ex01I!s@19Datatypes4prod00I!#6U<Z!sD/!s~-3and00C46Stdlib5Lists4List2In!uQc5AsanW=AM!~@$_iface3aciC5!t=&6ZArith6BinInt1Z2leC!uZ;3fstC;!t_bRTlsA8RERRNO_A!tV<3ad!#:B>Z02!tu=sndK!wnA1!#:ZF1K!wu<1!w^i:AInstanceF<AI_of_DRV_CI!t+t8AHI_free!{@9or02!zZ82eq!zt:2or!s@:5False00!t9<!vv92eq!s@4!w}-list!#?Y-!sF8!w]lDslRanges>drv_img_r!s5$!~]=bool00!{5=lebK!scA1!sc<6leb_le!t'=mul!sC=div!#5we7A_mnBrB9A_STG_WLO!s{vH!{`kF_syscalls9ssp_guard!#;hZ3DUA5DAImg:PAEF_BLOCK!sse8!ss$EXT!#6Pb8ArmStmtA9A_DSLC_LO!sytHI!v\fRAUXV_CELL!#IYhmnPenvA8pv_bytes!#:r=t!#549x!#HPW6Common7RunDraw:atop!#3#$!#F6VLib8RunConst4ATOPI!#>I&9micromega:ZM!s1';!uS%!t'$!#7$3!#5g20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!#@p+!su35eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;A=!v>$!t8J5!t8E3!t8<6option02!x9<8B!v;&C!{&@CZ!sT$Checker_sound!sXA=!sX0C!zv<4fin!#Df@1!#4'o7pv_shad!#MFkinI4EK_I!swo5GSF!#N@hA_mnDiagFpCEafprintf_diag_closedA!t3pwP@afwrite!t2%!#_lh8AsanTopI8j1_spine".
Open Scope Z_scope.

Section J1.
  (* the shared header, word for word as AsanTopJS's Section J1 *)
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : A_j2pBase.j2at en inp w V m mo.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (A_j2pBase.jL (bv_unsigned (en_sp en)) V A_j2pHeap.A_J2P_U).
  #[local] Abbreviation RESV := (A_j2pHeap.RESV_of LL).
  #[local] Abbreviation T0 := (AsanTopDefs.t_start en inp V).
  Variables (RNG0 : ExecF.footprint) (A0 : ITreeAU2.alw) (NMAX : nat).
  Hypothesis MAT_A0 : forall p, In p (m_vm_materialized mo) -> A0 p.
  Hypothesis LEAVES_A : leaves_unreachable_m NodesA.nstepA T0 (AsanTopDefs.demat mo).
  Hypothesis TSAFE_A : ITreeAU2s.tsafeA2 node NodesA.nstepA (NodesA.nsafeA NMAX) AProto.fstepS NMAX MokA.alw_stepA
    RNG0 A0 T0 (AsanTopDefs.demat mo).
  Hypothesis MINV_A : NodesA.minvA (AsanTopDefs.demat mo).
  (* j1_impl's start-up premises, as A_j2pMain's Section JMAIN takes them *)
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HSEC : SECRET = entry_secret en.
  Hypothesis FP_J : A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation EKA := ASpMachI3.EKA.

  (** main at the instance *)
  Lemma j1_main : A_mainStmt.amain_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanTopJ ()) [] "#$Scp%1p%2p%3p%4p%5p'2g0000p,2rcg001Fg002[g003kg004Ug0053S10Q!s%1g005XS11O1O1S12O1S13O!s4&4O1g006=p,2enO1O2p,1Vg006oO3O1S15g008Dg009TS16g00:\S17g00;b!tU$Q15O2S18g00<iS19!s;$!sz$=ng00?3O6g00@<Q16Q17Q18Q!sJ+O4g00AI!s@;BVg00Ceg00E4S1:!t#,FEg00Gag00I2S1;g00ILg00IlS1<Q1<O2S1=Q1=g00JJS1>g00JeS1?Q1=f0g00K<!u/&!sy'O2S1@O3S1AQ!sT$LTS1Bg00M0S1CQ!sz$f0O3S1Dg00MMS1EO2Q!sH$N\S1FQ1Eg00O9S1GQ12!su%Hg00OWS1I!se/JO2S1KO2O2i202ivpB0120g00P4S1L!sP%Q1G!w}/PTS1M!s4$!s++M!s2'!s%/!s;5MQ!x^'N!s,%O!x`%!s$5S1PO1S1Q!s:1R!tX/!sx'!sJ2SO4S1Tg00Q9S1UQ!w%$Q1TQ!vl%VQ1>Q1BQ!vb'Q1TO3S1WQ!v^&Q1HQ!v?'!sB$O2S1XO2S1Yg00QTS1Z!{O'S2S1[!wt&Q!t@$TLS1\g00TfS1]!tE$!v_6!s%:4!u8,^!s,%_!uL/`!siF!s%2M!w6/aO1S1b!vH/!s$5S1cO4S1d!un$g00U@S1eQ!u@?!xn/0!s21M!sM1NO1S1fO1S1gO1S1h!tL7i!s5/!xX7!sG0O4S1j!x,&kQ!twB!zd/M!s54MQ!t_/S1l!t60!s=+m!wJ:!{f>!uc$n!sq5o!s73pO4S1q!uE&r!uEL!sn2!wd7!wg>nO1S1s!tS,t!st1!s$&4S1u!tg&v!tgI!s2/!sz4S1wO!ty'MQ!s3%O4S1x!t2&y!t2O!x@5!uE$S1z!tE5{!s1'!su-MQ!s=,O4S1|!tS&}!wHL!s82!tF2S1~!s3,!wd4!sB-O4S20!tK%21!tKF!w/5!ti8!s/+!t^'22!to1!s$5S23O!wf,!s3%O4S24!tl&5!tlI!wc2!w{8!s%$!t`E!s$'S26!t8:P!sO37O4S28!u$&9!u$-T!s:&:!y|R!s/2!u?2!#:e/S2;!s,%<!s8,=!s,%>!sL/?!x~3!sE1@O4S2A!t}$!x~K!t5%!s$,!~mCMQ!tr/B!sc1O4S2C!tMQBO1S2D!sk/S2E!vu6!sJ3FO4S2G!t:N!uD+!uA/;O1S2H!s~/I!t5/O1S2J!v04!zS7!sk/O1S2K!s51LO4S2M!#;k'ZS2NO2!s$%S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2Q1\Q1kQ2W!s/$rQ2V!s/$vQ2U!s/$yQ2T!s/$}Q2SQ1\Q21Q2R!s/$5Q2Q!s/$9Q2Pg00V7S2XQ2:Q2Og00VQS2Y!{T%O2O3!s$5!#AK'g00VkS2Z!s4$dQ!s/&j!s/'q!s/'u!s/'x!s/'|!s/&20!s/'4!s/'8!sJ'T!s8'A!s/'C!s/'G!s/'Mg00WKS2[Q1=O1!t{7!s$'S2\O3e!u1/WkS2]O3eO4S2^Q1UQ1BQ1R!#CP/!wA$_!y_'>Q1]g00YKS2`g00YkS2af1f0O2g00ZHS2bO3Q1Bf2f1O2pB1000S2cQ1B!sK%Q1]Q2`Q2a!sG%Q2bO3S2d!sO%Q2dQ1Bf3f2!sa'g00Zh!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2e!t~&2cpB1121!s+$2S2ff0!uV%Q2Y!tW$bO2S2g!te+!us+2bO3dO3i231HpB2123Q2eQ!sf%HQ1SQ!s[0!vE%!s['!sV%S2hO4Q1YeO4O4Q1;!w:$=!v`$A!#Gh&Dg00[H!|`$3O1S2ig00[e!tm$i!{s%jO2Q!#Jz$!#Jt$Q1T!wm$!#HS'WQ!sJ%XO2S2kQ!x4/!s?$2_!u/,RQ2j!u/1!sK'!u//Q!u/$2k!u/C\BS2l!#MH&]WS2mQ1J!}{%!tz&28Q!#J]'28!#J]$2n!#J]228O3S2oQ!ss&Q2m!#J]+!sB%p!v&%qQ!#JX%Q!#JS+28!~>$!#5E$d!sV$!#5V,j!sg&!#D<-q!s:&s!s:-u!s:&t!s:-x!s:&u!s:-|!s:&!#CK,!u]$O3S2w!s:-4!s:&x!s:-8!s:&!#B{-T!u#22A!s73C!s73G!s73M!s7%!#6@+O2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32!#6=$2rQ3!s/%sQ31!s/$tQ30!s/$uQ2~!s/$vQ2}!s/$wQ2|!s/$xQ2{Q2XQ2yQ2zQ!#6&$28!#6&6!xn,!#4+-28Q!#4#&33!zq&26!xr/27O2!zy+!sA$!zy0!sS'!zy2!sV'mQ27!sV1!sx'!sV/O4Q2q!{N@Q1m!#5a%FQ!#L+2MQ!#Ou-S34O2S35!{k31q!{k,1q!{k%36!#SJ3qO3S37!t=+35!#SJ,!sB$8!xH$39!{k61q!{k01q!{k2!sg%!#C6-q!s:&;!{k0!s_2x!s73|!s72!uT$!s704!s738!sj3T!sH3A!s73C!s73G!s73M!s7%!{Y/!s$/S3<O2S3=!{G%3:Q3=Q2XQ3;Q3<!zi&1q!zi'!w`,!#;c/q!z],>!#6P&m!wd0p!z]-!sA$!#6X0!sS&!z]9!sf$!sV0!sx+!z]239!z]B!#LC7!s%+!#T583?!{:+3?Q!zv%@!zv9!zh+37Q!s]'3@Q!zL'AQ!v=/!sG-!v=33?!v=3!sS$!v=:@!v=4@!v=:A!v=V!#FS33B!v-,B!sZ$^O1O2S3C!#:p3M!#:p,M!~'&D!#:p3MO3S3EQ!s~'3C!#:p,!sB$F!v]%G!#:p6M!#:p0M!~'2!sg%H!~'0!s:%I!~'0!s:%J!~-0!s:%K!~10!s:%L!~40!s:%M!~70!s:%N!~:0!s:%O!~=0!s:%P!~@0!s:%Q!~C0!s:%R!~F0!s:%S!~I0!s:%T!~L$S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`!~j&HQ3`!s/$IQ3_!s/$JQ3^!s/$KQ3]!s/$LQ3\!s/$MQ3[!s/$NQ3Z!s/$OQ3Y!s/$PQ3X!s/$QQ3W!s/$RQ3V!s/$SQ3UQ2XQ!u%$!#;`&M!#Jd8!#;j2M!#;j0M!#43+a!#;j&J!yl/2L!#;j-JQ3B!#;:0!sS&!|t:CQ2L!|t1!sx'!|t3G!#D:B^lS3b!|S,bQ2iO2S3c!|N4A!|N-A!|N&d!|N4AO3S3eQ!sy'3c!|N-!sB$f!|N%g!|N7A!|N1A!|N3!sg$h!|N1!s:$i!|N1!s:$j!|N1!s:$k!|N1!s:$l!|N1!s:$m!|N1!s:$n!|N1!s:$o!|N1!s:$p!|N1!s:$q!|N1A!#;k1!s72M!s7%!#;k&S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!|?&hQ3{!s/$iQ3z!s/$jQ3y!s/$kQ3x!s/$lQ3w!s/$mQ3v!s/$nQ3u!s/$oQ3t!s/$pQ3s!{|$qQ3r!{|'A!{|;!y8,!{v0A!{v,|!{v'?!y</2@!{v/?!zG$!{v/!sS&!{v:cQ2@!{v1!sx'!{v3g!{vC`GS3}!{v,}Q1G!#]y$2S3~!#M=8!#M/'2oQ!sb'3~Q!#Lk%40Q!#GN-!sG/!#GN13}!#GN2!sS$!uj:~!#GN2!sx+!uj240!ujCaTS41!uj+4!#^y$_O1S4!u7$3!umE!se'43!um+4!um0!sG/!um241!um341!um<!sf$!sV0!sx+!um34!umCb_S45!te$g00d2S46!u_F!sW%Q46!u_+7!u_1!sG-!u_35!u_45!u_=6!u_46!u_:7!u_CeES48!xN,8!#82$49!ue4G!#82,GQ1@O3!#8/3GO3Q!ss'49!#8+,GO3!v-%:!#8%6G!#8%0G!#8%2GO3S4;!#8%0!s:$<!#8%0!s:$=!#8%0!s:$>!#8%0!s:$?!#8%0!s:$@!#8%0!s:$A!#8%0!s:$B!#8%0!s:$C!#8%0!s:$D!#8%0!s:$E!#8+0!s:$F!#8/0G!#8/%S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4!sN$OO2S4PO2S4QO2S4R!#85$4;Q4R!s/$<Q4Q!s/$=Q4P!s/$>Q4O!s/$?Q4N!s/$@Q4M!s/$AQ4L!s/$BQ4K!s/$CQ4J!s/$DQ4I!s/$EQ4HQ2XQ4FQ4G!#8G&G!#AE>!yQ,!#8K/G!#8K&!|4'E!yX/2F!|4/E!z]$!|4/!sS&!|4:9Q2F!|41!sx'!|43:!|4&<g00fRf0O!#sp$!~7%?f1O2S4Sg00ghS4Tf1Q1FQ2?!|8&UO2O2!{q'`!sR%VQ!sM'!#kj8!s%5!#O?$f!#O?6!#LA,4WQ!#6u$X!|]%Yg00hDQ!~97f3O2Q4Tf!#7G2O2S4Zf0!uS,2!sN%2Q!u@'!#318f4!sN%4!sv2S4[!#D-%!#Cx'3e!tK,!#CZ%4\Q3|g00h^S4]!#X/'!t%%!v@J!s%DM!s%:!sA>!s%/a!w<=^!sA;!s$Mg00ikS4_!$43'!{H$!s5'!u{~!u{&MQ!u<g!x:%`Q1<Q2[g00k0S4a!uS$k\S4bQ!s3&l<Q1<!{p%cg00lZS4dQ1<!sB$m8S4eg00m\S4f!s;'nGS4gg00nfS4hQ4hg00oFS4ig00ofS4jQ!sQ&Q4gQ!sG$Q4ig010JS4k!sB;nS4l!~0$11YS4m!u&$?O2S4ng012<S4og012cQ1<Q1!ty$pO4g013FS4qO7S4rQ!t&9Q!s}$Q4pg013fS4sg014MS4t!s<$nQ!t9&iO2O3O4Q4qO7O7g0150S4uQ4hO1Q!uG9Q!tAEQ4s!t-'@O2!t++O8g015R!sa,iO2S4vg0164f0f2!#5['g016ff0!~R$2bO3dg017R!vD%81f1O3O4S4wi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!~o$7Q!#sW%BQ2?f0!~f%0!#3c'>Q4S!#5s$!u8$!#rp%pB1127f0f5f!yx$xi287__arith!t2$8i292H1!s2$9Q4\eO4O4i2:2H0!tD$:!#7Z$!#7'&!#5&+X!#5&,4[Q1d!#@T+1d!#@T71dO3!#6;,I!s=-!{e%y!#f&6dQ2X!#>Q&d!sS$!#@R/!s72q!s73u!s73x!s73|!s7220!s734!s738!sj3T!sH3A!s73C!s73G!s73M!s7%!#e|:!w5$!#ed%dO2!#>6'1d!#e`0d!#>6'!#8^+!#3_&Q4aO1Q!#3U%Q4cQ!#3D%Q4e!|+9!|]:!|Z@!|T$1`O2Q4oQ4p!|Z&S4z!}:Ht!sj,4WO2!s1'2!~S0Q!~NCz!~NM1c!~N0Q4vQ4w!}V%!}J%!}A%!}931`!}9-X!}9+!#@-&c!}93Q4x!|~%!|x'y!|x$!|r,S4{n211!#}H%2!s/$!s'$!sI%!s+$3!#3W%O!#B#1J!#8a$|!tK&!#;93!$+~14}!t~$4YQ!#@?-J!~;-!sG%!~;+!#fE$!#f7'3E!#?m,!#eq$4~Q3a!z0~!z0E2J!z0350!xtM!uh$!yuK!t#O2L!yuX2J!yu-}!yu+!xP&!s{$!yuA~!yu2Q!yuGg019d!x1&g01;5!s2,<Gg01=lg01?L!#7J%5O2OLo").
Qed.

  (** the whole program from main's entry, as one implMDA *)
  Lemma j1_impl : ImplA.implMDA RNG0 (AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) (AsanTopDefs.s0A LL)
    (fun (e : Empty_set) _ _ _ => match e with end) (AsanTopJS.MS0 en inp V m).
  Proof.
    assert (PRE : A_mainStmt.amain_preA RESV AI GSZ EKA LL RNG0 (AsanTopDefs.s0A LL) [] m usp usp (A_j2pFldC.j_lo en)
                    (in_argv inp)).
    { eapply A_j2pMain.j2p_amain_pre; try eassumption; try reflexivity. apply incl_refl. }
    unfold AsanTopDefs.progA. eapply ImplAKit.implMDA_bind.
    - unfold AsanTopJS.MS0.
      lazymatch goal with
      | |- ImplA.implMDA _ _ _ _ (MS (mkR _ _ _ _ ?t0 ?t1 ?t2 _ ?s1 _ _ _ ?a3 ?a4 ?a5 ?a6 ?a7 _ _
                                         ?s4 ?s5 ?s6 ?s7 ?s8 ?s9 ?s10 ?s11 ?t3 ?t4 ?t5 ?t6) ?FR _ ?fc _ _ _) =>
          pose proof (j1_main LL RNG0 (AsanTopDefs.s0A LL) [] m usp usp (A_j2pFldC.j_lo en) (in_argv inp)
                        t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc PRE) as MAIN
      end.
      cbv zeta in MAIN. exact (MAIN ltac:(first [reflexivity | exact eq_refl | cbv; reflexivity])).
    - intros code s' RNG' ms' POST.
      destruct POST as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6
                        & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & CODE & EK & ART & SOF
                        & RELRO & MI & STK & LO & SP47 & RLO & RIMG & RSH).
      eapply (UnregA.exit_specU A_stdioExitA.stdio_exit_proofA); try eassumption; try reflexivity.
      (* exit's floor: main's j_lo = usp - A_STKW is above ASan's high memory start (A_j2pFldC.j_amp_usp) *)
      pose proof (A_j2pFldC.j_amp_usp en inp w V m mo J) as (_ & HLO).
      first [ exact HLO
            | unfold A_j2pFldC.j_lo, LayoutA.HIGHMEM_LO in *; lia
            | unfold A_j2pFldC.j_lo, LayoutA.HIGHMEM_LO, MainEntry.A_STKW in *; lia ].
  Qed.

  (** THE START: the machine at main's entry realizes the model program's traces (by AsanTopJS) *)
  Theorem j1_start :
    SpinAlgU2.srealizes AImg.asegs (mkCfg (AsanTopJS.MS0 en inp V m) mo)
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA T0 (AsanTopDefs.demat mo)).
  Proof.
    exact (AsanTopJS.j1_start_of_impl en inp w V m mo J RNG0 A0 NMAX MAT_A0 LEAVES_A TSAFE_A MINV_A j1_impl).
  Qed.
End J1.
