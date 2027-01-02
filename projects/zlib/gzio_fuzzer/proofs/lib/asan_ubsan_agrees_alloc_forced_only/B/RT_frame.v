(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/B/RT_frame.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 15 of its 101 lines of code are new or changed and 17 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_frame.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_setshadow R_leaves R_glue_defs RT_state RT_rep D_kit I_lkit TopA_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_frame () := "C47Corelib4Init9Datatypes3fstI46Stdlib5Lists4List6Exists00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C5ARocqVerifyHarness?AgentSubmission3Lib3Mem2waK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission3Lib5Frame5wmonoC5ARocqVerifyHarness?AgentSubmission1B6I_lkit;wview_mrd_AK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC5ARocqVerifyHarness?AgentSubmission3Lib3Mem3mrdC5ARocqVerifyHarness?AgentSubmission3Lib6ImageA5bsegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C5ARocqVerifyHarness?AgentSubmission1B6RT_rep7shw_repC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs2rbC5ARocqVerifyHarness?AgentSubmission1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z3addC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs2fac5ARocqVerifyHarness?AgentSubmission1B8RT_frame9stk_wmonoC5ARocqVerifyHarness?AgentSubmission1B8RT_state7USERWINI47Corelib4Init9Datatypes4list00C5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsC5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cells_atC5ARocqVerifyHarness?AgentSubmission3Lib3Mem5wr_atC5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201I5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Exists_existsC47Corelib4Init9Datatypes3sndK47Corelib4Init5Logic2ex01c5ARocqVerifyHarness?AgentSubmission1B8RT_frame7in_rngsC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:consts_repC5ARocqVerifyHarness?AgentSubmission1B5D_kit8agree_onC5ARocqVerifyHarness?AgentSubmission1B8RT_state4l_SBC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs:inst_cellsC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs9mm_gcellsC5ARocqVerifyHarness?AgentSubmission1B8RT_state3l_TC5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_topC5ARocqVerifyHarness?AgentSubmission1B;R_prim_defs6RIS_ofC45stdpp9bitvector;definitions7Z_to_bvK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell04C5ARocqVerifyHarness?AgentSubmission1B8RT_state5l_TCXK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01C5ARocqVerifyHarness?AgentSubmission1B8R_thread9tsd_cellsK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell02C5ARocqVerifyHarness?AgentSubmission1B5R_m2s9m2s_cellsC5ARocqVerifyHarness?AgentSubmission1B8R_poison8ps_cellsC5ARocqVerifyHarness?AgentSubmission1B;R_setshadow?setshadow_cellsC5ARocqVerifyHarness?AgentSubmission1B8RT_iface=client_constsC5ARocqVerifyHarness?AgentSubmission1B6RT_rep:icells_repK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03C5ARocqVerifyHarness?AgentSubmission1B5D_kit9agree_subC5ARocqVerifyHarness?AgentSubmission1B8R_thread<thread_cellsC5ARocqVerifyHarness?AgentSubmission1B8R_leaves;stack_cellsc5ARocqVerifyHarness?AgentSubmission1B8RT_frame<in_rngs_sameC5ARocqVerifyHarness?AgentSubmission1B5D_kit>rw_cells_agreeC5ARocqVerifyHarness?AgentSubmission1B5D_kit>ro_cells_agreeI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List?Forall_cons_iffK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02c5ARocqVerifyHarness?AgentSubmission1B8RT_frame;consts_rngsC5ARocqVerifyHarness?AgentSubmission3Lib4Step8ro_cellsK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs:i_spacebegC5ARocqVerifyHarness?AgentSubmission1B<R_cache_defs;i_premappedC5ARocqVerifyHarness?AgentSubmission1B8R_thread@g_tsd_key_initedC5ARocqVerifyHarness?AgentSubmission1B8R_thread9g_tsd_keyC5ARocqVerifyHarness?AgentSubmission1B8R_thread7pth_tsdC5ARocqVerifyHarness?AgentSubmission1B8R_threadBg_pthread_tsd_mainC5ARocqVerifyHarness?AgentSubmission1B8R_poisonBg_got_common_flagsC5ARocqVerifyHarness?AgentSubmission1B8R_poison<g_can_poisonC5ARocqVerifyHarness?AgentSubmission1B8R_poisonPg_cf_clear_shadow_mmap_thresholdC5ARocqVerifyHarness?AgentSubmission1B;R_setshadowAg_got_real_memsetC5ARocqVerifyHarness?AgentSubmission1B;R_setshadow=g_real_memsetC5ARocqVerifyHarness?AgentSubmission1B6Layout?off_t_stack_topC5ARocqVerifyHarness?AgentSubmission1B6LayoutEoff_t_stack_switchingC5ARocqVerifyHarness?AgentSubmission1B6LayoutHg_GOT_shadow_offset_cellC5ARocqVerifyHarness?AgentSubmission1B6LayoutOg_shadow_memory_dynamic_addressC5ARocqVerifyHarness?AgentSubmission1B6Layout@g_GOT_detect_uarC5ARocqVerifyHarness?AgentSubmission1B6LayoutOg_detect_stack_use_after_returnC5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_rwC5ARocqVerifyHarness?AgentSubmission1B;TopA_iodefs5io_roC5ARocqVerifyHarness?AgentSubmission1B;R_glue_defs7i_q_maxI5ARocqVerifyHarness?AgentSubmission1B8RT_state7layoutA00C5ARocqVerifyHarness?AgentSubmission1A6Shadow3SHBC5ARocqVerifyHarness?AgentSubmission1B5R_m2s;kHighMemEndC5ARocqVerifyHarness?AgentSubmission1B;R_setshadowAmusl_memset_entryC5ARocqVerifyHarness?AgentSubmission1B6Layout9g_MFHooksC5ARocqVerifyHarness?AgentSubmission1B6Layout<g_asan_flags".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma stk_wmono : forall (m m' : mem) lo hi, stk bsegs m lo hi -> wmono bsegs m m' -> stk bsegs m' lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01bh11ah22H2h31Hh42H0h52H1h62Hah72Hwh83Hw'h91Wh:2_Hh;2a0h<2hih=2loh>1mh?2m'p;1p;4p;2p;3p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000Mp4p710p8g000jj16Tg001Oj1>Tg001mj1;Tg002Pj1@Tg0032j4:Tg003dj21Tg004@j1<Tg004^j2BTg005;j27Tg005WR0j20Tg0062j15Tg006aj1?Tg007Cj2FTg007ej24Tg008?j39Tg0093j3ETg009lj48Tg00:Gj3DTg00;Dj3=Tg00;^j1CTg00<7j3ATf3R1g00<gR2f2R3f1R43Df0R53=#Cp=2AA234==15p=3g00=\#6R6#6#6R7#6#6#6R8#>#;%>7#;R7#@R9[R:g00>AR;P2P1P4P5C:P0g00>_R</13%<6%<8'BR8,1411151753'0P9f6R6%54R=%?7R>C2P9f7R?%53R@1F75RAC3X07,47'0[^1;'0f5RBf4RC592P2PBPCP1C:[P511<C11C81165175B'0P9f9RDP=P>C2P9f:REP@PAC3X07,47'0[^1;'0P011B811?51756'0P9PEP=P>C2P9f;RBP@PAC3X07,47'0[^1;f8RF992DP2PDPFP?C:[P511?811E5175D'0P9f=P=P>C2P9f>RDP@PAC3X07,47'0[^1;f<RG=92B11<B11E8RE11G5175B'0RBP9PDP=P>C2P9f?RDP@PAC3X07,47'0[^1;RG'0P6PEPGP3P1P4P5O2P9PDP=P>C2P9f@R=P@PAC3X07,47'0P0P9P=P@P>C2P9fAR@%51R1PAC3X07,47P9P=P1P>C2P9P@%5CRCPAC3X07,47'0P5P9fBPCP>C2P9fDRC%56R6PAC3X07,47P?P6P4O2P9fCP6P>C2P9PC%5?R?P>C2P9fE%5FPAC3X07,47P5AEC?5C8b8W:W7P4P5O2n2001000000120000000b;X6BX1;C8C8W9W3W5P4P5O2n2001000000121000000W2W4P4P5O2n2001000000121000000W2X<;W=X?:W>o"). Qed.

Lemma shw_rep_wmono : forall (m m' : mem) SB c, shw_rep SB c m -> wmono bsegs m m' -> shw_rep SB c m'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01Fh11Hh22SBh31Uh41Wh51ch61mh72m'p;1p;3p;2p;6p;4g000jj13Tg001Oj18Tg001mj17Tg002Pj1=Tg00?=j3:Tg00@2j24Tg00@gj10Tg00AYj22Tg00B6j25Tg004@j16Tg004^j2<Tg008?j39Tg00Bkj6;Tg009lj4?Tg0032j4>Tg00<gR0f2R1f1R2f0R3C>p=1g00=\#3R4#3#3R5#3#3R6#3#8#7%85#7#=[R5g00>AR7f3R89:23g005Wf4R91412R:#0g00CdR;,2:#0311512#0%64%66'<R6,2:#0519f5R:=909A:98:[P3f6R41498R8#0128;#031f7R815:9#014:9/26#031f8R:=9081484R0#0R9120;#0R;51:1584#0R81206#0R051:f9R6P:P9P;P1P3E;P6P:P8P0P2P3E;C?W4W0W3P2P3O2n2001000000120000000W1X57W2X75W6o"). Qed.

Lemma rw_cells_stk : forall (m : mem) a cs hi, a + Z.of_nat (cells_size cs) = hi -> rw_cells bsegs m a cs -> stk bsegs m a hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h06__sat3h14__x1h24__x2h32H2h47__arithh54__ffh66__sat2h78__varmaph85__with94__x3h:4cstrh;1ih<2Hah=1Wh>4__x4h?1ah@1bhA1EhB1HhC2H0hD2H1hE2HxhF2_HhG2cshH2hihI1mhJ1xhK1zp;1p;2p;3p;4p;6p;7p;8g000jj19Tg001Oj1WTg001mj1VTg002Pj1]Tg00D[j1XTg00AYj20Tg00;Dj34Tg00E;j4aTg00F1j4MTg00Fhj4KTg0032j4FTg004@j1YTg004^j2tTg003dj26Tg005;j27Tg005WR0j22Tg006aj1RTg00GZj1ATg00HSj1CTg0062j1>Tg00<7j3JTg007Cj2bTg007ej2NTg00I3j1ETg00IXj2`Tg00J@j3_Tg00Jdj2^Tg00KEj2LTg00K_j1\Tg00L?j2?Tg00L]j1[Tg00M;j1ZTg00Mfj2ITg00NIj2BTg00Nlj2wTg00ONj2vTg00P:j3uTg00PYj4sTg00QKj1PTg00Qjj2DTg00RSj1rTg00S1j2qTg00SRj3pTg00T;j3TTg00Tdj2oTg00UPj3nTg00V0j4@Tg00VNj1lTg00W3j3STg00WVj3iTg00X9j2;Tg00XVj1hTg00Y4j4=Tg00Y_j3gTg00ZBj6jTg0093j3mTg009lj4HTg00:Gj3OTg00;^j1UTg00Z`j7eTg00[Dj8dTg00[hj7cTf0R1#A#Cp=3g00>_R2/61p=1f3R3g00<gR4f2R5f1R6#>3O;41#Up=8g00>AR7P6g00\LP1C=p=:P6g00]3R8g00]RR9P9g00^2R:P1g00^RFep=5P3P8P9P9P:P5P6P1Gdp=<P7P6g00_2P1C=p=GP5P8P9P9P:P6P1Fcp=QAO461p=kA4561#Up=fg00=\R8#9R;#9R<#9R=#9#9#9R>#WR?#V%W=#VR=#]R@[g00_Y#X%36,05=471P4f4RAP3P5CaP0P4f5RBPAP3CMP4PBPA%33CKP4f6RCPBP3CFP1P4f7RDPCPBCMP4f8REPD%3CCKP0%1E%3D,0E%Y;RF%Y>R>'tRG'6%11RH%3E,71'2P@f;REf:RI/06%R=RJC8[^;7'2P4PIf9PDCFP1%1I%3I,0E/6G%3ERK,71,2HP@f>RLf=RM/06PJC8[^;7'2P0f<R0/0K/6G%30,71,2HP@f?R010L6PJC8[^;7P4PLPMPECFP1%3M,0L/6G%A0RM#CRE,71,2HP@fBRKfARN/06PJC8[^;7f@#116LGRL16N11710'2R0P@fCROP6PJC8fDRP%>55J41b=1RQ54@X@=,N='2[^?7RR'2%EMRM%1ERE1`F>RS172FRT%1>172G[RU[RV%1FRWg00`NRXA_F>6UW<R>%1G\X^<WRWP6g00`j1^2F'LPTeO1RTPUg00aPRX#\RY%XXRZ1?76%[7R[%Z7R\1I72R]1B78R^':,5\R_%R9R9P_C<1w\:R:P1P5g00b<R_g00b\R`'L1v15=4_`dAu726CsR2b5b7b8X17%16\H^17P1fERHPIO2b4b0b6b0b:PLPRPMPEPSPVP>PWPTPUg00c<RE#PRM#P,D7%r8,q71D7M5p71D7E5T75T7g00c['o=nXYRXPZP71?75REP61?73RMC@P[P\1B7;R;%l8,B7R85S7RR1I7F=i7?R?':,5\P9P\1GR^,5\P91:^?,5\C<C<P:P2b5b7b8X17X27X971065/6G1053R?=476165G[[^17^27^97P1%3PPHPOPCPKO5b4b0b6b0b:P51;6KRG%ANRN#E%CN#1PSPVP>PWPTPUPXPZP7P71?7AP5%h7RXC@P6PMC@P[P\1:;^,5\P7P^g00dGRM1B7<R<C=,5\5Q\P9P\1GR<,5\P9Ag7^;R9,:],5\P7P9PMP8C=,5\5Q\C<C<P:P2b5b7b8X17X27X97X>716611713'2A47?A1;53R?#117?A'2[[^17^27^97^>7P1PHfFR?#3fGR8PCPBPPO6b4b0b6b0b:O2P@PO10KGPJC8%AKRK#E%CK#1PSPVP>PWPTPUPYPZP7PEP6PXC@P[AS7;9,G^,5\P:P2b5b7b8X17X271;16,069471^17^27P1fHPDO2b4b0b6b0b:1;5O,0O9475P71;3P,0PP@P?P1PJC8XK7P6P3P1EjP@PHP3PJC8%>ARA,k?=f@J%>B9J48=4@QX@=,N=P1Am?A1CHb=b3b=XE0XJ7CHCHWBWDP6P1O2n2001000000121000000W3WCP6P1O2n2001000000121000000W3WFP6P1O2n2001000000121000000W3WAXH7WGX?7WIo"). Qed.

Lemma wr_at_wmono : forall (m m' : mem) a n, wr_at bsegs m a n -> wmono bsegs m m' -> wr_at bsegs m' a n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01ih12H2h21Hh32H0h42H1h52Hih61Wh71ah81mh92m'h:1np;1p;4p;2p;3g000jj13Tg001Oj1>Tg001mj1;Tg002Pj1?Tg00Fhj4:Tg003dj21Tg00AYj20Tg004@j1<Tg004^j2@Tg005;j24Tg005WR0j22Tg0062j17Tg00:Gj36Tg006aj1ATg00;Dj38Tg00;^j15Tg008?j39Tg009lj4=Tg00=\#3R1#3#3R2#3#3#3R3#>#;%>2#;R2#?R4[R5g00>AR6g00<gR7f3R8f1R9f0R:C:P0g00>_R;f2R<'110<9%<1%<3'@R3'111;:R114:<'2f6R=f4R>/09#7567%A2R2584#5[^06'2f5R?=97>P7P?P>P8C:[P:11;>10?>/1314:?,21f9R>f7R@/09#7567=842#5[^06'2P010=?/1314:=,21f:R?f8R0/09#7567=842#5[^06A97>0P7P>P0P@C:[P:100@/1314:>,21f=R>f;R0/09#7567=842#5[^06f<=97011;0100?/13R314:0,21R1f>10>9#7R>567=842#5[^06R2'2P=P3P2P<P<P>P8P9P:O2O2X51X06C=C=W6W2W4P9P:O2n2001000000120000000W1W3P9P:O2n2001000000121000000W1X:6W7X95W8o"). Qed.

Definition in_rngs (l : list (Z * Z)) (x : Z) : Prop := Exists (fun p => fst p <= x < snd p) l.

Definition consts_rngs (L : layoutA) : list (Z * Z) :=
  [ (i_spacebeg, i_spacebeg + 24); (i_premapped, i_premapped + 1);
    (0xc8a50, 0xc8a58); (0xc8a60, 0xc8a68); (0x161820, 0x161828); (0x163938, 0x163940); (0x1639ac, 0x1639ad);
    (g_tsd_key_inited, g_tsd_key_inited + 1); (g_tsd_key, g_tsd_key + 4); (pth_tsd, pth_tsd + 8);
    (g_pthread_tsd_main, g_pthread_tsd_main + 8); (l_TCX L + 0x98, l_TCX L + 0x98 + 8);
    (0xc8a70, 0xc8a90); (0xd1d78, 0xd1d80); (0xd2a60, 0xd2a78);
    (g_got_real_memset, g_got_real_memset + 8); (g_real_memset, g_real_memset + 8);
    (g_can_poison, g_can_poison + 1); (g_cf_clear_shadow_mmap_threshold, g_cf_clear_shadow_mmap_threshold + 8);
    (l_T L + off_t_stack_top, l_T L + off_t_stack_top + 16); (l_T L + off_t_stack_switching, l_T L + off_t_stack_switching + 1);
    (g_GOT_shadow_offset_cell, g_GOT_shadow_offset_cell + 8); (g_shadow_memory_dynamic_address, g_shadow_memory_dynamic_address + 8);
    (g_GOT_detect_uar, g_GOT_detect_uar + 8); (g_detect_stack_use_after_return, g_detect_stack_use_after_return + 4);
    (l_T L + 0xc60, l_T L + 0xc60 + 1); (0x16399d, 0x16399e); (0x1639a4, 0x1639a5); (0xc8a68, 0xc8a70); (0xc8a98, 0xc8aa0);
    (0xca8e0, 0xca8e8); (0xcf595, 0xcf596); (0xd2a7c, 0xd2a80); (0x1638ca, 0x1638cb); (0xc96e8, 0xc96f0); (0xc9700, 0xc9708);
    (0xc95d8, 0xc95e0); (0xd2a59, 0xd2a5a); (0xca8e8, 0xca8f0); (0xca7a0, 0xca7a8); (0xca890, 0xca898); (0xca778, 0xca780); (0x1639a3, 0x1639a4);
    (0xcf538, 0xcf540); (0xcf540, 0xcf544); (0x153fe2, 0x153fe3); (0xcf578 + 44, 0xcf578 + 48); (0xcf578 + 52, 0xcf578 + 56); (0xcf578 + 85, 0xcf578 + 86);
    (0x604d18 + 16, 0x604d18 + 20); (0xc96c8, 0xc96d0); (0x163840, 0x163848); (0xd15dc, 0xd15dd); (l_TCX L + 8, l_TCX L + 8 + 4);
    (l_T L, l_T L + 8); (0x163848, 0x163850); (0xcea30, 0xcea48); (0xcf5a8, 0xcf5ac);

    (0xc8ab0, 0xc8ab8); (0x163983, 0x163984); (0x16399c, 0x16399d); (0x624fd8, 0x624fe0);

    (0xca7b0, 0xca7c8); (0xcf630, 0xcf638);
    (0xc82d0, 0xc82e0); (0xc8968, 0xc8970); (0xc8a40, 0xc8a50); (0xc96d0, 0xc96e0); (0xc96f0, 0xc9700); (0xc9730, 0xc9740);
    (0xca770, 0xca778); (0xca7d8, 0xca7f0); (0xcf590, 0xcf594); (0x1638fc, 0x1638fd); (0x163c20, 0x163c21);
    (0xca798, 0xca7a0); (0x1639a6, 0x1639a8);

    (0xc96e0, 0xc96e8); (0xc8970, 0xc8978); (0xca828, 0xca830); (0xca810, 0xca818); (0xd15c0, 0xd15c8); (0x1638f2, 0x1638f3);

   (0xca790, 0xca798); (0xca7a8, 0xca7b0);

   (0x1639a5, 0x1639a6) ].

Ltac unfold_consts := unfold i_spacebeg, i_premapped, INST, g_instance, g_got_common_flags, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main,
  g_got_real_memset, g_real_memset, g_can_poison, g_cf_clear_shadow_mmap_threshold, off_t_stack_top, off_t_stack_switching,
  g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
Ltac in_rng_search := unfold in_rngs;
  solve [ repeat (first [ apply Exists_cons_hd; cbn [fst snd]; lia | apply Exists_cons_tl ]) ].

Lemma in_rngs_same : forall l lo hi x, In (lo, hi) l -> lo <= x < hi -> in_rngs l x.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01xh11lh21Ah31Ph41Hh52H0h62Hxh72hih82loh91pp;2p;1p;4p;3g00dnj2>Tg00D[j19Tg00eNj47Tg00enj31Tg003dj24Tg005;j23Tg005WR0j20Tg000MR1j32Tg007ej26Tg00fEj3;Tg0000j35Tg00fgj38Tg009lj4:Tg00gDj4=Tg00g^j2<Tg00>AR2/>2R3#9P2P2f2R4f1R5C7f3R651314651354'0P1p4p710R1f0R7p-0[R8%95R9P0A2457f4R0?174P6P7O1'0X06,66R:[A1675P4P7O1'0X04,64A2645[R;A2064\:A;457P7n2001000000120000000W1W3W2P;^19^38^21P7P3A5227/40A8227,30'0R1X93f6R8P3f79137/01X03P2P2f5R1P0C7R0A1308A5220/46A8220,36'0P4P5C:C=O4b51<14eW6W4X02X72X82W1o"). Qed.

Ltac rng_fast Hx := match type of Hx with ?A <= _ < ?B => apply (in_rngs_same _ A B); [solve [repeat (first [left; reflexivity | right])] | exact Hx] end.

Ltac rwc_frame := eapply rw_cells_agree; [eassumption | eapply agree_sub; [eassumption|] | eassumption];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Ltac roc_frame := eapply ro_cells_agree; [eassumption | eapply agree_sub; [eassumption|]];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Ltac rwc_frameX X := eapply (rw_cells_agree bsegs _ _ _ _ X); [eapply agree_sub; [eassumption|] | eassumption];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].
Ltac roc_frameX X := eapply (ro_cells_agree bsegs _ _ _ _ X); eapply agree_sub; [eassumption|];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Lemma consts_rep_frame : forall L (m m' : mem), consts_rep L m -> agree_on (in_rngs (consts_rngs L)) m m' -> wmono bsegs m m' ->
  consts_rep L m'.
Proof.
  intros L m m' H HA W.
  destruct H as ((I1 & I2) & (G1 & G2 & G3 & G4 & G5) & ((T1 & T2 & T3 & T4) & T5) & (M1 & M2 & M3) & (P1 & PM & (S1 & S2) & P3 & P4)
                 & (K1 & K2) & (C1 & C2 & C3 & C4) & (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & X16 & X17 & X18 & X19 & X20 & X21 & X22 & X23 & X24
                    & X25 & X26 & X27 & X28 & X29 & X30 & X31 & X32 & X33 & X34 & X35 & X36 & X37 & X38 & X39 & X40 & X41 & X42 & X43)).
  assert (M' : m2s_cells m') by (split; [rwc_frame | split; [rwc_frame | rwc_frame]]).
  split; [split; [rwc_frame | rwc_frame]|].
  split; [split; [rwc_frame | split; [rwc_frame | split; [rwc_frame | split; [rwc_frame | rwc_frame]]]]|].
  split; [split; [split; [rwc_frame | split; [rwc_frame | split; [rwc_frame | rwc_frame]]] | rwc_frame]|].
  split; [exact M'|].
  split; [split; [rwc_frame | split; [exact M' | split; [split; [rwc_frame | rwc_frame] | split; [rwc_frame | rwc_frame]]]]|].
  split; [split; [rwc_frame | rwc_frame]|].
  split; [split; [roc_frame | split; [roc_frame | split; [roc_frame | roc_frame]]]|].
  split; [rwc_frameX X1|]. split; [roc_frameX X2|]. split; [roc_frameX X3|]. split; [roc_frameX X4|]. split; [roc_frameX X5|]. split; [roc_frameX X6|].
  split; [roc_frameX X7|]. split; [rwc_frameX X8|]. split; [roc_frameX X9|]. split; [roc_frameX X10|]. split; [roc_frameX X11|]. split; [roc_frameX X12|].
  split; [roc_frameX X13|]. split; [roc_frameX X14|]. split; [roc_frameX X15|]. split; [roc_frameX X16|]. split; [roc_frameX X17|]. split; [roc_frameX X18|].
  split; [rwc_frameX X19|]. split; [rwc_frameX X20|]. split; [rwc_frameX X21|]. split; [rwc_frameX X22|]. split; [rwc_frameX X23|]. split; [rwc_frameX X24|].
  split; [rwc_frameX X25|]. split; [rwc_frameX X26|]. split; [rwc_frameX X27|]. split; [rwc_frameX X28|]. split; [rwc_frameX X29|]. split; [rwc_frameX X30|].
  split; [rwc_frameX X31|].
  split; [exact (stk_wmono m m' _ _ X32 W)|].
  split; [rwc_frameX X33|]. split; [rwc_frameX X34|]. split; [rwc_frameX X35|]. split; [rwc_frameX X36|].
  split; [rwc_frameX X37|]. split; [rwc_frameX X38|]. split; [rwc_frameX X39|]. split; [rwc_frameX X40|]. split; [rwc_frameX X41|].
  unfold io_rw, io_ro in *. split.
  - repeat match goal with X : Forall _ (_ :: _) |- Forall _ (_ :: _) =>
      let Y := fresh "Y" in apply Forall_cons_iff in X as [Y X]; apply Forall_cons; [cbn [fst snd] in Y |- *; rwc_frameX Y|] end.
    apply Forall_nil.
  - repeat match goal with X : Forall _ (_ :: _) |- Forall _ (_ :: _) =>
      let Y := fresh "Y" in apply Forall_cons_iff in X as [Y X]; apply Forall_cons; [cbn [fst snd] in Y |- *; roc_frameX Y|] end.
    apply Forall_nil.
Qed.
