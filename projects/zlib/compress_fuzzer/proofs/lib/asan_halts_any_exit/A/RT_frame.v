
                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (compress) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface R_sizeclass R_cache_defs R_prim_defs R_thread R_m2s
  R_poison R_setshadow R_leaves R_glue_defs RT_state RT_rep D_kit I_lkit TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_frame () := "C47Corelib4Init9Datatypes3fstI46Stdlib5Lists4List6Exists00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Mem2waK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6I_lkit;wview_mrd_AK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Mem3mrdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep7shw_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs2rbC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs2fac99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_frame9stk_wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7USERWINI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201I99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Exists_existsC47Corelib4Init9Datatypes3sndK47Corelib4Init5Logic2ex01c99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_frame7in_rngsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep:consts_repC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5D_kit8agree_onC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state4l_SBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs:inst_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs9mm_gcellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state3l_TC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5l_topC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_prim_defs6RIS_ofC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell04C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state5l_TCXK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread9tsd_cellsK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5R_m2s9m2s_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_poison8ps_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_setshadow?setshadow_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_iface=client_constsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6RT_rep:icells_repK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell03C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5D_kit9agree_subC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread<thread_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_leaves;stack_cellsc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_frame<in_rngs_sameC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5D_kit>rw_cells_agreeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5D_kit>ro_cells_agreeI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List?Forall_cons_iffK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02c99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_frame;consts_rngsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs:i_spacebegC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A<R_cache_defs;i_premappedC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread@g_tsd_key_initedC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread9g_tsd_keyC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_thread7pth_tsdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_threadBg_pthread_tsd_mainC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_poisonBg_got_common_flagsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_poison<g_can_poisonC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8R_poisonPg_cf_clear_shadow_mmap_thresholdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_setshadowAg_got_real_memsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_setshadow=g_real_memsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Layout?off_t_stack_topC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6LayoutEoff_t_stack_switchingC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6LayoutHg_GOT_shadow_offset_cellC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6LayoutOg_shadow_memory_dynamic_addressC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Layout@g_GOT_detect_uarC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6LayoutOg_detect_stack_use_after_returnC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;TopA_iodefs5io_rwC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;TopA_iodefs5io_roC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_glue_defs7i_q_maxI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A8RT_state7layoutA00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A5R_m2s;kHighMemEndC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A;R_setshadowAmusl_memset_entryC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Layout9g_MFHooksC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1A6Layout<g_asan_flags".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma stk_wmono : forall (m m' : mem) lo hi, stk asegs m lo hi -> wmono asegs m m' -> stk asegs m' lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01bh11ah22H2h31Hh42H0h52H1h62Hah72Hwh83Hw'h91Wh:2_Hh;2a0h<2hih=2loh>1mh?2m'p;1p;4p;2p;3p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000Mp4p710p8g000jj16Tg001Oj1>Tg001mj1;Tg002Pj1@Tg0032j4:Tg004@j21Tg004\j1<Tg005:j2BTg005Wj27Tg0063R0j20Tg006Nj15Tg007Yj1?Tg008;j2FTg008]j24Tg0097j39Tg00:Gj3ETg00;\j48Tg00<7j3DTg00=4j3=Tg00=Nj1CTg00=gj3ATf3R1g00?3R2f2R3f1R43Df0R53=#Cp=2AA234==15p=3g00@D#6R6#6#6R7#6#6#6R8#>#;%>7#;R7#@R9[R:g00@iR;P2P1P4P5C:P0g00AGR</13%<6%<8'BR8,1411151753'0P9f6R6%54R=%?7R>C2P9f7R?%53R@1F75RAC3X07,47'0[^1;'0f5RBf4RC592P2PBPCP1C:[P511<C11C81165175B'0P9f9RDP=P>C2P9f:REP@PAC3X07,47'0[^1;'0P011B811?51756'0P9PEP=P>C2P9f;RBP@PAC3X07,47'0[^1;f8RF992DP2PDPFP?C:[P511?811E5175D'0P9f=P=P>C2P9f>RDP@PAC3X07,47'0[^1;f<RG=92B11<B11E8RE11G5175B'0RBP9PDP=P>C2P9f?RDP@PAC3X07,47'0[^1;RG'0P6PEPGP3P1P4P5O2P9PDP=P>C2P9f@R=P@PAC3X07,47'0P0P9P=P@P>C2P9fAR@%51R1PAC3X07,47P9P=P1P>C2P9P@%5CRCPAC3X07,47'0P5P9fBPCP>C2P9fDRC%56R6PAC3X07,47P?P6P4O2P9fCP6P>C2P9PC%5?R?P>C2P9fE%5FPAC3X07,47P5AEC?5C8b8W:W7P4P5O2n2001000000120000000b;X6BX1;C8C8W9W3W5P4P5O2n2001000000121000000W2W4P4P5O2n2001000000121000000W2X<;W=X?:W>o"). Qed.

Lemma shw_rep_wmono : forall (m m' : mem) SB c, shw_rep SB c m -> wmono asegs m m' -> shw_rep SB c m'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01Fh11Hh22SBh31Uh41Wh51ch61mh72m'p;1p;3p;2p;6p;4g000jj13Tg001Oj18Tg001mj17Tg002Pj1=Tg00Aej3:Tg00C6j24Tg00DGj10Tg00EUj22Tg00F2j25Tg004\j16Tg005:j2<Tg0097j39Tg00GCj6;Tg00;\j4?Tg0032j4>Tg00?3R0f2R1f1R2f0R3C>p=1g00@D#3R4#3#3R5#3#3R6#3#8#7%85#7#=[R5g00@iR7f3R89:23g0063f4R91412R:#0g00HXR;,2:#0311512#0%64%66'<R6,2:#0519f5R:=909A:98:[P3f6R41498R8#0128;#031f7R815:9#014:9/26#031f8R:=9081484R0#0R9120;#0R;51:1584#0R81206#0R051:f9R6P:P9P;P1P3E;P6P:P8P0P2P3E;C?W4W0W3P2P3O2n2001000000120000000W1X57W2X75W6o"). Qed.

Lemma rw_cells_stk : forall (m : mem) a cs hi, a + Z.of_nat (cells_size cs) = hi -> rw_cells asegs m a cs -> stk asegs m a hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h06__sat3h14__x1h24__x2h32H2h47__arithh54__ffh66__sat2h78__varmaph85__with94__x3h:4cstrh;1ih<2Hah=1Wh>4__x4h?1ah@1bhA1EhB1HhC2H0hD2H1hE2HxhF2_HhG2cshH2hihI1mhJ1xhK1zp;1p;2p;3p;4p;6p;7p;8g000jj19Tg001Oj1WTg001mj1VTg002Pj1]Tg00Ikj1XTg00EUj20Tg00=4j34Tg00JKj4aTg00K]j4MTg00M0j4KTg0032j4FTg004\j1YTg005:j2tTg004@j26Tg005Wj27Tg0063R0j22Tg007Yj1RTg00N>j1ATg00OSj1CTg006Nj1>Tg00=gj3JTg008;j2bTg008]j2NTg00P3j1ETg00PXj2`Tg00Q@j3_Tg00Qdj2^Tg00REj2LTg00R_j1\Tg00S?j2?Tg00S]j1[Tg00T;j1ZTg00Tfj2ITg00UIj2BTg00Ulj2wTg00VNj2vTg00W:j3uTg00WYj4sTg00XKj1PTg00Xjj2DTg00YSj1rTg00Z1j2qTg00ZRj3pTg00[;j3TTg00[dj2oTg00\Pj3nTg00]0j4@Tg00]Nj1lTg00^3j3STg00^Vj3iTg00_9j2;Tg00_Vj1hTg00`4j4=Tg00`_j3gTg00aBj6jTg00:Gj3mTg00;\j4HTg00<7j3OTg00=Nj1UTg00a`j7eTg00bDj8dTg00bhj7cTf0R1#A#Cp=3g00AGR2/61p=1f3R3g00?3R4f2R5f1R6#>3O;41#Up=8g00@iR7P6g00cLP1C=p=:P6g00d3R8g00dRR9P9g00e2R:P1g00eRFep=5P3P8P9P9P:P5P6P1Gdp=<P7P6g00f2P1C=p=GP5P8P9P9P:P6P1Fcp=QAO461p=kA4561#Up=fg00@DR8#9R;#9R<#9R=#9#9#9R>#WR?#V%W=#VR=#]R@[g00fY#X%36,05=471P4f4RAP3P5CaP0P4f5RBPAP3CMP4PBPA%33CKP4f6RCPBP3CFP1P4f7RDPCPBCMP4f8REPD%3CCKP0%1E%3D,0E%Y;RF%Y>R>'tRG'6%11RH%3E,71'2P@f;REf:RI/06%R=RJC8[^;7'2P4PIf9PDCFP1%1I%3I,0E/6G%3ERK,71,2HP@f>RLf=RM/06PJC8[^;7'2P0f<R0/0K/6G%30,71,2HP@f?R010L6PJC8[^;7P4PLPMPECFP1%3M,0L/6G%A0RM#CRE,71,2HP@fBRKfARN/06PJC8[^;7f@#116LGRL16N11710'2R0P@fCROP6PJC8fDRP%>55J41b=1RQ54@X@=,N='2[^?7RR'2%EMRM%1ERE1`F>RS172FRT%1>172G[RU[RV%1FRWg00gjRXA_F>6UW<R>%1G\X^<WRWP6g00hF1^2F'LPTeO1RTPUg00hlRX#\RY%XXRZ1?76%[7R[%Z7R\1I72R]1B78R^':,5\R_%R9R9P_C<1w\:R:P1P5g00iXR_g00j8R`'L1v15=4_`dAu726CsR2b5b7b8X17%16\H^17P1fERHPIO2b4b0b6b0b:PLPRPMPEPSPVP>PWPTPUg00jXRE#PRM#P,D7%r8,q71D7M5p71D7E5T75T7g00k7'o=nXYRXPZP71?75REP61?73RMC@P[P\1B7;R;%l8,B7R85S7RR1I7F=i7?R?':,5\P9P\1GR^,5\P91:^?,5\C<C<P:P2b5b7b8X17X27X971065/6G1053R?=476165G[[^17^27^97P1%3PPHPOPCPKO5b4b0b6b0b:P51;6KRG%ANRN#E%CN#1PSPVP>PWPTPUPXPZP7P71?7AP5%h7RXC@P6PMC@P[P\1:;^,5\P7P^g00kcRM1B7<R<C=,5\5Q\P9P\1GR<,5\P9Ag7^;R9,:],5\P7P9PMP8C=,5\5Q\C<C<P:P2b5b7b8X17X27X97X>716611713'2A47?A1;53R?#117?A'2[[^17^27^97^>7P1PHfFR?#3fGR8PCPBPPO6b4b0b6b0b:O2P@PO10KGPJC8%AKRK#E%CK#1PSPVP>PWPTPUPYPZP7PEP6PXC@P[AS7;9,G^,5\P:P2b5b7b8X17X271;16,069471^17^27P1fHPDO2b4b0b6b0b:1;5O,0O9475P71;3P,0PP@P?P1PJC8XK7P6P3P1EjP@PHP3PJC8%>ARA,k?=f@J%>B9J48=4@QX@=,N=P1Am?A1CHb=b3b=XE0XJ7CHCHWBWDP6P1O2n2001000000121000000W3WCP6P1O2n2001000000121000000W3WFP6P1O2n2001000000121000000W3WAXH7WGX?7WIo"). Qed.

Lemma wr_at_wmono : forall (m m' : mem) a n, wr_at asegs m a n -> wmono asegs m m' -> wr_at asegs m' a n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01ih12H2h21Hh32H0h42H1h52Hih61Wh71ah81mh92m'h:1np;1p;4p;2p;3g000jj13Tg001Oj1>Tg001mj1;Tg002Pj1?Tg00M0j4:Tg004@j21Tg00EUj20Tg004\j1<Tg005:j2@Tg005Wj24Tg0063R0j22Tg006Nj17Tg00<7j36Tg007Yj1ATg00=4j38Tg00=Nj15Tg0097j39Tg00;\j4=Tg00@D#3R1#3#3R2#3#3#3R3#>#;%>2#;R2#?R4[R5g00@iR6g00?3R7f3R8f1R9f0R:C:P0g00AGR;f2R<'110<9%<1%<3'@R3'111;:R114:<'2f6R=f4R>/09#7567%A2R2584#5[^06'2f5R?=97>P7P?P>P8C:[P:11;>10?>/1314:?,21f9R>f7R@/09#7567=842#5[^06'2P010=?/1314:=,21f:R?f8R0/09#7567=842#5[^06A97>0P7P>P0P@C:[P:100@/1314:>,21f=R>f;R0/09#7567=842#5[^06f<=97011;0100?/13R314:0,21R1f>10>9#7R>567=842#5[^06R2'2P=P3P2P<P<P>P8P9P:O2O2X51X06C=C=W6W2W4P9P:O2n2001000000120000000W1W3P9P:O2n2001000000121000000W1X:6W7X95W8o"). Qed.

Definition in_rngs (l : list (Z * Z)) (x : Z) : Prop := Exists (fun p => fst p <= x < snd p) l.

Definition consts_rngs (L : layoutA) : list (Z * Z) :=
  [ (i_spacebeg, i_spacebeg + 24); (i_premapped, i_premapped + 1);
    (0xbb9b0, 0xbb9b8); (0xbb9c0, 0xbb9c8); (0x1543a0, 0x1543a8); (0x1564b8, 0x1564c0); (0x15652c, 0x15652d);
    (g_tsd_key_inited, g_tsd_key_inited + 1); (g_tsd_key, g_tsd_key + 4); (pth_tsd, pth_tsd + 8);
    (g_pthread_tsd_main, g_pthread_tsd_main + 8); (l_TCX L + 0x98, l_TCX L + 0x98 + 8);
    (0xbb9d0, 0xbb9f0); (0xc48f8, 0xc4900); (0xc55e0, 0xc55f8);
    (g_got_real_memset, g_got_real_memset + 8); (g_real_memset, g_real_memset + 8);
    (g_can_poison, g_can_poison + 1); (g_cf_clear_shadow_mmap_threshold, g_cf_clear_shadow_mmap_threshold + 8);
    (l_T L + off_t_stack_top, l_T L + off_t_stack_top + 16); (l_T L + off_t_stack_switching, l_T L + off_t_stack_switching + 1);
    (g_GOT_shadow_offset_cell, g_GOT_shadow_offset_cell + 8); (g_shadow_memory_dynamic_address, g_shadow_memory_dynamic_address + 8);
    (g_GOT_detect_uar, g_GOT_detect_uar + 8); (g_detect_stack_use_after_return, g_detect_stack_use_after_return + 4);
    (l_T L + 0xc60, l_T L + 0xc60 + 1); (0x15651d, 0x15651e); (0x156524, 0x156525); (0xbb9c8, 0xbb9d0); (0xbb9f8, 0xbba00);
    (0xbd838, 0xbd840); (0xc2115, 0xc2116); (0xc55fc, 0xc5600); (0x15644a, 0x15644b); (0xbc648, 0xbc650); (0xbc660, 0xbc668);
    (0xbc538, 0xbc540); (0xc55d9, 0xc55da); (0xbd840, 0xbd848); (0xbd700, 0xbd708); (0xbd7e8, 0xbd7f0); (0xbd6d8, 0xbd6e0); (0x156523, 0x156524);
    (0xc20b8, 0xc20c0); (0xc20c0, 0xc20c4); (0x146b62, 0x146b63); (0xc20f8 + 44, 0xc20f8 + 48); (0xc20f8 + 52, 0xc20f8 + 56); (0xc20f8 + 85, 0xc20f8 + 86);
    (0x5f78d8 + 16, 0x5f78d8 + 20); (0xbc628, 0xbc630); (0x1563c0, 0x1563c8); (0xc415c, 0xc415d); (l_TCX L + 8, l_TCX L + 8 + 4);
    (l_T L, l_T L + 8); (0x1563c8, 0x1563d0); (0xc15b0, 0xc15c8); (0xc2128, 0xc212c);

    (0xbba10, 0xbba18); (0x156503, 0x156504); (0x15651c, 0x15651d); (0x617b98, 0x617ba0);

    (0xbd710, 0xbd720); (0xc21b0, 0xc21b8);
    (0xbb238, 0xbb248); (0xbb8c8, 0xbb8d0); (0xbb9a0, 0xbb9b0); (0xbc630, 0xbc640); (0xbc650, 0xbc660); (0xbc690, 0xbc6a0);
    (0xbd6d0, 0xbd6d8); (0xbd730, 0xbd748); (0xc2110, 0xc2114); (0x15647c, 0x15647d); (0x1567a0, 0x1567a1);
    (0xbd6f0, 0xbd700); (0x156526, 0x156528);

    (0xbc640, 0xbc648); (0xbb8d0, 0xbb8d8); (0xbd780, 0xbd788); (0xbd768, 0xbd770); (0xc4140, 0xc4148); (0x156472, 0x156473) ].

Ltac unfold_consts := unfold i_spacebeg, i_premapped, INST, g_instance, g_got_common_flags, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main,
  g_got_real_memset, g_real_memset, g_can_poison, g_cf_clear_shadow_mmap_threshold, off_t_stack_top, off_t_stack_switching,
  g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
Ltac in_rng_search := unfold in_rngs;
  solve [ repeat (first [ apply Exists_cons_hd; cbn [fst snd]; lia | apply Exists_cons_tl ]) ].

Lemma in_rngs_same : forall l lo hi x, In (lo, hi) l -> lo <= x < hi -> in_rngs l x.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01xh11lh21Ah31Ph41Hh52H0h62Hxh72hih82loh91pp;2p;1p;4p;3g00lJj2>Tg00Ikj19Tg00ljj47Tg00mJj31Tg004@j24Tg005Wj23Tg0063R0j20Tg000MR1j32Tg008]j26Tg00maj3;Tg0000j35Tg00nCj38Tg00;\j4:Tg00n`j4=Tg00o:j2<Tg00@iR2/>2R3#9P2P2f2R4f1R5C7f3R651314651354'0P1p4p710R1f0R7p-0[R8%95R9P0A2457f4R0?174P6P7O1'0X06,66R:[A1675P4P7O1'0X04,64A2645[R;A2064\:A;457P7n2001000000120000000W1W3W2P;^19^38^21P7P3A5227/40A8227,30'0R1X93f6R8P3f79137/01X03P2P2f5R1P0C7R0A1308A5220/46A8220,36'0P4P5C:C=O4b51<14eW6W4X02X72X82W1o"). Qed.

Ltac rng_fast Hx := match type of Hx with ?A <= _ < ?B => apply (in_rngs_same _ A B); [solve [repeat (first [left; reflexivity | right])] | exact Hx] end.

Ltac rwc_frame := eapply rw_cells_agree; [eassumption | eapply agree_sub; [eassumption|] | eassumption];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Ltac roc_frame := eapply ro_cells_agree; [eassumption | eapply agree_sub; [eassumption|]];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Ltac rwc_frameX X := eapply (rw_cells_agree asegs _ _ _ _ X); [eapply agree_sub; [eassumption|] | eassumption];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].
Ltac roc_frameX X := eapply (ro_cells_agree asegs _ _ _ _ X); eapply agree_sub; [eassumption|];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [cells_size csize Nat.add] in Hx; unfold consts_rngs; unfold_consts; first [rng_fast Hx | in_rng_search].

Lemma consts_rep_frame : forall L (m m' : mem), consts_rep L m -> agree_on (in_rngs (consts_rngs L)) m m' -> wmono asegs m m' ->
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
