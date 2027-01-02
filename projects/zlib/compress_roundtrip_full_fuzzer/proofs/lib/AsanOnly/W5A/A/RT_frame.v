(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/RT_frame.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Ltac2 kr_t_RT_frame () := "C47Corelib4Init9Datatypes3fstI46Stdlib5Lists4List6Exists00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem2waK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Frame5wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6I_lkit;wview_mrd_AK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem3mrdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees4ZL2W8RtImageA9rta_psegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs2fac:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame9stk_wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7USERWINI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Exists_existsC47Corelib4Init9Datatypes3sndK47Corelib4Init5Logic2ex01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame7in_rngsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit8agree_onC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_prim_defs6RIS_ofC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state5l_TCXK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread9tsd_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_setshadow?setshadow_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep:icells_repK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib5Cells4cell03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit9agree_subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_leaves;stack_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame<in_rngs_sameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit>rw_cells_agreeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5D_kit>ro_cells_agreeI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List?Forall_cons_iffK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_frame;consts_rngsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3Lib4Step8ro_cellsK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_cache_defs:i_spacebegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_cache_defs;i_premappedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread@g_tsd_key_initedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread9g_tsd_keyC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_thread7pth_tsdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_threadBg_pthread_tsd_mainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_poisonBg_got_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_poison<g_can_poisonC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8R_poisonPg_cf_clear_shadow_mmap_thresholdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_setshadowAg_got_real_memsetC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_setshadow=g_real_memsetC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout?off_t_stack_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutEoff_t_stack_switchingC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutHg_GOT_shadow_offset_cellC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutOg_shadow_memory_dynamic_addressC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout@g_GOT_detect_uarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6LayoutOg_detect_stack_use_after_returnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;TopA_iodefs5io_rwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;TopA_iodefs5io_roC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_glue_defs7i_q_maxI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_state7layoutA00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5R_m2s;kHighMemEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;R_setshadowAmusl_memset_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout9g_MFHooksC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6Layout<g_asan_flags".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma stk_wmono : forall (m m' : mem) lo hi, stk asegs m lo hi -> wmono asegs m m' -> stk asegs m' lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01bh11ah22H2h31Hh42H0h52H1h62Hah72Hwh83Hw'h91Wh:2_Hh;2a0h<2hih=2loh>1mh?2m'p;1p;4p;2p;3p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000Mp4p710p8g000jj16Tg001Oj1>Tg001mj1;Tg002Pj1@Tg0032j4:Tg004Gj21Tg004cj1<Tg005Aj2BTg005^j27Tg006:R0j20Tg006Uj15Tg007gj1?Tg008Ij2FTg008kj24Tg009Ej39Tg00:\j3ETg00<<j48Tg00<Wj3DTg00=Tj3=Tg00=nj1CTg00>Gj3ATf3R1g00?ZR2f2R3f1R43Df0R53=#Cp=2AA234==15p=3g00A9#6R6#6#6R7#6#6#6R8#>#;%>7#;R7#@R9[R:g00A^R;P2P1P4P5C:P0g00B<R</13%<6%<8'BR8,1411151753'0P9f6R6%54R=%?7R>C2P9f7R?%53R@1F75RAC3X07,47'0[^1;'0f5RBf4RC592P2PBPCP1C:[P511<C11C81165175B'0P9f9RDP=P>C2P9f:REP@PAC3X07,47'0[^1;'0P011B811?51756'0P9PEP=P>C2P9f;RBP@PAC3X07,47'0[^1;f8RF992DP2PDPFP?C:[P511?811E5175D'0P9f=P=P>C2P9f>RDP@PAC3X07,47'0[^1;f<RG=92B11<B11E8RE11G5175B'0RBP9PDP=P>C2P9f?RDP@PAC3X07,47'0[^1;RG'0P6PEPGP3P1P4P5O2P9PDP=P>C2P9f@R=P@PAC3X07,47'0P0P9P=P@P>C2P9fAR@%51R1PAC3X07,47P9P=P1P>C2P9P@%5CRCPAC3X07,47'0P5P9fBPCP>C2P9fDRC%56R6PAC3X07,47P?P6P4O2P9fCP6P>C2P9PC%5?R?P>C2P9fE%5FPAC3X07,47P5AEC?5C8b8W:W7P4P5O2n2001000000120000000b;X6BX1;C8C8W9W3W5P4P5O2n2001000000121000000W2W4P4P5O2n2001000000121000000W2X<;W=X?:W>o"). Qed.

Lemma shw_rep_wmono : forall (m m' : mem) SB c r, shw_rep SB c r m -> wmono asegs m m' -> shw_rep SB c r m'.
Proof.
  intros m m' SB c r [H1 H2] W. split; eapply stk_wmono; eauto.
Qed.

Lemma rw_cells_stk : forall (m : mem) a cs hi, a + Z.of_nat (cells_size cs) = hi -> rw_cells asegs m a cs -> stk asegs m a hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h06__sat3h14__x1h24__x2h32H2h47__arithh54__ffh66__sat2h78__varmaph85__with94__x3h:4cstrh;1ih<2Hah=1Wh>4__x4h?1ah@1bhA1EhB1HhC2H0hD2H1hE2HxhF2_HhG2cshH2hihI1mhJ1xhK1zp;1p;2p;3p;4p;6p;7p;8g000jj19Tg001Oj1WTg001mj1VTg002Pj1]Tg00K^j1XTg00Fgj20Tg00=Tj34Tg00L>j4aTg00MWj4MTg00O1j4KTg0032j4FTg004cj1YTg005Aj2tTg004Gj26Tg005^j27Tg006:R0j22Tg007gj1RTg00PFj1ATg00Qbj1CTg006Uj1>Tg00>Gj3JTg008Ij2bTg008kj2NTg00RBj1ETg00Rgj2`Tg00SOj3_Tg00T3j2^Tg00TTj2LTg00Tnj1\Tg00UNj2?Tg00Ulj1[Tg00VJj1ZTg00W5j2ITg00WXj2BTg00X;j2wTg00X]j2vTg00YIj3uTg00Yhj4sTg00ZZj1PTg00[9j2DTg00[bj1rTg00\@j2qTg00\aj3pTg00]Jj3TTg00^3j2oTg00^_j3nTg00_?j4@Tg00_]j1lTg00`Bj3STg00`ej3iTg00aHj2;Tg00aej1hTg00bCj4=Tg00bnj3gTg00cQj6jTg00:\j3mTg00<<j4HTg00<Wj3OTg00=nj1UTg00coj7eTg00dSj8dTg00e7j7cTf0R1#A#Cp=3g00B<R2/61p=1f3R3g00?ZR4f2R5f1R6#>3O;41#Up=8g00A^R7P6g00e[P1C=p=:P6g00fBR8g00faR9P9g00gAR:P1g00gaFep=5P3P8P9P9P:P5P6P1Gdp=<P7P6g00hAP1C=p=GP5P8P9P9P:P6P1Fcp=QAO461p=kA4561#Up=fg00A9R8#9R;#9R<#9R=#9#9#9R>#WR?#V%W=#VR=#]R@[g00hh#X%36,05=471P4f4RAP3P5CaP0P4f5RBPAP3CMP4PBPA%33CKP4f6RCPBP3CFP1P4f7RDPCPBCMP4f8REPD%3CCKP0%1E%3D,0E%Y;RF%Y>R>'tRG'6%11RH%3E,71'2P@f;REf:RI/06%R=RJC8[^;7'2P4PIf9PDCFP1%1I%3I,0E/6G%3ERK,71,2HP@f>RLf=RM/06PJC8[^;7'2P0f<R0/0K/6G%30,71,2HP@f?R010L6PJC8[^;7P4PLPMPECFP1%3M,0L/6G%A0RM#CRE,71,2HP@fBRKfARN/06PJC8[^;7f@#116LGRL16N11710'2R0P@fCROP6PJC8fDRP%>55J41b=1RQ54@X@=,N='2[^?7RR'2%EMRM%1ERE1`F>RS172FRT%1>172G[RU[RV%1FRWg00j@RXA_F>6UW<R>%1G\X^<WRWP6g00j\1^2F'LPTeO1RTPUg00kBRX#\RY%XXRZ1?76%[7R[%Z7R\1I72R]1B78R^':,5\R_%R9R9P_C<1w\:R:P1P5g00knR_g00lNR`'L1v15=4_`dAu726CsR2b5b7b8X17%16\H^17P1fERHPIO2b4b0b6b0b:PLPRPMPEPSPVP>PWPTPUg00lnRE#PRM#P,D7%r8,q71D7M5p71D7E5T75T7g00mM'o=nXYRXPZP71?75REP61?73RMC@P[P\1B7;R;%l8,B7R85S7RR1I7F=i7?R?':,5\P9P\1GR^,5\P91:^?,5\C<C<P:P2b5b7b8X17X27X971065/6G1053R?=476165G[[^17^27^97P1%3PPHPOPCPKO5b4b0b6b0b:P51;6KRG%ANRN#E%CN#1PSPVP>PWPTPUPXPZP7P71?7AP5%h7RXC@P6PMC@P[P\1:;^,5\P7P^g00n9RM1B7<R<C=,5\5Q\P9P\1GR<,5\P9Ag7^;R9,:],5\P7P9PMP8C=,5\5Q\C<C<P:P2b5b7b8X17X27X97X>716611713'2A47?A1;53R?#117?A'2[[^17^27^97^>7P1PHfFR?#3fGR8PCPBPPO6b4b0b6b0b:O2P@PO10KGPJC8%AKRK#E%CK#1PSPVP>PWPTPUPYPZP7PEP6PXC@P[AS7;9,G^,5\P:P2b5b7b8X17X271;16,069471^17^27P1fHPDO2b4b0b6b0b:1;5O,0O9475P71;3P,0PP@P?P1PJC8XK7P6P3P1EjP@PHP3PJC8%>ARA,k?=f@J%>B9J48=4@QX@=,N=P1Am?A1CHb=b3b=XE0XJ7CHCHWBWDP6P1O2n2001000000121000000W3WCP6P1O2n2001000000121000000W3WFP6P1O2n2001000000121000000W3WAXH7WGX?7WIo"). Qed.

Lemma wr_at_wmono : forall (m m' : mem) a n, wr_at asegs m a n -> wmono asegs m m' -> wr_at asegs m' a n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01ih12H2h21Hh32H0h42H1h52Hih61Wh71ah81mh92m'h:1np;1p;4p;2p;3g000jj13Tg001Oj1>Tg001mj1;Tg002Pj1?Tg00O1j4:Tg004Gj21Tg00Fgj20Tg004cj1<Tg005Aj2@Tg005^j24Tg006:R0j22Tg006Uj17Tg00<Wj36Tg007gj1ATg00=Tj38Tg00=nj15Tg009Ej39Tg00<<j4=Tg00A9#3R1#3#3R2#3#3#3R3#>#;%>2#;R2#?R4[R5g00A^R6g00?ZR7f3R8f1R9f0R:C:P0g00B<R;f2R<'110<9%<1%<3'@R3'111;:R114:<'2f6R=f4R>/09#7567%A2R2584#5[^06'2f5R?=97>P7P?P>P8C:[P:11;>10?>/1314:?,21f9R>f7R@/09#7567=842#5[^06'2P010=?/1314:=,21f:R?f8R0/09#7567=842#5[^06A97>0P7P>P0P@C:[P:100@/1314:>,21f=R>f;R0/09#7567=842#5[^06f<=97011;0100?/13R314:0,21R1f>10>9#7R>567=842#5[^06R2'2P=P3P2P<P<P>P8P9P:O2O2X51X06C=C=W6W2W4P9P:O2n2001000000120000000W1W3P9P:O2n2001000000121000000W1X:6W7X95W8o"). Qed.

(*            (    F1): symbol + offset for REAL(getcwd)'s range below *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

Definition in_rngs (l : list (Z * Z)) (x : Z) : Prop := Exists (fun p => fst p <= x < snd p) l.

Definition consts_rngs (L : layoutA) : list (Z * Z) :=
  [ (i_spacebeg, i_spacebeg + 24); (i_premapped, i_premapped + 1);
    (0xbe610, 0xbe618); (0xbe620, 0xbe628); (0x157020, 0x157028); (0x159138, 0x159140); (0x1591ac, 0x1591ad);
    (g_tsd_key_inited, g_tsd_key_inited + 1); (g_tsd_key, g_tsd_key + 4); (pth_tsd, pth_tsd + 8);
    (g_pthread_tsd_main, g_pthread_tsd_main + 8); (l_TCX L + 0x98, l_TCX L + 0x98 + 8);
    (0xbe630, 0xbe650); (0xc7578, 0xc7580); (0xc8260, 0xc8278);
    (g_got_real_memset, g_got_real_memset + 8); (g_real_memset, g_real_memset + 8);
    (g_can_poison, g_can_poison + 1); (g_cf_clear_shadow_mmap_threshold, g_cf_clear_shadow_mmap_threshold + 8);
    (l_T L + off_t_stack_top, l_T L + off_t_stack_top + 16); (l_T L + off_t_stack_switching, l_T L + off_t_stack_switching + 1);
    (g_GOT_shadow_offset_cell, g_GOT_shadow_offset_cell + 8); (g_shadow_memory_dynamic_address, g_shadow_memory_dynamic_address + 8);
    (g_GOT_detect_uar, g_GOT_detect_uar + 8); (g_detect_stack_use_after_return, g_detect_stack_use_after_return + 4);
    (l_T L + 0xc60, l_T L + 0xc60 + 1); (0x15919d, 0x15919e); (0x1591a4, 0x1591a5); (0xbe628, 0xbe630); (0xbe658, 0xbe660);
    (0xc04a0, 0xc04a8); (0xc4d95, 0xc4d96); (0xc827c, 0xc8280); (0x1590ca, 0x1590cb); (0xbf2a8, 0xbf2b0); (0xbf2c0, 0xbf2c8);
    (0xbf198, 0xbf1a0); (0xc8259, 0xc825a); (0xc04a8, 0xc04b0); (0xc0360, 0xc0368); (0xc0450, 0xc0458); (0xc0338, 0xc0340); (0x1591a3, 0x1591a4);
    (0xc4d38, 0xc4d40); (0xc4d40, 0xc4d44); (0x1497e2, 0x1497e3); (0xc4d78 + 44, 0xc4d78 + 48); (0xc4d78 + 52, 0xc4d78 + 56); (0xc4d78 + 85, 0xc4d78 + 86);
    (0x5fa550 + 16, 0x5fa550 + 20); (0xbf288, 0xbf290); (0x159040, 0x159048); (0xc6ddc, 0xc6ddd); (l_TCX L + 8, l_TCX L + 8 + 4);
    (l_T L, l_T L + 8); (0x159048, 0x159050); (0xc4230, 0xc4248); (0xc4da8, 0xc4dac);

    (0xbe670, 0xbe678); (0x159183, 0x159184); (0x15919c, 0x15919d); (0x5fa858, 0x5fa860);

    (0xc0370, 0xc0380); (0xc4e30, 0xc4e38);
    (0xbdea0, 0xbdeb0); (0xbe528, 0xbe530); (0xbe600, 0xbe610); (0xbf290, 0xbf2a0); (0xbf2b0, 0xbf2c0); (0xbf2f0, 0xbf300);
    (0xc0330, 0xc0338); (0xc0390, 0xc03a8); (0xc4d90, 0xc4d94); (0x1590fc, 0x1590fd); (0x159420, 0x159421);
    (0xc0350, 0xc0360); (0x1591a6, 0x1591a8);

    (0xbf2a0, 0xbf2a8); (0xbe530, 0xbe538); (0xc03e8, 0xc03f0); (0xc03d0, 0xc03d8); (0xc6dc0, 0xc6dc8); (0x1590f2, 0x1590f3);

   (0xc0368, 0xc0370);

   (0x1591a5, 0x1591a6);

   (*         (gzio k1r RT edition, HSE): REAL(strerror)'s io_ro row *)
   (0xc03c8, 0xc03d0);

   (*            (team-lead     F1): REAL(getcwd)'s io_ro row *)
   ((symaddr
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtSymsA.s__ZN14__interception11real_getcwdE
     + 0x0)), (symaddr
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtSymsA.s__ZN14__interception11real_getcwdE
     + 0x8))) ].

Ltac unfold_consts := unfold i_spacebeg, i_premapped, INST, g_instance, g_got_common_flags, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main,
  g_got_real_memset, g_real_memset, g_can_poison, g_cf_clear_shadow_mmap_threshold, off_t_stack_top, off_t_stack_switching,
  g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
Ltac in_rng_search := unfold in_rngs;
  solve [ repeat (first [ apply Exists_cons_hd; cbn [fst snd]; lia | apply Exists_cons_tl ]) ].

Lemma in_rngs_same : forall l lo hi x, In (lo, hi) l -> lo <= x < hi -> in_rngs l x.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01xh11lh21Ah31Ph41Hh52H0h62Hxh72hih82loh91pp;2p;1p;4p;3g00n`j2>Tg00K^j19Tg00o@j47Tg00o`j31Tg004Gj24Tg005^j23Tg006:R0j20Tg000MR1j32Tg008kj26Tg0107j3;Tg0000j35Tg010Yj38Tg00<<j4:Tg0116j4=Tg011Pj2<Tg00A^R2/>2R3#9P2P2f2R4f1R5C7f3R651314651354'0P1p4p710R1f0R7p-0[R8%95R9P0A2457f4R0?174P6P7O1'0X06,66R:[A1675P4P7O1'0X04,64A2645[R;A2064\:A;457P7n2001000000120000000W1W3W2P;^19^38^21P7P3A5227/40A8227,30'0R1X93f6R8P3f79137/01X03P2P2f5R1P0C7R0A1308A5220/46A8220,36'0P4P5C:C=O4b51<14eW6W4X02X72X82W1o"). Qed.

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
