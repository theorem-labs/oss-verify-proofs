(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                                     the B twin of                  (md5         ), merged 3-way over the B text                  (md5         ) with base                  (md5         ), by the               rename. *)
(* w5b-carry (          ): A/RT_frame.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/RT_frame.v, source md5                                 , mover md5                                 , kr md5                                  *)
(* kreplay_r: registers renamed (both-p3) *)
(* reloc-w5rta                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Ltac2 kr_t_RT_frame () := "C47Corelib4Init9Datatypes3fstI46Stdlib5Lists4List6Exists00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem2waK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Frame5wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6I_lkit;wview_mrd_AK47Corelib4Init5Logic3and01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem3mrdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees4ZL2W8RtImageB9rtb_psegsK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep7shw_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2rbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs2fac:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame9stk_wmonoC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7USERWINI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Exists_existsC47Corelib4Init9Datatypes3sndK47Corelib4Init5Logic2ex01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame7in_rngsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:consts_repC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5D_kit8agree_onC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4l_SBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs:inst_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs9mm_gcellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3l_TC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_prim_defs6RIS_ofC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell04C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_TCXK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread9tsd_cellsK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s9m2s_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison8ps_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_setshadow?setshadow_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_iface=client_constsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep:icells_repK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5Cells4cell03C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5D_kit9agree_subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread<thread_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_leaves;stack_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame<in_rngs_sameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5D_kit>rw_cells_agreeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5D_kit>ro_cells_agreeI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List?Forall_cons_iffK47Corelib5Lists7ListDef6Forall01K47Corelib5Lists7ListDef6Forall02c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_frame;consts_rngsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib4Step8ro_cellsK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs:i_spacebegC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<R_cache_defs;i_premappedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread@g_tsd_key_initedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread9g_tsd_keyC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_thread7pth_tsdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_threadBg_pthread_tsd_mainC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poisonBg_got_common_flagsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poison<g_can_poisonC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8R_poisonPg_cf_clear_shadow_mmap_thresholdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_setshadowAg_got_real_memsetC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_setshadow=g_real_memsetC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout?off_t_stack_topC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutEoff_t_stack_switchingC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutHg_GOT_shadow_offset_cellC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutOg_shadow_memory_dynamic_addressC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout@g_GOT_detect_uarC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6LayoutOg_detect_stack_use_after_returnC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_rwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;TopA_iodefs5io_roC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_glue_defs7i_q_maxI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7layoutA00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees1A6Shadow3SHBC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A5R_m2s;kHighMemEndC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A;R_setshadowAmusl_memset_entryC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout9g_MFHooksC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6Layout<g_asan_flags".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma stk_wmono : forall (m m' : mem) lo hi, stk asegs m lo hi -> wmono asegs m m' -> stk asegs m' lo hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01bh11ah22H2h31Hh42H0h52H1h62Hah72Hwh83Hw'h91Wh:2_Hh;2a0h<2hih=2loh>1mh?2m'p;1p;4p;2p;3p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000Mp4p710p8g000jj16Tg001Oj1>Tg001mj1;Tg002Pj1@Tg0032j4:Tg004Mj21Tg004ij1<Tg005Gj2BTg005dj27Tg006@R0j20Tg006[j15Tg0083j1?Tg008Uj2FTg0097j24Tg009Qj39Tg00:nj3ETg00<Tj48Tg00<oj3DTg00=lj3=Tg00>Fj1CTg00>_j3ATf3R1g00@8R2f2R3f1R43Df0R53=#Cp=2AA234==15p=3g00A]#6R6#6#6R7#6#6#6R8#>#;%>7#;R7#@R9[R:g00BBR;P2P1P4P5C:P0g00B`R</13%<6%<8'BR8,1411151753'0P9f6R6%54R=%?7R>C2P9f7R?%53R@1F75RAC3X07,47'0[^1;'0f5RBf4RC592P2PBPCP1C:[P511<C11C81165175B'0P9f9RDP=P>C2P9f:REP@PAC3X07,47'0[^1;'0P011B811?51756'0P9PEP=P>C2P9f;RBP@PAC3X07,47'0[^1;f8RF992DP2PDPFP?C:[P511?811E5175D'0P9f=P=P>C2P9f>RDP@PAC3X07,47'0[^1;f<RG=92B11<B11E8RE11G5175B'0RBP9PDP=P>C2P9f?RDP@PAC3X07,47'0[^1;RG'0P6PEPGP3P1P4P5O2P9PDP=P>C2P9f@R=P@PAC3X07,47'0P0P9P=P@P>C2P9fAR@%51R1PAC3X07,47P9P=P1P>C2P9P@%5CRCPAC3X07,47'0P5P9fBPCP>C2P9fDRC%56R6PAC3X07,47P?P6P4O2P9fCP6P>C2P9PC%5?R?P>C2P9fE%5FPAC3X07,47P5AEC?5C8b8W:W7P4P5O2n2001000000120000000b;X6BX1;C8C8W9W3W5P4P5O2n2001000000121000000W2W4P4P5O2n2001000000121000000W2X<;W=X?:W>o"). Qed.

Lemma shw_rep_wmono : forall (m m' : mem) SB c r, shw_rep SB c r m -> wmono asegs m m' -> shw_rep SB c r m'.
Proof.
  intros m m' SB c r [H1 H2] W. split; eapply stk_wmono; eauto.
Qed.

Lemma rw_cells_stk : forall (m : mem) a cs hi, a + Z.of_nat (cells_size cs) = hi -> rw_cells asegs m a cs -> stk asegs m a hi.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h06__sat3h14__x1h24__x2h32H2h47__arithh54__ffh66__sat2h78__varmaph85__with94__x3h:4cstrh;1ih<2Hah=1Wh>4__x4h?1ah@1bhA1EhB1HhC2H0hD2H1hE2HxhF2_HhG2cshH2hihI1mhJ1xhK1zp;1p;2p;3p;4p;6p;7p;8g000jj19Tg001Oj1WTg001mj1VTg002Pj1]Tg00Lfj1XTg00G]j20Tg00=lj34Tg00MFj4aTg00Nej4MTg00PEj4KTg0032j4FTg004ij1YTg005Gj2tTg004Mj26Tg005dj27Tg006@R0j22Tg0083j1RTg00Q`j1ATg00SBj1CTg006[j1>Tg00>_j3JTg008Uj2bTg0097j2NTg00Sbj1ETg00TGj2`Tg00Toj3_Tg00USj2^Tg00V4j2LTg00VNj1\Tg00Vnj2?Tg00WLj1[Tg00Wjj1ZTg00XUj2ITg00Y8j2BTg00Y[j2wTg00Z=j2vTg00Zij3uTg00[Hj4sTg00\:j1PTg00\Yj2DTg00]Bj1rTg00]`j2qTg00^Aj3pTg00^jj3TTg00_Sj2oTg00`?j3nTg00`_j4@Tg00a=j1lTg00abj3STg00bEj3iTg00bhj2;Tg00cEj1hTg00ccj4=Tg00dNj3gTg00e1j6jTg00:nj3mTg00<Tj4HTg00<oj3OTg00>Fj1UTg00eOj7eTg00f3j8dTg00fWj7cTf0R1#A#Cp=3g00B`R2/61p=1f3R3g00@8R4f2R5f1R6#>3O;41#Up=8g00BBR7P6g00g;P1C=p=:P6g00gbR8g00hAR9P9g00haR:P1g00iAFep=5P3P8P9P9P:P5P6P1Gdp=<P7P6g00iaP1C=p=GP5P8P9P9P:P6P1Fcp=QAO461p=kA4561#Up=fg00A]R8#9R;#9R<#9R=#9#9#9R>#WR?#V%W=#VR=#]R@[g00jH#X%36,05=471P4f4RAP3P5CaP0P4f5RBPAP3CMP4PBPA%33CKP4f6RCPBP3CFP1P4f7RDPCPBCMP4f8REPD%3CCKP0%1E%3D,0E%Y;RF%Y>R>'tRG'6%11RH%3E,71'2P@f;REf:RI/06%R=RJC8[^;7'2P4PIf9PDCFP1%1I%3I,0E/6G%3ERK,71,2HP@f>RLf=RM/06PJC8[^;7'2P0f<R0/0K/6G%30,71,2HP@f?R010L6PJC8[^;7P4PLPMPECFP1%3M,0L/6G%A0RM#CRE,71,2HP@fBRKfARN/06PJC8[^;7f@#116LGRL16N11710'2R0P@fCROP6PJC8fDRP%>55J41b=1RQ54@X@=,N='2[^?7RR'2%EMRM%1ERE1`F>RS172FRT%1>172G[RU[RV%1FRWg00kfRXA_F>6UW<R>%1G\X^<WRWP6g00lB1^2F'LPTeO1RTPUg00lhRX#\RY%XXRZ1?76%[7R[%Z7R\1I72R]1B78R^':,5\R_%R9R9P_C<1w\:R:P1P5g00mTR_g00n4R`'L1v15=4_`dAu726CsR2b5b7b8X17%16\H^17P1fERHPIO2b4b0b6b0b:PLPRPMPEPSPVP>PWPTPUg00nTRE#PRM#P,D7%r8,q71D7M5p71D7E5T75T7g00o3'o=nXYRXPZP71?75REP61?73RMC@P[P\1B7;R;%l8,B7R85S7RR1I7F=i7?R?':,5\P9P\1GR^,5\P91:^?,5\C<C<P:P2b5b7b8X17X27X971065/6G1053R?=476165G[[^17^27^97P1%3PPHPOPCPKO5b4b0b6b0b:P51;6KRG%ANRN#E%CN#1PSPVP>PWPTPUPXPZP7P71?7AP5%h7RXC@P6PMC@P[P\1:;^,5\P7P^g00o_RM1B7<R<C=,5\5Q\P9P\1GR<,5\P9Ag7^;R9,:],5\P7P9PMP8C=,5\5Q\C<C<P:P2b5b7b8X17X27X97X>716611713'2A47?A1;53R?#117?A'2[[^17^27^97^>7P1PHfFR?#3fGR8PCPBPPO6b4b0b6b0b:O2P@PO10KGPJC8%AKRK#E%CK#1PSPVP>PWPTPUPYPZP7PEP6PXC@P[AS7;9,G^,5\P:P2b5b7b8X17X271;16,069471^17^27P1fHPDO2b4b0b6b0b:1;5O,0O9475P71;3P,0PP@P?P1PJC8XK7P6P3P1EjP@PHP3PJC8%>ARA,k?=f@J%>B9J48=4@QX@=,N=P1Am?A1CHb=b3b=XE0XJ7CHCHWBWDP6P1O2n2001000000121000000W3WCP6P1O2n2001000000121000000W3WFP6P1O2n2001000000121000000W3WAXH7WGX?7WIo"). Qed.

Lemma wr_at_wmono : forall (m m' : mem) a n, wr_at asegs m a n -> wmono asegs m m' -> wr_at asegs m' a n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01ih12H2h21Hh32H0h42H1h52Hih61Wh71ah81mh92m'h:1np;1p;4p;2p;3g000jj13Tg001Oj1>Tg001mj1;Tg002Pj1?Tg00PEj4:Tg004Mj21Tg00G]j20Tg004ij1<Tg005Gj2@Tg005dj24Tg006@R0j22Tg006[j17Tg00<oj36Tg0083j1ATg00=lj38Tg00>Fj15Tg009Qj39Tg00<Tj4=Tg00A]#3R1#3#3R2#3#3#3R3#>#;%>2#;R2#?R4[R5g00BBR6g00@8R7f3R8f1R9f0R:C:P0g00B`R;f2R<'110<9%<1%<3'@R3'111;:R114:<'2f6R=f4R>/09#7567%A2R2584#5[^06'2f5R?=97>P7P?P>P8C:[P:11;>10?>/1314:?,21f9R>f7R@/09#7567=842#5[^06'2P010=?/1314:=,21f:R?f8R0/09#7567=842#5[^06A97>0P7P>P0P@C:[P:100@/1314:>,21f=R>f;R0/09#7567=842#5[^06f<=97011;0100?/13R314:0,21R1f>10>9#7R>567=842#5[^06R2'2P=P3P2P<P<P>P8P9P:O2O2X51X06C=C=W6W2W4P9P:O2n2001000000120000000W1W3P9P:O2n2001000000121000000W1X:6W7X95W8o"). Qed.

Definition in_rngs (l : list (Z * Z)) (x : Z) : Prop := Exists (fun p => fst p <= x < snd p) l.

Definition consts_rngs (L : layoutA) : list (Z * Z) :=
  [ (i_spacebeg, i_spacebeg + 24); (i_premapped, i_premapped + 1);
    (0xc1210, 0xc1218); (0xc1220, 0xc1228); (0x159c20, 0x159c28); (0x15bd38, 0x15bd40); (0x15bdac, 0x15bdad);
    (g_tsd_key_inited, g_tsd_key_inited + 1); (g_tsd_key, g_tsd_key + 4); (pth_tsd, pth_tsd + 8);
    (g_pthread_tsd_main, g_pthread_tsd_main + 8); (l_TCX L + 0x98, l_TCX L + 0x98 + 8);
    (0xc1230, 0xc1250); (0xca178, 0xca180); (0xcae60, 0xcae78);
    (g_got_real_memset, g_got_real_memset + 8); (g_real_memset, g_real_memset + 8);
    (g_can_poison, g_can_poison + 1); (g_cf_clear_shadow_mmap_threshold, g_cf_clear_shadow_mmap_threshold + 8);
    (l_T L + off_t_stack_top, l_T L + off_t_stack_top + 16); (l_T L + off_t_stack_switching, l_T L + off_t_stack_switching + 1);
    (g_GOT_shadow_offset_cell, g_GOT_shadow_offset_cell + 8); (g_shadow_memory_dynamic_address, g_shadow_memory_dynamic_address + 8);
    (g_GOT_detect_uar, g_GOT_detect_uar + 8); (g_detect_stack_use_after_return, g_detect_stack_use_after_return + 4);
    (l_T L + 0xc60, l_T L + 0xc60 + 1); (0x15bd9d, 0x15bd9e); (0x15bda4, 0x15bda5); (0xc1228, 0xc1230); (0xc1258, 0xc1260);
    (0xc30a0, 0xc30a8); (0xc7995, 0xc7996); (0xcae7c, 0xcae80); (0x15bcca, 0x15bccb); (0xc1ea8, 0xc1eb0); (0xc1ec0, 0xc1ec8);
    (0xc1d98, 0xc1da0); (0xcae59, 0xcae5a); (0xc30a8, 0xc30b0); (0xc2f60, 0xc2f68); (0xc3050, 0xc3058); (0xc2f38, 0xc2f40); (0x15bda3, 0x15bda4);
    (0xc7938, 0xc7940); (0xc7940, 0xc7944); (0x14c3e2, 0x14c3e3); (0xc7978 + 44, 0xc7978 + 48); (0xc7978 + 52, 0xc7978 + 56); (0xc7978 + 85, 0xc7978 + 86);
    (0x5fd150 + 16, 0x5fd150 + 20); (0xc1e88, 0xc1e90); (0x15bc40, 0x15bc48); (0xc99dc, 0xc99dd); (l_TCX L + 8, l_TCX L + 8 + 4);
    (l_T L, l_T L + 8); (0x15bc48, 0x15bc50); (0xc6e30, 0xc6e48); (0xc79a8, 0xc79ac);

    (0xc1270, 0xc1278); (0x15bd83, 0x15bd84); (0x15bd9c, 0x15bd9d); (0x5fd458, 0x5fd460);

    (0xc2f70, 0xc2f80); (0xc7a30, 0xc7a38);
    (0xc0aa0, 0xc0ab0); (0xc1128, 0xc1130); (0xc1200, 0xc1210); (0xc1e90, 0xc1ea0); (0xc1eb0, 0xc1ec0); (0xc1ef0, 0xc1f00);
    (0xc2f30, 0xc2f38); (0xc2f90, 0xc2fa8); (0xc7990, 0xc7994); (0x15bcfc, 0x15bcfd); (0x15c020, 0x15c021);
    (0xc2f50, 0xc2f60); (0x15bda6, 0x15bda8);

    (0xc1ea0, 0xc1ea8); (0xc1130, 0xc1138); (0xc2fe8, 0xc2ff0); (0xc2fd0, 0xc2fd8); (0xc99c0, 0xc99c8); (0x15bcf2, 0x15bcf3);

   (0xc2f68, 0xc2f70);

   (0x15bda5, 0x15bda6);

   (*         (gzio k1r RT edition, HSE): REAL(strerror)'s io_ro row *)
   (0xc2fc8, 0xc2fd0); (0xc2fb0, 0xc2fb8) ].

Ltac unfold_consts := unfold i_spacebeg, i_premapped, INST, g_instance, g_got_common_flags, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main,
  g_got_real_memset, g_real_memset, g_can_poison, g_cf_clear_shadow_mmap_threshold, off_t_stack_top, off_t_stack_switching,
  g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
Ltac in_rng_search := unfold in_rngs;
  solve [ repeat (first [ apply Exists_cons_hd; cbn [fst snd]; lia | apply Exists_cons_tl ]) ].

Lemma in_rngs_same : forall l lo hi x, In (lo, hi) l -> lo <= x < hi -> in_rngs l x.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_frame ()) [] "h01xh11lh21Ah31Ph41Hh52H0h62Hxh72hih82loh91pp;2p;1p;4p;3g010Fj2>Tg00Lfj19Tg010fj47Tg011Fj31Tg004Mj24Tg005dj23Tg006@R0j20Tg000MR1j32Tg0097j26Tg011]j3;Tg0000j35Tg012?j38Tg00<Tj4:Tg012\j4=Tg0136j2<Tg00BBR2/>2R3#9P2P2f2R4f1R5C7f3R651314651354'0P1p4p710R1f0R7p-0[R8%95R9P0A2457f4R0?174P6P7O1'0X06,66R:[A1675P4P7O1'0X04,64A2645[R;A2064\:A;457P7n2001000000120000000W1W3W2P;^19^38^21P7P3A5227/40A8227,30'0R1X93f6R8P3f79137/01X03P2P2f5R1P0C7R0A1308A5220/46A8220,36'0P4P5C:C=O4b51<14eW6W4X02X72X82W1o"). Qed.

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
