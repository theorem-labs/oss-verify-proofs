(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_freeL.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 37 lines of code are new or changed and 47 lines of the source are left out. *)


From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_asan_free R_prim_kit
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeI RT_freeJ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_freeL () := "C47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7RT_geo0:geo_of_wf0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state6rt_wf0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state3layC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state9layout_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7regs_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7live_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state6sec_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7quar_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5fs_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state9budget_wfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state3depC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5l_DNBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5l_SSBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7l_ACEILC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_depot_defs8depot_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_depot_defs3d_nK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_depot_defs5d_totK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7dep_invI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state2prC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4r_stK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state6reg_wfI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state2caC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_sizeclass8MaxCountC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4r_flC47Corelib4Init9Datatypes3appI35stdpp4base5NoDup00C56Stdlib6ZArith6BinInt1Z6to_natI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state7ca_initI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List2InK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List=Forall_forallK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List9in_or_appC47Corelib4Init5Logic5proj1C56Stdlib6ZArith4Znat5Nat2Z2idC46Stdlib5Lists4List9nth_errorK46Stdlib9micromega5Tauto8GFormula04I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4ckst01I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state5regst00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8RT_state4reg0K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section NewG.
Variables (Σ : rtsA) (c : Z) (i : nat) (n : Z) (cal : list Z) (jB j0 : nat) (st0 : ckst) (usp : Z).
Hypothesis HW0 : rt_wf0 Σ.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis Hn : nth_error (r_st (pr Σ c)) i = Some (CkQuar n).
Hypothesis HCA : ca Σ 24 = cal ++ [Z.of_nat jB].
Hypothesis Hj0 : nth_error (r_st (pr Σ 24)) j0 = Some st0.
Hypothesis Hvar : (j0 = jB /\ st0 = CkIdle) \/ (st0 = CkBatch /\ In (p_abeg (l_SB (lay Σ)) 24 j0) (map fst (ql Σ))).
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation b0 := (p_abeg (l_SB (lay Σ)) 24 j0).
#[local] Notation bB := (p_abeg (l_SB (lay Σ)) 24 jB).
#[local] Notation M := (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16).
#[local] Notation W := (W_E (l_T (lay Σ)) (p_abeg (l_SB (lay Σ)) 24 j0) (p_abeg (l_SB (lay Σ)) 24 jB) usp).

Lemma ng_geo : geo_ok Σ.
Proof using HW0.
ltac2:(KReplay.run1 (kr_t_RT_freeL ()) ["NewG"] "p;2p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000LR1p4p710p8P0P1p4p7210p8g000ij20Tp,2Σp,3HW0'0o"). Qed.

Lemma ng_jB : nth_error (r_st (pr Σ 24)) jB = Some CkIdle.
Proof using HW0 HCA.
ltac2:(KReplay.run1 (kr_t_RT_freeL ()) ["NewG"] "h01Hh11ch22_Hh33_H0h41ih52C3h61Xh72HRh82R3h93_H1h:7__arithh;4__ffh<8__varmaph=5__with>1ah?1lh@1nhA1xp;1p;4p;2p;3p;7p;6p;5g002Cj1tTg003Zj1sTg004nj1ZTg006Hj1STg007`j1rTg0098j1bTg00:Oj1^Tg00;gj1YTg00==j1WTg00>Wj1UTg00?kj1RTg00AAj1OTg00BWj1NTg00Coj4qTg00ELj1lTg00Fdj13Tg00GIj16Tg00Ggj2KTg00HDj2ITg00Haj25Tg00I=j1\Tg00JWj14Tg00K<j1XTg00LTR0j20Tg00Loj1VTg00MQj2;Tg00Ndj1DTg00P9j2TTg00P[j31Tg00Q5j22Tg00QQj2QTg00Rhj2PTg00SBj2<Tg00TUj2=Tg00U5j17Tg00UUj1ETg00W1j1@Tg00XFj3?Tg00Xcj2MTg00Y8j1LTg00YXj3>Tg00Z9j1kTg00[Qj1ATg00\1j1BTg00\Qj3:Tg00\hj1fTg00]Fj1eTg00]dj1aTg00^Oj2CTg00_2j4HTg00_]j7`Tg00`Aj2cTg00`cj2FTg00a=j2_Tg00aij3dTg00bHj4]Tg00c:j3gTg00cZj6JTg00d6j3hTg00dXj3iTg00e2j3jTg00eLj5[Tg00ejj6mTg00fEj1nTg00fcj3oTg00gAj7pTf2R1f1R2f0R3'0'0p=9g00geR4?o23p=8P2g00i<R5g00i[R6P6g00j;R7P3g00j[Fpp=Gp,3HW0p,2ΣR8#tP0%s8R9#ZR:%S8R;%r8%b8%^8%Y8%W8%U8R<%R9%O9%N9Cq%l<g00k;R9#3R=#6R>'K%3=#3#3#6,I>'5%\<%49R?#4#4#4R@#4#4#4#6'K%4=#3#3#6,I>'5%X<39393939R<'0R>%V4R=%3?#3#3#6R?,;8RA#DRBp,2jBRC'8g00k`,T4RD31REP3P0P;P<PEP3P0g00m7RF%69R9/23%6@R@,23'0RG1;82RH,Q2[]1RI153915@3'Pg00mUg00nm71H[^1FRJ1<82RK,=F#7%E2'2%@H9?FK,MFg010BRH/23RL1;81#DRM,=4#7,53'0%L3RN,8M=1=D'0X4F=>FK39\G^1FRGg010`RK%k8g011@31RO%AFRP1<83%BFRQ31^1F[g011`RR1292122@'018M2=1=D%71f3RM,<81;8M#@5?F5:F[[]4^1F%A41;83#D%B431^1F\O39RO'0RM'0RSPEP2P0PJPMPEP3P0PGPOPEP3P2P?g012?RT#B%AT%fF%eF%aFRTP5P6P6P7PF1CF9g012kR61CF?R5CH,GTPFP5P61CF@CH,GTF`1cT7P3P1g013RRT,FK1_31=1KTdAdFH2C]b;b<b=129?12?@'0P3b:O21<8?R8,=F#7%E?'2R?%@A9?F8,MFRA1=4B#7R4,53,0L18BN=1=D'0X4FRN=>F8RL'0R@'0P0P?P@PEP3P0PAPLPEP3PPP8A>FN3X?PP3p,3calRP%7CR8=gFQR95?FRTp,3HCAEJA>FNTRKA:F3TPNP2O1[^AFR1\KPK\1AhFNTP3P8PFPPP9P8A:F8PA:F89A1F88A:F8Q1FF83i3jD[EmPNP8O1P012H81584'0R4%L8R8,8B=1=DRHPEP3PRP818B3=1=DX@RP3PC%nCEJPEP3b6X6HX24P2P3O2n2001000000120000000b0b5X5LX3AP2P3O2n2001000000121000000X0@X2?P2P3O2n2001000000121000000b>X9OX8GP2P3O2n2001000000121000000X0MX3JP2P3O2n2001000000121000000X0SX2IP2P3O2n2001000000121000000X3<X7;P2P3O2n2001000000121000000X0>X2:P2P3O2n2001000000121000000b0o"). Qed.

End NewG.
