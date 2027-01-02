(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_asan_free R_prim_kit
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeI RT_freeJ.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeL_r2 () := "C47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A7RT_geo0:geo_of_wf0C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state6rt_wf0C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state3layC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state9layout_okC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7regs_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7live_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state6sec_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7quar_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5fs_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state9budget_wfC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state3depC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5l_DNBC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5l_SSBC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7l_ACEILC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A<R_depot_defs8depot_okC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A<R_depot_defs3d_nK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A<R_depot_defs5d_totK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7dep_invI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state2prC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4r_stK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state6reg_wfI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state2caC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A;R_sizeclass8MaxCountC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4r_flC47Corelib4Init9Datatypes3appI35stdpp4base5NoDup00C56Stdlib6ZArith6BinInt1Z6to_natI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7ca_initI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List2InK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List=Forall_forallK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List9in_or_appC47Corelib4Init5Logic5proj1C56Stdlib6ZArith4Znat5Nat2Z2idC46Stdlib5Lists4List9nth_errorK46Stdlib9micromega5Tauto8GFormula04I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4ckst00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4ckst01I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5regst00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4reg0K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01".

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
ltac2:(KReplay.run1 (kr_t_RT_freeL_r2 ()) ["NewG"] "p;2p-1R0p10000R1p4p710p8P0P1p4p7210p8P0p1000LR1p4p710p8P0P1p4p7210p8g000ij20Tp,2Σp,3HW0'0o"). Qed.

Lemma ng_jB : nth_error (r_st (pr Σ 24)) jB = Some CkIdle.
Proof using HW0 HCA.
ltac2:(KReplay.run1 (kr_t_RT_freeL_r2 ()) ["NewG"] "h01Hh11ch22_Hh33_H0h41ih52C3h61Xh72HRh82R3h93_H1h:7__arithh;4__ffh<8__varmaph=5__with>1ah?1lh@1nhA1xp;1p;4p;2p;3p;7p;6p;5g002Mj1tTg003nj1sTg005Lj1ZTg0070j1STg008Rj1rTg00:4j1bTg00;Uj1^Tg00=7j1YTg00>Wj1WTg00@;j1UTg00AYj1RTg00C9j1OTg00DYj1NTg00F;j4qTg00Gbj1lTg00IDj13Tg00Iij16Tg00JGj2KTg00Jdj2ITg00KAj25Tg00K]j1\Tg00MAj14Tg00Mfj1XTg00OHR0j20Tg00Ocj1VTg00PEj2;Tg00Qbj1DTg00SAj2TTg00Scj31Tg00T=j22Tg00TYj2QTg00V:j2PTg00VTj2<Tg00X1j2=Tg00XQj17Tg00Y1j1ETg00ZWj1@Tg00\6j3?Tg00\Sj2MTg00\hj1LTg00]Hj3>Tg00]ij1kTg00_Kj1ATg00_kj1BTg00`Kj3:Tg00`bj1fTg00a@j1eTg00a^j1aTg00bIj2CTg00blj4HTg00cWj7`Tg00d;j2cTg00d]j2FTg00e7j2_Tg00ecj3dTg00fBj4]Tg00g4j3gTg00gTj6JTg00h0j3hTg00hRj3iTg00hlj3jTg00iFj5[Tg00idj6mTg00j?j1nTg00j]j3oTg00k;j7pTf2R1f1R2f0R3'0'0p=9g00k_R4?o23p=8P2g00m@R5g00m_R6P6g00n?R7P3g00n_Fpp=Gp,3HW0p,2ΣR8#tP0%s8R9#ZR:%S8R;%r8%b8%^8%Y8%W8%U8R<%R9%O9%N9Cq%l<g00o?R9#3R=#6R>'K%3=#3#3#6,I>'5%\<%49R?#4#4#4R@#4#4#4#6'K%4=#3#3#6,I>'5%X<39393939R<'0R>%V4R=%3?#3#3#6R?,;8RA#DRBp,2jBRC'8g00od,T4RD31REP3P0P;P<PEP3P0g011ERF%69R9/23%6@R@,23'0RG1;82RH,Q2[]1RI153915@3'Pg011cg013E71H[^1FRJ1<82RK,=F#7%E2'2%@H9?FK,MFg014dRH/23RL1;81#DRM,=4#7,53'0%L3RN,8M=1=D'0X4F=>FK39\G^1FRGg015BRK%k8g015b31RO%AFRP1<83%BFRQ31^1F[g016BRR1292122@'018M2=1=D%71f3RM,<81;8M#@5?F5:F[[]4^1F%A41;83#D%B431^1F\O39RO'0RM'0RSPEP2P0PJPMPEP3P0PGPOPEP3P2P?g016aRT#B%AT%fF%eF%aFRTP5P6P6P7PF1CF9g017MR61CF?R5CH,GTPFP5P61CF@CH,GTF`1cT7P3P1g0184RT,FK1_31=1KTdAdFH2C]b;b<b=129?12?@'0P3b:O21<8?R8,=F#7%E?'2R?%@A9?F8,MFRA1=4B#7R4,53,0L18BN=1=D'0X4FRN=>F8RL'0R@'0P0P?P@PEP3P0PAPLPEP3PPP8A>FN3X?PP3p,3calRP%7CR8=gFQR95?FRTp,3HCAEJA>FNTRKA:F3TPNP2O1[^AFR1\KPK\1AhFNTP3P8PFPPP9P8A:F8PA:F89A1F88A:F8Q1FF83i3jD[EmPNP8O1P012H81584'0R4%L8R8,8B=1=DRHPEP3PRP818B3=1=DX@RP3PC%nCEJPEP3b6X6HX24P2P3O2n2001000000120000000b0b5X5LX3AP2P3O2n2001000000121000000X0@X2?P2P3O2n2001000000121000000b>X9OX8GP2P3O2n2001000000121000000X0MX3JP2P3O2n2001000000121000000X0SX2IP2P3O2n2001000000121000000X3<X7;P2P3O2n2001000000121000000X0>X2:P2P3O2n2001000000121000000b0o"). Qed.

End NewG.
