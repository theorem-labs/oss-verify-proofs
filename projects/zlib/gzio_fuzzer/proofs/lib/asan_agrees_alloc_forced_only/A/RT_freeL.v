(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_freeL.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 37 lines of code are new or changed and 47 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_freeL.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F R_asan_free R_prim_kit
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeI RT_freeJ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeL () := "C47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3fstC5ARocqVerifyHarness?AgentSubmission1A7RT_geo0:geo_of_wf0C5ARocqVerifyHarness?AgentSubmission1A8RT_state6rt_wf0C5ARocqVerifyHarness?AgentSubmission1A8RT_state3layC5ARocqVerifyHarness?AgentSubmission1A8RT_state9layout_okC5ARocqVerifyHarness?AgentSubmission1A8RT_state7regs_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state7live_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state6sec_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state7quar_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state5fs_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state9budget_wfC5ARocqVerifyHarness?AgentSubmission1A8RT_state3depC5ARocqVerifyHarness?AgentSubmission1A8RT_state5l_DNBC5ARocqVerifyHarness?AgentSubmission1A8RT_state5l_SSBC5ARocqVerifyHarness?AgentSubmission1A8RT_state7l_ACEILC5ARocqVerifyHarness?AgentSubmission1A<R_depot_defs8depot_okC5ARocqVerifyHarness?AgentSubmission1A<R_depot_defs3d_nK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC5ARocqVerifyHarness?AgentSubmission1A<R_depot_defs5d_totK47Corelib7Numbers7BinNums8positive01C5ARocqVerifyHarness?AgentSubmission1A8RT_state7dep_invI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1A8RT_state2prC5ARocqVerifyHarness?AgentSubmission1A8RT_state4r_stK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z2leC5ARocqVerifyHarness?AgentSubmission1A8RT_state6reg_wfI47Corelib4Init5Logic2or00C5ARocqVerifyHarness?AgentSubmission1A8RT_state2caC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC5ARocqVerifyHarness?AgentSubmission1A;R_sizeclass8MaxCountC5ARocqVerifyHarness?AgentSubmission1A8RT_state4r_flC47Corelib4Init9Datatypes3appI35stdpp4base5NoDup00C56Stdlib6ZArith6BinInt1Z6to_natI47Corelib5Lists7ListDef6Forall00C5ARocqVerifyHarness?AgentSubmission1A8RT_state7ca_initI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C46Stdlib5Lists4List2InK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic6eq_indC46Stdlib5Lists4List=Forall_forallK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C46Stdlib5Lists4List9in_or_appC47Corelib4Init5Logic5proj1C56Stdlib6ZArith4Znat5Nat2Z2idC46Stdlib5Lists4List9nth_errorK46Stdlib9micromega5Tauto8GFormula04I5ARocqVerifyHarness?AgentSubmission1A8RT_state4ckst00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K5ARocqVerifyHarness?AgentSubmission1A8RT_state4ckst01I47Corelib7Numbers7BinNums1Z00I5ARocqVerifyHarness?AgentSubmission1A8RT_state5regst00C5ARocqVerifyHarness?AgentSubmission1A8RT_state4reg0K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01".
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
ltac2:(KReplay.run1 (kr_t_RT_freeL ()) ["NewG"] "h01Hh11ch22_Hh33_H0h41ih52C3h61Xh72HRh82R3h93_H1h:7__arithh;4__ffh<8__varmaph=5__with>1ah?1lh@1nhA1xp;1p;4p;2p;3p;7p;6p;5g001bj1tTg002Xj1sTg003Kj1ZTg004Dj1STg005;j1rTg0062j1bTg006hj1^Tg007_j1YTg008Tj1WTg009Mj1UTg00:@j1RTg00;5j1OTg00;jj1NTg00<aj4qTg00=]j1lTg00>Tj13Tg00?9j16Tg00?Wj2KTg00@4j2ITg00@Qj25Tg00@mj1\Tg00Afj14Tg00BKj1XTg00CBR0j20Tg00C]j1VTg00D?j2;Tg00E1j1DTg00Eej2TTg00FGj31Tg00Faj22Tg00G=j2QTg00H3j2PTg00HMj2<Tg00I?j2=Tg00I_j17Tg00J?j1ETg00K:j1@Tg00Knj3?Tg00LKj2MTg00L`j1LTg00M@j3>Tg00Maj1kTg00NXj1ATg00O8j1BTg00OXj3:Tg00Ooj1fTg00PMj1eTg00Pkj1aTg00QVj2CTg00R9j4HTg00Rdj7`Tg00SHj2cTg00Sjj2FTg00TDj2_Tg00U0j3dTg00UOj4]Tg00VAj3gTg00Vaj6JTg00W=j3hTg00W_j3iTg00X9j3jTg00XSj5[Tg00Y1j6mTg00YLj1nTg00Yjj3oTg00ZHj7pTf2R1f1R2f0R3'0'0p=9g00ZlR4?o23p=8P2g00[bR5g00\AR6P6g00\aR7P3g00]AFpp=Gp,3HW0p,2ΣR8#tP0%s8R9#ZR:%S8R;%r8%b8%^8%Y8%W8%U8R<%R9%O9%N9Cq%l<g00]aR9#3R=#6R>'K%3=#3#3#6,I>'5%\<%49R?#4#4#4R@#4#4#4#6'K%4=#3#3#6,I>'5%X<39393939R<'0R>%V4R=%3?#3#3#6R?,;8RA#DRBp,2jBRC'8g00^F,T4RD31REP3P0P;P<PEP3P0g00_<RF%69R9/23%6@R@,23'0RG1;82RH,Q2[]1RI153915@3'Pg00_Zg00`Q71H[^1FRJ1<82RK,=F#7%E2'2%@H9?FK,MFg00aERH/23RL1;81#DRM,=4#7,53'0%L3RN,8M=1=D'0X4F=>FK39\G^1FRGg00acRK%k8g00bC31RO%AFRP1<83%BFRQ31^1F[g00bcRR1292122@'018M2=1=D%71f3RM,<81;8M#@5?F5:F[[]4^1F%A41;83#D%B431^1F\O39RO'0RM'0RSPEP2P0PJPMPEP3P0PGPOPEP3P2P?g00cBRT#B%AT%fF%eF%aFRTP5P6P6P7PF1CF9g00cnR61CF?R5CH,GTPFP5P61CF@CH,GTF`1cT7P3P1g00dURT,FK1_31=1KTdAdFH2C]b;b<b=129?12?@'0P3b:O21<8?R8,=F#7%E?'2R?%@A9?F8,MFRA1=4B#7R4,53,0L18BN=1=D'0X4FRN=>F8RL'0R@'0P0P?P@PEP3P0PAPLPEP3PPP8A>FN3X?PP3p,3calRP%7CR8=gFQR95?FRTp,3HCAEJA>FNTRKA:F3TPNP2O1[^AFR1\KPK\1AhFNTP3P8PFPPP9P8A:F8PA:F89A1F88A:F8Q1FF83i3jD[EmPNP8O1P012H81584'0R4%L8R8,8B=1=DRHPEP3PRP818B3=1=DX@RP3PC%nCEJPEP3b6X6HX24P2P3O2n2001000000120000000b0b5X5LX3AP2P3O2n2001000000121000000X0@X2?P2P3O2n2001000000121000000b>X9OX8GP2P3O2n2001000000121000000X0MX3JP2P3O2n2001000000121000000X0SX2IP2P3O2n2001000000121000000X3<X7;P2P3O2n2001000000121000000X0>X2:P2P3O2n2001000000121000000b0o"). Qed.

End NewG.
