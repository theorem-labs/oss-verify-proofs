(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec StoreOk Hoare AgentLib.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanTablesA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPopFree AsanPlanSoundSums SumsAsanSpecs AsanIStrncpy AsanPopFreeAsan AsanPlanImages.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SumsAsanClose () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C46Stdlib5Lists4List2InK47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS:AxSymExec33AX24ridxK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic2or00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP<caller_savedK47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanIStrncpy=istrncpy_clobK47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP8x_sealedC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes6option02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS5Hoare6ret_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec4getrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanIStrncpyDasan_istrncpy_sealedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec4mkstI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS6CatSim6msteps00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS5Hoare:regs_agreeI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP:x_istrncpyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS7CatExec6wbytesC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSX7kept_okI47Corelib4Init9Datatypes4list00C45stdpp9bitvector;definitions5bv_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecsEkept_ok_of_regs_agreeC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSX=istrncpy_specC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanIStrncpy>asanreflect_fxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanIStrncpyCasan_istrncpy_entryC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanIStrncpyDstrncpy_sealed_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums>asanreflect_fxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages5ASEGSI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesA6ASAN_AI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C79OSSVerify4zlibCexample_dict_fuzzer6images4Asan1M?loaded_segmentsC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSX<SEALED_BYTESI47Corelib7Numbers7BinNums1N00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanCloseAistrncpy_clob_subI47Corelib7Numbers7BinNums8positive00I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeAsanAasan_popfree_specC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXEnode_x_sound_XIMemsetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages7asan_wxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages<asan_in_hullC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages<asan_hull_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecsFasan_fill_spec_imemsetC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXDnode_x_sound_XMemsetC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecsEasan_fill_spec_memsetC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXEnode_x_sound_XIMemcpyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecs<asan_segs_wrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecsFasan_copy_spec_imemcpyC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXDnode_x_sound_XMemcpyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecsEasan_copy_spec_memcpyC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXGnode_x_sound_XMemIsZeroC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanSpecs=asan_miz_specC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXFnode_x_sound_XIStrncpyc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanCloseBasan_istrncpy_specC:9OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXEnode_x_sound_XPopFreec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS=SumsAsanCloseBasan_popfree_spec'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma istrncpy_clob_sub : forall r, In r istrncpy_clob -> In (AX2.ridx r) AP.caller_saved.
Proof.
  intros r H. unfold istrncpy_clob in H. cbn [In] in H.
  repeat (destruct H as [<-|H]; [cbn; tauto|]). destruct H.
Qed.

Lemma asan_istrncpy_spec : APSX.istrncpy_spec ASEGS (AP.x_istrncpy ASAN_A) (AP.x_sealed ASAN_A).
Proof.
ltac2:(KReplay.run1 (kr_t_SumsAsanClose ()) [] "p'0h01Hh12H0h25regs'h31eh42b1h52b2h63dsth71nh83Hagh95Hdisjh:3Hmsh;5Hnoneh<3Hnwh=4Hreth>3Hsth?2R1h@3R10hA3R11hB3R12hC1bi001bhD1ihE1lhF4mem0hG1rhH4regshI3rethJ1xi011xi028bv_is_wfi03;bv_unsignedi041pi051zp;1p;2p;3p;4p;>p;5p;6g0000j17Tg001:j1MTg001XR0j1:Tg00=gj1RTg000Uj13Tg00>Ij2]Tg00?5j1YTg00@[j2KTg002Rj16Tg00A7j2ITg00ATj2NTg00B0R1j25Tg00BKj2FTg00C1j1fTg003Sj32Tg005Rj11Tg00CSj4WTg00DSj2;Tg00E=j2VTg0061R2j2@Tg00EZj1UTg00G8j28Tg00HWj1TTg00J9l>STg00Klj5<Tg00MKj3BTg002;j3HTg00Nlj3CTg00PNR3j2JTg00Phj1QTg00RPj3?Tg00T0j2GTg00U`j1eTg006Kj2PTg00V@j3dTg007Yj69Tg00Vdj5cTg00XYj2bTg00Y8j1LTg00YQj1^Tg00Z1j3DTg00ZQj4OTg00Zlj4_Tg00[Fj3`Tg0030j3aTf0R4#1#1p=\%14#1#1#1p=[%14#1#1#1#1#1#1#1p=Z%14#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1p=X%14#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1#1p=0f1R5g00<lR67a4p==g00]<R7f2R8g00^iR9P5P4D<p=Eg00`[R:9?54p=>g00bNf3R;P8P5P4D<p=4g00d@R<?B54p=Ag00:[R=#7R>#7R?#7R@#7#7#7RA#MRB#:RC%M@#:R@#RRD]J%3>RE#MRF/]CRGg00efRHg00fDRI#YRJ/K4%3?#6,IJR?,N4'5f5RK1FB5O1%f@52D[]Dg00ghP<f4RDP;g00=H#1#\#[#Z#X#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0CWg00hH321;BD%3=RL#3RM#3RN#3#3#3#3#3#3#3#3#6RO'I%6>%6A'V'N1;BKRA/IO/KJ1K?A'@%UDf6RA%6=,=F'8=2CKf7R=%7E#6,=FR?'8f8R>52C%3E#6,=FRE,8>1FBJ52Cf9RP%7LRL#7#6,=FRQ'81FBO52Cf<ROf;RR%T<RSf:RTPPP>P=PAPKPDP;P8P5P4M>Sg00hhRPf=RU=ERSP7P4PT1>UOPSD<3B%:FRTg00;@RV9HT4WGRW?CR4'5X2G,JGP3PGf>R3=EOSP7P4PR1>3UPSD<5BPACWO4'5X2GPU%QIRI,FBRXf?RYPSC4P4POg00ikRO9?Y3PSC4'A1GU4184?RZ=2C3'5'5X2G,JGP4f@R[=E3SP7P4PU1>[YPSD<5BPACW34'5P1fARU=EYSP7P5P31>U[PSD<5BPACWY5PUPXfCRYPSC4P4P[fBR3=?YOPSC4'A1GU4A2CZ3'5'5X2G,JGP4AEUYSP7P;P[1>Y3PSD<5BPACW3DPGfDRWPXfFRPPSC4P4PYfER[=?POPSC4'A1GW4A2CZ['5'5X2GPKPYPXP[PSC4PKP3A?[WOPSC4'A1GYKR318K?=2CWRZ'5%e@R@/POA2@:OP@P:P[PXfGR:PSC4P=PWA?:P4PSC4'AXE@g00k`R@%:4R=%:5R7P1%:8?2541;;81;;552HR1[1;851;8452H%:;?285[RU%:D?2;8\1Ad854P4n2001000000120000000W5W4W7PU^57^4=^7@P4PBP9PX1;BX,PHO4b0A2C9XPCP9PPP4fHRPPSC4P>P[1>P:PSC4'AXCCP;PXP4E9b0POP4E9b0P3PZPVPYPKg00l>P4DcPC18Y?18A?=2C4X6CP4P?A2TE?RAA2TQ?RY%3L#6,=FRL=2T?RK%7M#6,=FRM=2T?RZ%6N,=FRN=2T?R3g0085RO'@RX'@R;'@RS'@RP'@R:P2PAPPPOP4PTPEP0PFp-0R[P4PHP[P5POg00moR>P[P4g00nTR9POPOn011040003100001000000RBPOn011050003001010410104n101100000120103102X3TR@P6P?P4E9PO1bO4R=b1X0AP4O1P2PYPSPOP4PTPQP0PFP[P4PHP[P5POP>P[P4POP>P[P4POP9POn011040003100001000000POn011040003101041010400POn011050003001010410104n101100000120103102X3TP6P?P4E9POP=b1X0YP4O1P2PKP;POP4PTPLP@P6P?P4E9POP=b1X0KP4O1P2PZPXPOP4PTPMP0PFP[P4PHP[P5POP>P[P4POP>P[P4PBPOPOn011040003101041010400POn011040003101041010400POn011050003001010410104n101100000120103102X3TP6P?P4E9POP=b1X0ZP4O1P2P3POPOP4PTPNP@P6P?P4E9POP=b1X03P4O1POPOP4n010000000X0OP4O1n200100000021000010000X1XP4O1n200100000021000010000X1;P4O1n200100000021000011000X1SP4O1n200100000021000011000X1PP4O1n200100000021000011000W1%L:e%^T9DTN9DTM9DTL9DTQ9DTE9HT?#LeAHT?V#LeO2PWPRE9COCOC_W8W:P5P4O2n2001000000121000000W0X2GP5P4O2n2001000000121101000b3WBWAW@W?W=W9W<W>W;XICWHX6CWFA`<IJeo"). Qed.

Lemma asan_popfree_spec' : popfree_spec ASEGS (AP.x_popfree ASAN_A).
Proof.
ltac2:(KReplay.run1 (kr_t_SumsAsanClose ()) [] "g00o0o"). Qed.

Section AsanNodes.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable rz : Z.
Variable SINV : AX2.env -> (word -> option byte) -> Prop.
Variable argH : AX2.env -> word -> bool.
Hypothesis argH_high : forall E (a : word), argH E a = true -> AP.CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.
Variable FS0 : Fs.Fs.
Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

#[local] Notation XSTMT := (APS.x_stmt ASEGS VSEGS ASAN_A nx0 LIMIT rz SINV argH FS0).

#[local] Ltac close_with NODE SPEC :=
  eapply NODE; try eassumption;
  first [ exact asan_wx | exact asan_in_hull | exact asan_res_len | exact asan_hull_ok | exact asan_segs_wr | exact SPEC | idtac ].

Theorem asan_node_x_sound_XIMemset : XSTMT AP.XIMemset.
Proof. eapply APSX.node_x_sound_XIMemset; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_fill_spec_imemset. Qed.
Theorem asan_node_x_sound_XMemset : XSTMT AP.XMemset.
Proof. eapply APSX.node_x_sound_XMemset; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_fill_spec_memset. Qed.
Theorem asan_node_x_sound_XIMemcpy : XSTMT AP.XIMemcpy.
Proof. eapply APSX.node_x_sound_XIMemcpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_copy_spec_imemcpy. Qed.
Theorem asan_node_x_sound_XMemcpy : XSTMT AP.XMemcpy.
Proof. eapply APSX.node_x_sound_XMemcpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_copy_spec_memcpy. Qed.
Theorem asan_node_x_sound_XMemIsZero : XSTMT AP.XMemIsZero.
Proof. eapply APSX.node_x_sound_XMemIsZero; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_miz_spec. Qed.
Theorem asan_node_x_sound_XIStrncpy : XSTMT AP.XIStrncpy.
Proof. eapply APSX.node_x_sound_XIStrncpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_istrncpy_spec. Qed.
Theorem asan_node_x_sound_XPopFree : XSTMT AP.XPopFree.
Proof. eapply APSX.node_x_sound_XPopFree; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_popfree_spec'. Qed.
End AsanNodes.
