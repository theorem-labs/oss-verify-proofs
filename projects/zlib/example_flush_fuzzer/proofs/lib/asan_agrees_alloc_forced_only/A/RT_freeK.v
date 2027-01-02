(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  R_quar_defs R_qput R_qenqueue R_asan_free R_prim_kit
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeA2
  RT_freestmt RT_freeC RT_freeD RT_freeF RT_freeG RT_freeE RT_freeH RT_freeI RT_freeJ.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeK_r2 () := "C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state2prC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7r_muserC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5r_mfaI47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state3secI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state8sec_nresC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state7sum_clsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state3s_nC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4smszK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3mulK47Corelib4Init5Logic2eq01I47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A;RT_malstate;sum_cls_extC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state8rt_eagerC46Stdlib5Lists4List:fold_rightI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state5secst00K47Corelib7Numbers7BinNums1Z01I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_state4rtsA00K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rt_eager_ext : forall Σ Σ', (forall k, r_muser (pr Σ' k) = r_muser (pr Σ k) /\ r_mfa (pr Σ' k) = r_mfa (pr Σ k)) ->
  sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> rt_eager Σ' = rt_eager Σ.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_freeK_r2 ()) [] "h01ch11zh21kh32E1h42E2h51Hh62X1h72X2h82_Hh91ah:3acch;1lh<1sh=2Σh>3Σ'p;2p;1p;3p;6p;4p;8p;5g0000j20Tg001Mj13Tg002oj12Tg004OR0j2ETg004jj1KTg005Jj18Tg006hj3CTg007Bj19Tg008eR1j21j1:Tg009Bj15Tg009aj2ATg00;Cj1MTg00<aj1LTg00>@j1>Tg00>ej1JTg00?Cj2=Tg00?`j2<Tg00@:j2ITg00@Tj17Tg00A4j6;Tg00ARj4HTg00C;j8@Tg00CXj1DTg00E;j5GTg00EZR2f1R3f0R43Cp=4%54#5p=F%54#5#5#5p=6P2g00F8R5P3g00GZP4DGp=?P2f4R6P1P1f3R7f2R8P3P4G@p=Bg00H8R91034R:#31084R;#3'4%2:%2;'4'E^22%K5R;%83%883C%98%97R:'4P;%86R<f5R=/04R>#3%2>'1X02R>g00IY#5#F#6#6#6#6#6#6#6R?'AR@%M3#L/14X:2X<5R5/?4'1g00J8#>#>#>#JRA%96RB'=RC'1f6RD/04RE#3%2E'1X02/A?%8=,?5RE'1%9=,=A'1RF'4X;;P2PB11@E1=A4'1/4FX12P2P21064RF#3%2F'1X02RF/A?RA1?5<R5'1R<#:11@5RE#:PCPCP2\2RBP<PEPB\2/<1R1P2P2%:A%:@P5P5PBPAP@P1PFP>P?g00J]1I4?P6%73R?O110=?R>#310D?R?#3'4%2>%2?'4'EP0%78R8,0DR0#3f7R?/08R8#3'4%20%28'4%77R8,0?R0#3%20'1f8R0/08R8#3%28'1'4P4%76R8,00#3f9R0/08#3'4%7=R=,00#2f:R0/0=#2'4P2f;R=%7DRD'0R8#3R>%7?R?,0=#2,14f</0?R?#3R=%2?'1R?'4X12P2%28R811=4/4?X1211>8,<2100DRD#2P4E;%3DP3E;W7W6P3P4O2n2001000000120000000b9W8W2CHDB1<25G@DB1<2CG@P:P4E;%87P3E;%D7%D6'4eW4W3W5X>9W=o"). Qed.

