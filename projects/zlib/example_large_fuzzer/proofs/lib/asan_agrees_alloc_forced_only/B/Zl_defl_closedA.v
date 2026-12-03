(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface ZA_kit Z_defl_iface Zg_defl_ifaceA Zl_iface Zl_zrdA Zl_defl_ifaceA
     Z_trees_iface Z_trees_closedA Zl_dendA Zl_dinit9A3 Zl_deflateA Zl_dparamsA Zl_dparamsA_api.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zl_defl_closedA () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL3DSLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface5zr_dLI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_ifaceAdeflateInit9_cpsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface<deflate_cpsLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_ifaceBdeflateParams_cpsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface?deflateEnd_cpsLI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rc_mallocC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface>rc_asan_memsetC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Z_trees_closedA?tr_init_closedAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zl_dinit9A3CdeflateInit9_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface7rc_freeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_dendAAdeflateEnd_proofLK47Corelib4Init5Logic3and01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface7zrepsAL00K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6ZInstL9the_zapiLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Zl_zrdA6zr_dLAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zl_deflateA>deflate_proofLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Zl_dparamsAGdeflateParams_in_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zl_dparamsA_api>dparams_proofLc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zl_defl_closedAHdeflateParams_in_closedB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.

Hypothesis DEFL_L : forall R : zrepsAL, zr_dL R = zr_dLA -> deflate_cpsL RT R.
Hypothesis DPARAMS_L : forall R : zrepsAL, zr_dL R = zr_dLA -> deflateParams_cpsA RT R.
Let AF : art_facts RT := rc_facts RT RC.

Theorem zl_defl_halfB : forall R : zrepsAL, zr_dL R = zr_dLA ->
  deflateInit9_cpsA RT R /\ deflate_cpsL RT R /\ deflateParams_cpsA RT R /\ deflateEnd_cpsL RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zl_defl_closedA ()) ["WithRT"] "h01Eh11Rp;1p;2p;3p;8p;6p;4g0000j10Tg000Uj12Tg0013j13Tg001Vj15Tg0028j2DTg002Xj1ATg0038j1<Tg004Vj1;Tg0066j3:Tg006Pj26Tg008<j27Tg009cj28Tg00;Pj29Tg00=:j24Tg00=Uj2CTg00?9j2BTg00@bj2@Tg00BSj8=Tg00DDj2>Tg00Efj6?Tg00GRj41Tg00Gmg00IQ#0#0#0R0#0#0#0#2#3%20#3#5[g00J6R01D00#Ag00JT#<p-0[[[[f0R0#;g00L93:p,2RTR1f1R2'61712R31812R41912R5'4R6'4P1p,2AFR7p,3AXFR8p,2RCR9,C11B191@19P2P0G=P3P6p,6DEFL_LP2P0O2P4P5p,9DPARAMS_LP2P0O2P1P7P81>19P2P0E?C1C1C1W0W1o"). Qed.

Section General.
Hypothesis DEFLG : deflate_in_cpsG RT.

Lemma deflate_closedL : forall R : zrepsAL, zr_dL R = zr_dLA -> deflate_cpsL RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zl_defl_closedA ()) ["WithRT"; "General"] "p;3g00MYj30Tp,2RTp,2AFp,5DEFLG30o"). Qed.

Lemma deflateParams_in_closedB : deflateParams_in_cpsA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Zl_defl_closedA ()) ["WithRT"; "General"] "p;2p;4g00?9j21Tg00OEj40Tp,2RTR0p,2AFp,5DEFLGp,2RC,10C0o"). Qed.

Lemma dparams_closedL : forall R : zrepsAL, zr_dL R = zr_dLA -> deflateParams_cpsA RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zl_defl_closedA ()) ["WithRT"; "General"] "p;3g00Q:j30Tp,2RTp,2AFg00Rj30o"). Qed.

End General.
End WithRT.
