(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface ZA_kit Z_zriA Zg_infl_ifaceA Z_iinitA2 Zl_iface Zl_zrdA Zl_infl_closedA Zl_defl_closedA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zlib_closedAL () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zl_defl_closedA=zl_defl_halfBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9rc_mallocK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec4ZApi2ISC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Zlib_iface5zr_iAK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_iinitA2BinflateInit_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zl_infl_closedA3RsAK47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZInst8the_zapiC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL3ISLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface5zr_iLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zl_infl_closedABzlib_infl_closedALc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zlib_closedALDinflateInit_closedALc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zlib_closedAL3RALC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6ZInstL9the_zapiLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL3DSLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface5zr_dLc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zlib_closedAL:defl_halfBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_ifaceAdeflateInit9_cpsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface<deflate_cpsLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_ifaceBdeflateParams_cpsAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface?deflateEnd_cpsLI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface9zlib_okALC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface@inflateInit_cpsLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface<inflate_cpsLC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface?inflateEnd_cpsLK47Corelib4Init5Logic3and01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B=Zlib_closedAL@zlib_infl_halfAL".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition RAL : zrepsAL :=
  mkZrepsAL zr_dLA zr_iLA zr_dLA_frame zr_iLA_frame zr_dLA_stream zr_iLA_stream.

Definition defl_halfBL (RT : rt_sig) : Prop :=
  forall R : zrepsAL, zr_dL R = zr_dLA -> deflateInit9_cpsA RT R /\ deflate_cpsL RT R /\ deflateParams_cpsA RT R /\ deflateEnd_cpsL RT R.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.

Hypothesis INFLB : inflate_cpsG RT RsA.
Hypothesis DEFL_L : forall R : zrepsAL, zr_dL R = zr_dLA -> deflate_cpsL RT R.
Hypothesis DPARAMS_L : forall R : zrepsAL, zr_dL R = zr_dLA -> deflateParams_cpsA RT R.

Lemma defl_halfB : defl_halfBL RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_closedAL ()) ["WithRT"] "p;5g0000j50Tp,2RTp,2RCp,3AXFp,6DEFL_Lp,9DPARAMS_LD0o"). Qed.
Let AF : art_facts RT := rc_facts RT RC.

Lemma inflateInit_closedAL : inflateInit_cpsA RT RsA.
Proof.
  pose proof (rc_facts _ RC) as HAF. pose proof (rc_malloc _ RC) as HM. pose proof (rc_asan_memset _ RC) as HMS.
  eapply inflateInit_proofA.
  all: first [eassumption | reflexivity].
Qed.

Lemma zlib_infl_halfAL : inflateInit_cpsL RT RAL /\ inflate_cpsL RT RAL /\ inflateEnd_cpsL RT RAL.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_closedAL ()) ["WithRT"] "p;1p;2p;7g003Cj10Tg003hj12Tg004Fj11Tg004ij13Tg005Kj29Tg005kj18Tg00?\j17Tg00A:j14Tg009Ij25Tg00BZj76Tp,2RTp,2RCp,3AXFp,5INFLBg00DNg00FBR0g00=6#0#0#0R1#0#0#0#2#1%21#1#3[g00=[R11911#8g00Ge#7p-0[[[[%40'5F6o"). Qed.

Theorem zlib_closedAL_of : zlib_okAL RT RAL.
Proof.
ltac2:(KReplay.run1 (kr_t_Zlib_closedAL ()) ["WithRT"] "h01Hh11ah22DDh32DEh42DIh52DPh62IEh72IIh83INFp;1p;2p;4g003Cj11Tg003hj14Tg004Fj13Tg004ij15Tg005Kj2CTg005kj1@Tg00IJj1<Tg00Jhj1;Tg009Ij2:Tg00LHj26Tg00N2j27Tg00O^j28Tg00QEj29Tg00S2j2BTg00T\R0j20Tg00U7j2ATg00V[j2?Tg00XFj2=Tg00Ymj2>Tg00[Wj42Tg00FBR1g00=6#1#1#1R2#1#1#1#4#3%42#3#5[g00=[R21C22#@g00Ge#<p-0[[[[%;1':'6p,2RTR2/71R31821R41921R51B21R6'0R7'0R8'0P0P3P81A21R9f0R:P0P4P7P9P:P0P5P6P9P:g00\21?21R;1=21R<1>21R2'0R1'0R=P0P;P1P9P:P0P<P2P9P:P3106=R0,05R>,04fBP4P>f>P5P0f:P6P=f9P;P1f5P<P2f1R=P:C2C2C2C2C2C2P9eX62X8<P=P:O2n2001000000120000000X01X7;P=P:O2n2001000000120000000b1X36X55P=P:O2n2001000000120000000X07X24P=P:O2n2001000000120000000X08X43P=P:O2n2001000000121000000b1o"). Qed.
End WithRT.
