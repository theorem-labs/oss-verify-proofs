
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface ZA_kit Z_zriA Z_infl_ifaceA Z_itabA Z_iimgA
  Z_infl_defsA Zg_infl_defsA Zg_infl_t_kitA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_inffastA Zg_infl_a_storedA Zg_infl_armsA Zg_infl_arms_haveA Zg_inflate_topA Zg_updwA3 Zg_infl_arms_codeA Zg_infl_a_copyA Zg_infl_a_codelensA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_zlib_infl_closedA () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA:aG_LEN__okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA9aG_LEN_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA<aG_LENEXT_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA:aG_DIST_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA=aG_DISTEXT_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_codeA;aG_MATCH_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BBZg_infl_arms_haveA:arms_okG_0K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_ifaceArc_stack_malloc_0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B?Zg_inflate_topA>inflate_proofGc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1BDZg_zlib_infl_closedA?arms_okG_closed".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.

Let ADLER32 : adler32_specA := Combined.adler32_gA.

Let CPCORE : copy_coreG RT 0 := copy_coreG_ok RT AF (rc_asan_memcpy RT RC) 0.

Let UPDW : updatewindow_cpsG RT := updatewindow_proofG RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF (rc_stack_malloc_2 RT RC) (rc_asan_memset RT RC).

Let CLCORE : codelens_coreG RT 0 := codelensG_core RT AF 0 ltac:(lia) ITAB (lenG__coreC RT AF INFFAST).

Lemma arms_okG_closed : arms_okG RT 0.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_zlib_infl_closedA ()) ["WithRT"] "p;4p;3p;<g0000j46Tg001[j45Tg003Ej30Tg0052j31Tg006]j34Tg008Kj32Tg00:7l<3Tp,2RTR0p,2AFR1p,4ITABp,7ADLER32p,6CLCOREp,6CPCOREP0P1p,7INFFASTR2g00;bR3C6P0P1P2P3C5A0013A1013A4013A2013M<3o"). Qed.

Theorem inflate_closedG : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflate_cpsG RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_zlib_infl_closedA ()) ["WithRT"] "p;2p;6g00<@j21Tg00=hj60Tp,2RTR0p,2AFp,2RC,10p,4UPDWp,7ADLER32g00?TE0o"). Qed.
End WithRT.
