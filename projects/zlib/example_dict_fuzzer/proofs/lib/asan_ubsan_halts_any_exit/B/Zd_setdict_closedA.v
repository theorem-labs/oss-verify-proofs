(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface ZA_kit Zg_adler32_ifaceA Zg_adler32A Zgp_defl_ifaceA Zgp_defl_closedA Zd_zrdA Zd_h_ifaceA Zd_setdictA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zd_setdict_closedA () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B@Zgp_defl_closedACfill_window_closedGC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_setdictAKdeflateSetDictionary_proofAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zg_adler32A:adler32_gA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Let AF : art_facts RT := rc_facts RT RC.

Theorem deflateSetDictionary_closedA : forall R : zrepsA, Zlib_iface.zr_dA R = zr_dDA -> deflateSetDictionary_cpsD RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zd_setdict_closedA ()) ["WithRT"] "p;2p;4g0000j21Tg001aj40Tp,2RTR0p,2AFg003Up,2RC,10C0o"). Qed.
End WithRT.
