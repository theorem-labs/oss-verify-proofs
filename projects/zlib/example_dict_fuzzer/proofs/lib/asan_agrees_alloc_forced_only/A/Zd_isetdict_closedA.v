(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface Zlib_iface ZA_kit Z_zriA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_adler32A Zg_updwA3 Zg_updwA4 Zd_iface_inflA Zd_isetdict_cpsA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zd_isetdict_closedA () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A@Zd_isetdict_cpsAKinflateSetDictionary_proofAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;Zg_adler32A:adler32_gA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Let AF : art_facts RT := rc_facts RT RC.
Let UPDW2 : updatewindow_cpsG2 RT := updatewindow_proofG2 RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Theorem inflateSetDictionary_closedA : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflateSetDictionary_cpsA RT R.
Proof.
ltac2:(KReplay.run1 (kr_t_Zd_isetdict_closedA ()) ["WithRT"] "p;4g0000j40Tp,2RTp,2AFg001mp,5UPDW2C0o"). Qed.
End WithRT.
